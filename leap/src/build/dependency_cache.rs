//! The release server's cache of workspaces' dependency builds: the user's cache entries (`build::user_cache`: each
//! module's index entry and its artifact) of the modules of a workspace's other packages, as a build of them over the
//! toolchain's base set makes them. FORMAT is the artifact format (`artifact::toolchain`). A package's build by a binary is
//! its manifest, `URL/FORMAT/manifests/KEY.json.zst` ([`Manifest`]): KEY ([`key`]) names the package at its revision
//! with the packages its own manifest pins, as the workspace's manifests give them before anything is built, and the
//! binary's build identity and base set, so that a manifest serves the binary that built it, and every workspace on that
//! revision whatever it imports of it. The manifest holds the package's index entries, which are under keys of that binary,
//! and names its packs, `URL/FORMAT/packs/ID.tar.zst`, which hold its artifacts and are named by their content (ID, their
//! SHA-256): a binary that builds the same artifacts publishes only its manifest. What a manifest brings is checked module by
//! module: the user's cache takes a module's entry only under the module's own key (`build::user_cache`), so a module of
//! other content builds from source. `LEAP_CACHE_URL` names the server's directory of the binary's Lean version, by
//! default [`DEFAULT_URL`]'s. A pack holds each artifact's prefix up to its first theorem-proof node with its record
//! (`partial/HASH.json`, [`super::partial`]); the rest of each artifact is in a deferred pack beside it, in
//! independent zstd frames of [`FRAME`] artifacts each, which a reader that needs a deferred part fetches by range.
use crate::artifact::Hash;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

/// The release server's cache of the binary's Lean version: `https://leap.mitscha-baude.at/cache/LEAN`.
pub(crate) const DEFAULT_URL: &str = concat!("https://leap.mitscha-baude.at/cache/", env!("LEAN_VERSION"));

/// What a pack's record names as the deferred pack: the one beside the pack, whose URL `get` gives it.
const DEFERRED: &str = "beside";

/// How many artifacts' deferred suffixes a frame of the deferred pack holds: a reader that needs one fetches its frame.
const FRAME: usize = 16;

/// The zstd window of a pack and of its deferred pack's frames (`--long=23`): a decoder takes up to 8 MiB for it, which
/// `leap cache get` holds while a pack streams in and `leap cache get --full` once per frame it decodes. Mathlib's
/// pack is about 3% larger than with a 128 MiB window, whose decoder would hold about 120 MiB more.
pub(super) const WINDOW_LOG: u32 = 23;

/// The server's directory of the binary's Lean version: `LEAP_CACHE_URL`, else [`DEFAULT_URL`].
pub(crate) fn url() -> String {
    std::env::var("LEAP_CACHE_URL").unwrap_or_else(|_| DEFAULT_URL.to_string()).trim_end_matches('/').to_string()
}

/// How long a server's answer that it has no manifest of a key stands.
const MISSING_FOR: std::time::Duration = std::time::Duration::from_secs(3600);

/// The key of package `package` at revision `rev`, whose own manifest pins the packages `pinned` (name and revision),
/// built over the base set `base` (its key) by this binary.
pub(crate) fn key(base: &Hash, package: &str, rev: &str, pinned: &[(String, String)]) -> Hash {
    key_of(env!("LEAP_BUILD_ID"), base, package, rev, pinned)
}

/// [`key`] for the binary of build identity `build_id`, which release/cache-key.py computes too: the release server
/// checks a manifest's key with it, from the release's metadata (`leap-elab cache-identity`).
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

/// The path on the server and in a published directory of the manifest of `key`: `FORMAT/manifests/KEY.json.zst`.
pub(crate) fn manifest_path(key: &Hash) -> String {
    format!("{}/manifests/{}.json.zst", crate::artifact::hex(&crate::artifact::toolchain()), crate::artifact::hex(key))
}

/// The path of the pack `id` (its SHA-256 in hex): `FORMAT/packs/ID.tar.zst`.
fn pack_path(id: &str) -> String {
    format!("{}/packs/{id}.tar.zst", crate::artifact::hex(&crate::artifact::toolchain()))
}

/// The path of the deferred pack `id` (its SHA-256 in hex), which a pack names in its `deferred` file:
/// `FORMAT/packs/ID.deferred`.
fn deferred_path(id: &str) -> String {
    format!("{}/packs/{id}.deferred", crate::artifact::hex(&crate::artifact::toolchain()))
}

/// A package's build by a binary, in the server's cache: the packs that hold its artifacts, by ID; its index entries,
/// by key in hex; and, of the package whose closure a workspace's dependency set is, what that binary's build derived
/// from the set.
#[derive(serde::Serialize, serde::Deserialize, Default)]
pub(crate) struct Manifest {
    pub packs: Vec<String>,
    pub index: std::collections::BTreeMap<String, serde_json::Value>,
    pub derived: Option<DerivedRefs>,
}

/// What a build derived from its workspace's dependency set, which the top package's manifest names: the set, by its key
/// (`set`, [`super::deps::DependencySet::key`]) and its roots, the package's modules the workspace's own import, whose
/// closure the set is past the toolchain's modules; and the packs, by ID, of its kernel image (`kernel.image`,
/// `sections.bin`, `ws-manifest.bin`, named by no key) and of its dependency snapshot (`snapshots/NAME/`), either absent
/// when the build made none. A consumer takes them only for the set it makes itself of the roots' closure, which it
/// plans from the package's sources, and of the artifacts its cache holds under the keys it computes for those modules,
/// under the names it computes for that set.
#[derive(serde::Serialize, serde::Deserialize, Clone, PartialEq, Debug)]
pub(crate) struct DerivedRefs {
    pub set: String,
    pub roots: Vec<String>,
    pub image: Option<String>,
    pub snapshot: Option<String>,
}

/// A dependency set a consumer made itself of the roots its top package's manifest names ([`DerivedRefs`]): its key, the
/// toolchain's module count and its artifacts' identity, each module in order, and the artifacts of the top package's
/// modules in it, whose manifest alone vouches for what its build derived from the set.
pub(crate) struct VerifiedSet {
    pub key: Hash,
    pub toolchain: usize,
    pub toolchain_artifacts: Hash,
    pub modules: Vec<SetModule>,
    pub authority: Vec<Hash>,
}

/// A module of a [`VerifiedSet`]: its name, its artifact, the file that holds it and the place of its constants section
/// in it, its kernel section's hash, and its direct imports, each as the index of the module in the set (earlier) with
/// its flags ([`super::deps::DependencySet::imports`]).
pub(crate) struct SetModule {
    pub name: String,
    pub artifact: Hash,
    pub path: PathBuf,
    pub constants: (u64, u64),
    pub kernel: Hash,
    pub imports: Vec<(usize, String)>,
}

/// A dependency set whose derived files a get took from its top package's manifest (`downloads/sets/KEY` in the user's
/// cache, [`downloaded_sets`]): its toolchain's artifacts' identity, its artifacts past the toolchain's in order, and the
/// artifacts of the top package's modules in it. Every kernel image of a set that starts with it may hold what that
/// package's build derived, directly or through an image or snapshot made over it here: a workspace projects such an
/// image only when it holds one of the top package's artifacts, so it depends on that package, which it trusts for what
/// the package's build derived ([`super::checkpoint`]'s `authorizes`).
#[derive(serde::Serialize, serde::Deserialize, Clone, PartialEq, Debug)]
pub(crate) struct DownloadedSet {
    pub toolchain_artifacts: Hash,
    pub modules: Vec<Hash>,
    pub authority: Vec<Hash>,
}

/// The dependency sets whose derived files a get took into the user's cache `cache` ([`DownloadedSet`]): an error when a
/// record does not read, which leaves no image projectable.
pub(crate) fn downloaded_sets(cache: &Path) -> Result<Vec<DownloadedSet>, String> {
    let dir = cache.join("downloads").join("sets");
    let entries = match std::fs::read_dir(&dir) {
        Ok(entries) => entries,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", dir.display())),
    };
    entries.map(|entry| {
        let path = entry.map_err(|e| format!("{}: {e}", dir.display()))?.path();
        let bytes = std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        bincode::deserialize(&bytes).map_err(|e| format!("{}: {e}", path.display()))
    }).collect()
}

/// Record the set `set` in the user's cache `cache` as one whose derived files a get takes ([`DownloadedSet`]), durably
/// before any of them enters it. A record stays: images made over the set's may outlive its own.
fn record_downloaded_set(cache: &Path, staging: &Path, set: &VerifiedSet) -> Result<(), String> {
    let dir = cache.join("downloads").join("sets");
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let record = DownloadedSet {
        toolchain_artifacts: set.toolchain_artifacts,
        modules: set.modules[set.toolchain..].iter().map(|m| m.artifact).collect(),
        authority: set.authority.clone(),
    };
    let staged = staging.join("set");
    let written = (|| {
        let mut file = std::fs::File::create(&staged)?;
        file.write_all(&bincode::serialize(&record).expect("a downloaded set"))?;
        file.sync_all()
    })();
    written.map_err(|e| format!("{}: {e}", staged.display()))?;
    let to = dir.join(crate::artifact::hex(&set.key));
    std::fs::rename(&staged, &to).map_err(|e| format!("{}: {e}", to.display()))?;
    std::fs::File::open(&dir).and_then(|d| d.sync_all()).map_err(|e| format!("{}: {e}", dir.display()))
}

/// A workspace's dependency modules, in its plan's order, each with its imports among them: what tells whether a
/// dependency set's snapshot is of the workspace's set ([`DependencyGraph::is_closure_of`]).
#[derive(Clone)]
pub(crate) struct DependencyGraph(pub Vec<(String, Vec<String>)>);

impl DependencyGraph {
    /// Whether the modules are `roots` and what they import, transitively, and no other.
    pub(crate) fn is_closure_of(&self, roots: &[String]) -> bool {
        let imports: std::collections::HashMap<&str, &[String]> = self.0.iter().map(|(m, i)| (m.as_str(), i.as_slice())).collect();
        let mut seen = std::collections::HashSet::new();
        let mut todo: Vec<&str> = roots.iter().map(String::as_str).collect();
        while let Some(m) = todo.pop() {
            let Some(is) = imports.get(m) else { return false };
            if seen.insert(m) { todo.extend(is.iter().map(String::as_str)); }
        }
        seen.len() == self.0.len()
    }
}

/// The files of a kernel image, which its consumer seals under the name it computes.
const IMAGE_FILES: [&str; 3] = ["kernel.image", super::driver::KERNEL_SECTIONS_FILE, super::checkpoint::WS_MANIFEST_FILE];

/// The files a pack of a kernel image holds: [`IMAGE_FILES`] with the image in its slim form ([`super::slim_image`]),
/// over the toolchain set's kernel image.
pub(crate) const PACKED_IMAGE_FILES: [&str; 3] = [SLIM_IMAGE, super::driver::KERNEL_SECTIONS_FILE, super::checkpoint::WS_MANIFEST_FILE];
const SLIM_IMAGE: &str = "kernel.slim";

/// The kernel image of the toolchain set whose artifacts' key is `toolchain` ([`VerifiedSet::toolchain_artifacts`]),
/// over which a pack's image is slim: bundled beside the executable, or in the user's snapshot cache `root`, with the
/// lease that keeps it there while it is read.
pub(crate) fn toolchain_image(root: &Path, toolchain: &Hash) -> Option<(PathBuf, Option<std::fs::File>)> {
    let name = super::cache::KernelImageKeys::dependencies().key(toolchain);
    super::cache::bundled_snapshot_roots().into_iter().map(|r| r.join(&name))
        .find(|dir| super::cache::snapshot_complete(dir, &name)).map(|dir| (dir.join("kernel.image"), None))
        .or_else(|| super::cache::try_lease_existing(root, &name).map(|(dir, lease)| (dir.join("kernel.image"), Some(lease))))
}

/// The artifacts the server's manifest of `key` brought into the user's cache `cache`, which a `get` unpacked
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
    /// The server's manifest and packs, unpacked into the user's cache: the packs' compressed size and the modules they held.
    Unpacked { bytes: u64, modules: usize },
    /// The user's cache holds the manifest's build already: an earlier `get` unpacked it (`downloads/KEY` in the cache).
    Had,
    /// The server has no manifest of the key.
    Missing,
}

/// The server's manifest of `key` and its packs, each checked against its SHA-256, staged beside the user's cache `cache`
/// (`~/.cache/leap`) for its admission ([`Staged`]), which writes each file beside its place and renames it into it, a
/// file the cache already has kept. With `derived`, the workspace's dependency modules, also what the build derived from
/// the dependency set ([`Manifest::derived`]): its kernel image, and its snapshot when the set's modules are those, which
/// still download when this returns ([`DerivedFetch`]). Once admitted, `downloads/KEY` in the cache records it, and a later `get` of the key
/// downloads nothing. A server without the manifest is asked again only after [`MISSING_FOR`] (`downloads/KEY.missing`).
/// With `progress`, curl's progress bar on standard error when it is a terminal: for one of the downloads that run at
/// once, whose bars would overwrite each other.
pub(crate) fn download(key: &Hash, cache: &Path, derived: Option<&DependencyGraph>, progress: bool, downloading: impl FnOnce()) -> Result<Fetched, String> {
    download_from(&url(), key, cache, derived, progress, downloading)
}

/// What [`download`] found.
pub(crate) enum Fetched {
    /// The server's manifest and packs, checked and staged ([`Staged::admit_artifacts`], [`Staged::admit`]).
    Staged(Staged),
    /// The user's cache holds the manifest's build already.
    Had,
    /// The server has no manifest of the key.
    Missing,
}

/// An artifact of a staged pack, checked against its hash: of the module its header names, a prefix with its record
/// ([`super::partial`]) or whole, at `rel` under its pack's directory `root`.
struct StagedArtifact {
    root: PathBuf,
    rel: PathBuf,
    hash: Hash,
    module: String,
    record: Option<super::partial::Record>,
}

/// A downloaded manifest with its packs, each checked against its SHA-256, its artifacts against their hashes and its
/// index entries for their form, beside the user's cache, not yet in it: its artifacts enter first
/// ([`Staged::admit_artifacts`]), then its index entries ([`Staged::admit`]), and after them the pack of what the build
/// derived from the dependency set ([`Staged::admit_derived`]).
pub(crate) struct Staged {
    url: String,
    staging: PathBuf,
    /// The manifest's index entries (`index/KEY` under `staging/files`): none when the user's cache had the manifest's
    /// packages and this stages what the build derived alone.
    entries: Vec<PathBuf>,
    artifacts: Vec<StagedArtifact>,
    artifacts_admitted: bool,
    bytes: u64,
    marker: PathBuf,
    /// Whether the user's cache had the manifest's packages already.
    had: bool,
    derived: DerivedDownload,
}

/// What a staged manifest's build derived from its dependency set.
enum DerivedDownload {
    /// Not asked for: the manifest is not of the workspace's top package, or the user's cache has it.
    NotAsked,
    /// Asked for, and the manifest names none: its marker (`downloads/KEY.derived`) says so.
    Absent(PathBuf),
    /// Asked for: what the manifest names, its packs downloading ([`DerivedFetch`]), with the marker its admission writes
    /// when each is in the cache or not named.
    Staged(DerivedRefs, DerivedFetch, PathBuf),
    /// Why it could not be had, which leaves the package as it is and its marker unwritten, so that a later get asks again.
    Failed(String),
}

/// The packs of what the build derived from the dependency set, the image's and then the snapshot's, each staged under
/// `staging/image` and `staging/snapshot` on a thread of their own while the package's artifacts are admitted: each one's
/// size, or why it did not come, once it ends; none when it is not needed (the cache has it, or the snapshot is of
/// another set than the workspace's). Dropping it waits for the thread, which writes under the staging directory.
struct DerivedFetch {
    image: Option<std::sync::mpsc::Receiver<Result<u64, String>>>,
    snapshot: Option<std::sync::mpsc::Receiver<Result<u64, String>>>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl DerivedFetch {
    /// The packs `image` and `snapshot` (their ids) of the manifest at `url`, on the server directory `server`, downloading
    /// into `staging`, one after the other: one connection carries each whole. Refused when the thread cannot start.
    fn start(server: &str, url: &str, staging: &Path, image: Option<String>, snapshot: Option<String>, progress: bool) -> Result<Self, String> {
        let (image_sent, image_received) = image.as_ref().map(|_| std::sync::mpsc::channel()).unzip();
        let (snapshot_sent, snapshot_received) = snapshot.as_ref().map(|_| std::sync::mpsc::channel()).unzip();
        let refused = |e: std::io::Error| format!("{url}: the download of what the build derived: {e}");
        let (server, url, staging) = (server.to_string(), url.to_string(), staging.to_path_buf());
        let fetching = image.is_some() || snapshot.is_some();
        let thread = fetching.then(|| std::thread::Builder::new().spawn(move || {
            let fetch = |id: &str, dir: &str, role: Role| -> Result<u64, String> {
                if !is_sha256(id) { return Err(format!("{url}: a pack not named by a SHA-256: {id}")); }
                stream_pack(&format!("{server}/{}", pack_path(id)), id, &staging, &staging.join(dir), role, progress).map(|(_, b)| b)
            };
            for (id, sent, dir, role) in [(image, image_sent, "image", Role::Image), (snapshot, snapshot_sent, "snapshot", Role::Snapshot)] {
                if let (Some(id), Some(sent)) = (id, sent) { let _ = sent.send(fetch(&id, dir, role)); }
            }
        })).transpose().map_err(refused)?;
        Ok(DerivedFetch { image: image_received, snapshot: snapshot_received, thread })
    }

    /// The image pack, once its download ended: none when it is not needed.
    fn image(&mut self) -> Option<Result<u64, String>> {
        self.image.take().map(|r| r.recv().unwrap_or_else(|_| Err("the kernel image: its download ended without it".into())))
    }

    /// The snapshot pack, once its download ended: none when it is not needed.
    fn snapshot(&mut self) -> Option<Result<u64, String>> {
        self.snapshot.take().map(|r| r.recv().unwrap_or_else(|_| Err("the snapshot: its download ended without it".into())))
    }
}

impl Drop for DerivedFetch {
    fn drop(&mut self) {
        if let Some(thread) = self.thread.take() { let _ = thread.join(); }
    }
}

impl Staged {
    /// The directory of the manifest's index entries, which [`super::user_cache::UserCache::with_staged`] reads.
    pub(crate) fn index(&self) -> PathBuf {
        self.staging.join("files/index")
    }

    /// The keys of the manifest's index entries.
    pub(crate) fn index_keys(&self) -> Vec<Hash> {
        self.entries.iter().filter_map(|rel| rel.strip_prefix("index").ok())
            .map(|name| crate::artifact::of_hex(name.to_str().expect("an index entry named by its key")).expect("an index entry named by its key"))
            .collect()
    }

    /// The modules of the packs' artifacts, as their headers, which their hashes bind, name them.
    pub(crate) fn modules(&self) -> impl Iterator<Item = &str> {
        self.artifacts.iter().map(|a| a.module.as_str())
    }

    /// Admit the packs' artifacts into the user's cache `cache`, which content-addresses them: refused whole, none
    /// entering, when one is of a module that `owns` does not hold, its caller's of the manifest's package. The cache
    /// takes an artifact's prefix with its record, which it checks no further than its hash binds it, from the manifest of
    /// the artifact's own package alone.
    pub(crate) fn admit_artifacts(&mut self, cache: &Path, owns: impl Fn(&str) -> bool) -> Result<(), String> {
        if let Some(a) = self.artifacts.iter().find(|a| !owns(&a.module)) {
            return Err(format!("{}: an artifact of module {}, not one of the package's", self.url, a.module));
        }
        move_artifacts(&self.artifacts, &self.url, cache)?;
        self.artifacts_admitted = true;
        Ok(())
    }

    /// Admit the manifest's index entries into the user's cache `cache`, its artifacts there ([`Staged::admit_artifacts`]),
    /// and record it: refused whole when it has an index entry under a key outside `keys`, which its caller computed for
    /// the package's own modules. `Had` when the cache had the manifest's packages already.
    pub(crate) fn admit(&mut self, cache: &Path, keys: &std::collections::HashSet<Hash>) -> Result<Got, String> {
        assert!(self.artifacts_admitted, "a manifest's artifacts admitted before its entries");
        if self.had { return Ok(Got::Had); }
        if let Some(key) = self.index_keys().iter().find(|k| !keys.contains(*k)) {
            return Err(format!("{}: an index entry under {}, not a key of the package's own modules", self.url, crate::artifact::hex(key)));
        }
        admit_entries(&self.entries, &self.staging.join("files"), cache)?;
        // The marker names the manifest and the artifacts it brought, which `get --full` completes.
        let artifacts: String = self.artifacts.iter().map(|a| format!("{}\n", crate::artifact::hex(&a.hash))).collect();
        write_marker(&self.staging, &self.marker, &format!("{}\n{artifacts}", self.url))?;
        Ok(Got::Unpacked { bytes: self.bytes, modules: self.artifacts.len() })
    }

    /// Admit what the build derived from its dependency set into the user's cache `cache`, after the package
    /// ([`Staged::admit`]) and those it depends on: only for the set `reconstruct` makes itself of the roots the manifest
    /// names ([`VerifiedSet`]) when that set's key is the one the manifest names, its kernel image sealed under the name
    /// this binary computes for that set and loaded once against the set's modules, its snapshot only under that set's
    /// name and when it loads over the set, the set recorded first as the top package's ([`DownloadedSet`]). The size of what came, or why it did not, which leaves the package's admission as it is; none when it was not
    /// asked for or the manifest names none. Once each part is in the cache, `downloads/KEY.derived` names them.
    pub(crate) fn admit_derived(&mut self, cache: &Path, reconstruct: impl FnOnce(&DerivedRefs) -> Result<VerifiedSet, String>,
        make_toolchain_image: impl FnOnce() -> Result<(), String>) -> Option<Result<u64, String>>
    {
        let (refs, mut fetch, marker) = match std::mem::replace(&mut self.derived, DerivedDownload::NotAsked) {
            DerivedDownload::NotAsked => return None,
            DerivedDownload::Absent(marker) => return write_marker(&self.staging, &marker, "null").err().map(Err),
            DerivedDownload::Failed(e) => return Some(Err(e)),
            DerivedDownload::Staged(refs, fetch, marker) => (refs, fetch, marker),
        };
        let set = match reconstruct(&refs) {
            Ok(set) => set,
            Err(e) => return Some(Err(format!("{}: {e}", self.url))),
        };
        if crate::artifact::hex(&set.key) != refs.set {
            return Some(Err(format!("{}: the dependency set it names is not the one its packages' artifacts make here", self.url)));
        }
        if let Err(e) = record_downloaded_set(cache, &self.staging, &set) { return Some(Err(format!("{}: {e}", self.url))); }
        let root = cache.join("snapshots");
        let mut bytes = 0;
        let mut failed = Vec::new();
        if let Some(image) = fetch.image() {
            match image.and_then(|b| install_image(&self.staging.join("image"), &set, &root, make_toolchain_image).map(|()| b)) {
                Ok(b) => bytes += b,
                Err(e) => failed.push(e),
            }
        }
        // A snapshot not staged is in the cache, or of another set than the workspace's: the marker names it, and a later
        // get of a workspace of its set, which finds it missing, takes it.
        if let Some(snapshot) = fetch.snapshot() {
            match snapshot.and_then(|b| install_snapshot(&self.staging.join("snapshot"), &set, &root).map(|()| b)) {
                Ok(b) => bytes += b,
                Err(e) => failed.push(e),
            }
        }
        if failed.is_empty() {
            let text = serde_json::to_string(&Some(&refs)).expect("what a build derived");
            if let Err(e) = write_marker(&self.staging, &marker, &text) { failed.push(e); }
        }
        match failed.is_empty() {
            true => Some(Ok(bytes)),
            false => Some(Err(format!("{}: {}", self.url, failed.join("; ")))),
        }
    }
}

/// Whether the user's snapshot cache `root` has the kernel image of the dependency set `set` (its key) complete.
fn image_present(root: &Path, set: &Hash) -> bool {
    let name = super::cache::KernelImageKeys::dependencies().key(set);
    super::cache::snapshot_complete(&root.join(&name), &name)
}

/// Whether the user's snapshot cache `root` has the dependency snapshot of the set `set` complete.
fn snapshot_present(root: &Path, set: &Hash) -> bool {
    let name = super::cache::dependency_set(set);
    super::cache::snapshot_complete(&root.join(&name), &name)
}

/// The kernel image staged in `dir` (a pack of [`PACKED_IMAGE_FILES`]) into the user's snapshot cache `root` as the
/// image of the set `set`, sealed here under the name this binary computes for it: when its section order replays each
/// of the set's modules once, by its kernel section, it is made from its slim form over this binary's toolchain image
/// ([`toolchain_image`], which `make_toolchain_image` makes in the cache when it has none), loads as a replay of those
/// sections over this binary's toolchain, and its manifest, when it has one, is of the set's toolchain and modules.
fn install_image(dir: &Path, set: &VerifiedSet, root: &Path, make_toolchain_image: impl FnOnce() -> Result<(), String>) -> Result<(), String> {
    let what = |e: String| format!("the kernel image: {e}");
    let read = |name: &str| std::fs::read(dir.join(name)).map_err(|e| what(format!("{name}: {e}")));
    let sections = super::driver::decode_kernel_sections(&read(super::driver::KERNEL_SECTIONS_FILE)?)
        .ok_or_else(|| what("not a section order".into()))?;
    let mut seen = vec![false; set.modules.len()];
    let replays = sections.len() == set.modules.len() && sections.iter().all(|&(slot, hash)| {
        let slot = slot as usize;
        slot < seen.len() && !std::mem::replace(&mut seen[slot], true) && set.modules[slot].kernel == hash
    });
    if !replays { return Err(what("its sections are not the set's modules', each once".into())); }
    let (base, _lease) = match toolchain_image(root, &set.toolchain_artifacts) {
        Some(found) => found,
        None => {
            make_toolchain_image().map_err(what)?;
            toolchain_image(root, &set.toolchain_artifacts).ok_or_else(|| what("this binary's toolchain image is not here".into()))?
        }
    };
    super::slim_image::rebuild_file(&dir.join(SLIM_IMAGE), &base, &dir.join("kernel.image")).map_err(what)?;
    std::fs::remove_file(dir.join(SLIM_IMAGE)).map_err(|e| what(format!("{SLIM_IMAGE}: {e}")))?;
    if dir.join(super::checkpoint::WS_MANIFEST_FILE).exists() {
        let manifest: super::checkpoint::WsKernelManifest = bincode::deserialize(&read(super::checkpoint::WS_MANIFEST_FILE)?)
            .map_err(|e| what(format!("its manifest: {e}")))?;
        let toolchain = &sections[..set.toolchain.min(sections.len())];
        let modules: Vec<(u32, &str, Hash, Hash)> = manifest.modules.iter().map(|m| (m.index, m.name.as_str(), m.artifact, m.kernel_hash)).collect();
        let expected: Vec<(u32, &str, Hash, Hash)> = set.modules.iter().enumerate().skip(set.toolchain)
            .map(|(k, m)| (k as u32, m.name.as_str(), m.artifact, m.kernel)).collect();
        if manifest.version != super::checkpoint::WS_MANIFEST_VERSION
            || manifest.dep_count != set.toolchain
            || toolchain.iter().any(|&(slot, _)| slot as usize >= set.toolchain)
            || manifest.dep_sections_hash != super::checkpoint::hash_dep_sections(toolchain)
            || manifest.base_artifacts != set.toolchain_artifacts
            || modules != expected
        {
            return Err(what("its manifest is not of the set".into()));
        }
    }
    let image = dir.join("kernel.image");
    let file = std::fs::File::open(&image).map_err(|e| what(format!("kernel.image: {e}")))?;
    if !file.metadata().is_ok_and(|m| m.is_file() && m.len() > 0) { return Err(what("kernel.image: not a nonempty file".into())); }
    let map = crate::artifact::map_immutable(&file).map_err(|e| what(format!("kernel.image: {e}")))?;
    let threads = std::thread::available_parallelism().map_or(std::num::NonZeroUsize::MIN, |n| n.min(std::num::NonZeroUsize::new(4).expect("4")));
    leap_kernel::snapshot::load_bootstrap_mapped(std::sync::Arc::new(map), &sections, crate::artifact::toolchain(), threads)
        .map_err(|e| what(format!("kernel.image: {e}")))?;
    let name = super::cache::KernelImageKeys::dependencies().key(&set.key);
    let staged = dir.with_file_name("image-sealed").join(&name);
    std::fs::create_dir_all(&staged).map_err(|e| what(format!("{}: {e}", staged.display())))?;
    for file in IMAGE_FILES {
        if dir.join(file).exists() {
            std::fs::rename(dir.join(file), staged.join(file)).map_err(|e| what(format!("{file}: {e}")))?;
        }
    }
    super::cache::seal(&staged, &name).map_err(|e| what(e.to_string()))?;
    match super::cache::install(root, &staged).map_err(|e| what(format!("install {}: {e}", root.join(&name).display())))? {
        true => Ok(()),
        false => Err(what("not complete".into())),
    }
}

/// The dependency snapshot staged in `dir` (a pack of `snapshots/NAME/`) into the user's snapshot cache `root`: when NAME
/// is the name of the set `set`'s snapshot, it holds the files a build writes and seals alone
/// ([`super::driver::SNAPSHOT_FILES`]), its producer's parser import plan ([`is_parser_cache`]) and the visibility cache its
/// producer's build added when it is of the set's modules and their imports, is
/// complete under that name, and is the snapshot of the set's modules as a build writes and loads one
/// ([`super::driver::snapshot_loads`]).
fn install_snapshot(dir: &Path, set: &VerifiedSet, root: &Path) -> Result<(), String> {
    let name = super::cache::dependency_set(&set.key);
    let names: Vec<_> = std::fs::read_dir(dir.join("snapshots")).map_err(|e| format!("the snapshot: {e}"))?.flatten().map(|e| e.file_name()).collect();
    if names.len() != 1 || names[0] != *name {
        return Err("the snapshot: not the set's".into());
    }
    let staged = dir.join("snapshots").join(&name);
    // The files of a snapshot alone ([`super::driver::SNAPSHOT_FILES`]), each a file, and its seal of them, read before
    // any path it names is.
    let mut files = Vec::new();
    for entry in std::fs::read_dir(&staged).map_err(|e| format!("the snapshot: {e}"))? {
        let entry = entry.map_err(|e| format!("the snapshot: {e}"))?;
        let file = entry.file_name().to_string_lossy().into_owned();
        if !entry.file_type().is_ok_and(|t| t.is_file()) { return Err(format!("the snapshot: {file} is not a file")); }
        if file != "snapshot.json" { files.push(file); }
    }
    // The parser import plan the producer's build added after the seal, which a build here loads under the key it
    // computes and makes again when it does not read.
    files.retain(|f| !is_parser_cache(f));
    // The visibility cache the producer's build added after the seal, read as a build here reads it, of the set's
    // modules and their imports.
    if let Some(at) = files.iter().position(|f| f == crate::modules::VISIBILITY_CACHE) {
        files.remove(at);
        let bytes = std::fs::read(staged.join(crate::modules::VISIBILITY_CACHE)).map_err(|e| format!("the snapshot: {e}"))?;
        let imports: Vec<Vec<(u32, bool, bool, bool)>> = set.modules.iter()
            .map(|m| m.imports.iter().map(|(j, f)| (*j as u32, f.contains('p'), f.contains('a'), f.contains('m'))).collect()).collect();
        if !crate::modules::Modules::visibility_cache_is_of(&bytes, &imports) {
            return Err(format!("the snapshot: {} is not the visibility of the set's modules", crate::modules::VISIBILITY_CACHE));
        }
    }
    files.sort();
    let mut expected: Vec<String> = super::driver::SNAPSHOT_FILES.iter().map(|f| f.to_string()).collect();
    if files.iter().any(|f| f == super::driver::BASE_PREFIX_META) { expected.push(super::driver::BASE_PREFIX_META.into()); }
    expected.sort();
    if files != expected { return Err("the snapshot: not the files a build writes".into()); }
    let mut sealed = super::cache::seal_names(&staged, &name).map_err(|e| format!("the snapshot: {e}"))?
        .ok_or("the snapshot: not sealed")?;
    sealed.sort();
    if sealed != files { return Err("the snapshot: a seal of other files".into()); }
    let modules: Vec<super::driver::SnapshotModule> = set.modules.iter()
        .map(|m| super::driver::SnapshotModule { artifact: m.artifact, path: m.path.clone(), constants: m.constants }).collect();
    let names: String = set.modules.iter().map(|m| format!("{}\n", m.name)).collect();
    let imports: String = set.modules.iter()
        .map(|m| m.imports.iter().map(|(j, f)| format!("{j}{f}")).collect::<Vec<_>>().join(" ") + "\n").collect();
    if !super::driver::snapshot_loads(&staged, &modules, &names, &imports) {
        return Err("the snapshot: it does not load over the set".into());
    }
    match super::cache::install(root, &staged).map_err(|e| format!("the snapshot: install {}: {e}", root.join(&name).display()))? {
        true => Ok(()),
        false => Err("the snapshot: not complete".into()),
    }
}

/// `text` into `marker`, written whole beside it in `staging` and renamed into place: a marker read is never one being
/// written.
fn write_marker(staging: &Path, marker: &Path, text: &str) -> Result<(), String> {
    let staged = staging.join("marker");
    std::fs::write(&staged, text).map_err(|e| format!("{}: {e}", staged.display()))?;
    std::fs::rename(&staged, marker).map_err(|e| format!("{}: {e}", marker.display()))
}

impl Drop for Staged {
    fn drop(&mut self) {
        // The derived packs' download, which writes under the staging directory, ends first.
        self.derived = DerivedDownload::NotAsked;
        let _ = std::fs::remove_dir_all(&self.staging);
    }
}

/// Whether `cache` has the manifest of `key` unpacked.
pub(crate) fn had(key: &Hash, cache: &Path) -> bool {
    cache.join("downloads").join(crate::artifact::hex(key)).exists()
}

/// Whether `cache` has the manifest of `key` unpacked without what its build derived from the dependency set that a
/// workspace of dependency modules `graph` takes: a get took it for a workspace whose top package it was not, the cache
/// let the derived files go since, or the workspace's set is the one whose snapshot a get skipped.
pub(crate) fn derived_missing(key: &Hash, cache: &Path, graph: &DependencyGraph) -> bool {
    had(key, cache) && !derived_had(key, cache, graph)
}

/// Whether `cache` has what the manifest of `key` names its build derived from the dependency set, as far as a workspace
/// of dependency modules `graph` takes it: the manifest's names of it, which its admission recorded
/// (`downloads/KEY.derived`), each in the user's snapshot cache, the snapshot when it is of the workspace's set.
fn derived_had(key: &Hash, cache: &Path, graph: &DependencyGraph) -> bool {
    let marker = cache.join("downloads").join(crate::artifact::hex(key)).with_extension("derived");
    let Ok(text) = std::fs::read(&marker) else { return false };
    let Ok(refs) = serde_json::from_slice::<Option<DerivedRefs>>(&text) else { return false };
    let Some(refs) = refs else { return true };
    let Some(set) = crate::artifact::of_hex(&refs.set).ok() else { return false };
    let root = cache.join("snapshots");
    (refs.image.is_none() || image_present(&root, &set))
        && (refs.snapshot.is_none() || !graph.is_closure_of(&refs.roots) || snapshot_present(&root, &set))
}

/// [`download`] from the server directory `server`.
fn download_from(server: &str, key: &Hash, cache: &Path, derived: Option<&DependencyGraph>, progress: bool, downloading: impl FnOnce()) -> Result<Fetched, String> {
    let url = format!("{server}/{}", manifest_path(key));
    let marker = cache.join("downloads").join(crate::artifact::hex(key));
    // What the build derived, asked for, is had apart: a get that took the package for another workspace took none.
    let derived_marker = derived.filter(|graph| !derived_had(key, cache, graph)).map(|graph| (marker.with_extension("derived"), graph));
    let had = had(key, cache);
    if had && derived_marker.is_none() { return Ok(Fetched::Had); }
    let missing = marker.with_extension("missing");
    let recent = |m: std::fs::Metadata| m.modified().ok().and_then(|t| t.elapsed().ok()).is_some_and(|age| age < MISSING_FOR);
    if std::fs::metadata(&missing).is_ok_and(recent) { return Ok(Fetched::Missing); }
    std::fs::create_dir_all(marker.parent().expect("the downloads' directory")).map_err(|e| format!("{}: {e}", cache.display()))?;
    remove_abandoned_downloads(cache);
    let staging = tempdir(cache, "download")?;
    leap_sys::process::remove_dir_at_exit(staging.clone());
    let result = (|| {
        // The manifest first, small: a package the server lacks is known before anything large downloads.
        let compressed = staging.join("manifest.json.zst");
        if !fetch(&url, &compressed, false)? {
            std::fs::write(&missing, format!("{url}\n")).map_err(|e| format!("{}: {e}", missing.display()))?;
            return Ok(None);
        }
        let file = std::fs::File::open(&compressed).map_err(|e| format!("{}: {e}", compressed.display()))?;
        let decoder = zstd::stream::read::Decoder::new(file).map_err(|e| format!("{url}: {e}"))?;
        let manifest: Manifest = serde_json::from_reader(std::io::BufReader::new(decoder)).map_err(|e| format!("{url}: {e}"))?;
        downloading();
        let mut artifacts = Vec::new();
        let mut entries = Vec::new();
        let mut bytes = 0;
        // The packs stream in first, one after the other, and the derived packs right after them: the link carries them
        // while the packs' artifacts are checked.
        let streamed = if had { None } else { Some(stream_packs(server, &url, &manifest, &staging, progress)?) };
        // Of the package whose closure the workspace's set is, the pack of what the build derived from the set: one that
        // cannot be had leaves the package as it is.
        let derived = match (derived_marker, &manifest.derived) {
            (None, _) => DerivedDownload::NotAsked,
            (Some((marker, _)), None) => DerivedDownload::Absent(marker),
            (Some((marker, graph)), Some(refs)) => match crate::artifact::of_hex(&refs.set).ok().filter(|k| crate::artifact::hex(k) == refs.set) {
                None => DerivedDownload::Failed(format!("{url}: a dependency set not named by its key: {}", refs.set)),
                Some(set) => {
                    let root = cache.join("snapshots");
                    let image = refs.image.clone().filter(|_| !image_present(&root, &set));
                    // The snapshot is of one set alone: taken only for a workspace whose dependency modules are the set's.
                    let applies = graph.is_closure_of(&refs.roots);
                    let snapshot = refs.snapshot.clone().filter(|_| applies && !snapshot_present(&root, &set));
                    match DerivedFetch::start(server, &url, &staging, image, snapshot, progress) {
                        Ok(fetch) => DerivedDownload::Staged(refs.clone(), fetch, marker),
                        Err(e) => DerivedDownload::Failed(e),
                    }
                }
            },
        };
        if let Some((packs, streamed_bytes)) = streamed {
            artifacts = check_packs(packs, &url, server)?;
            bytes = streamed_bytes;
            // The index entries, which the manifest holds, each of an entry's form, under its key.
            let index = staging.join("files/index");
            std::fs::create_dir_all(&index).map_err(|e| format!("{}: {e}", index.display()))?;
            for (name, entry) in &manifest.index {
                let key = crate::artifact::of_hex(name).ok().filter(|key| crate::artifact::hex(key) == *name)
                    .ok_or_else(|| format!("{url}: an index entry not named by its key: {name}"))?;
                let artifact = entry["artifact"].as_str().is_some_and(|h| crate::artifact::of_hex(h).is_ok());
                if !artifact || !entry["reads"].is_array() || !entry["messages"].is_string() {
                    return Err(format!("{url}: {name}: not an index entry"));
                }
                let rel = Path::new("index").join(crate::artifact::hex(&key));
                let to = staging.join("files").join(&rel);
                std::fs::write(&to, serde_json::to_vec(entry).expect("an index entry")).map_err(|e| format!("{}: {e}", to.display()))?;
                entries.push(rel);
            }
        }
        Ok(Some((entries, artifacts, bytes, derived)))
    })();
    match result {
        Ok(Some((entries, artifacts, bytes, derived))) => Ok(Fetched::Staged(Staged {
            url, staging, entries, artifacts, artifacts_admitted: false, bytes, marker, had, derived,
        })),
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

/// A pack of artifacts streamed in and checked against its SHA-256 ([`stream_pack`]), its artifacts not yet
/// ([`check_packs`]): its URL, its directory and its files there.
struct StreamedPack {
    url: String,
    root: PathBuf,
    files: Vec<PathBuf>,
}

/// The packs of the manifest `manifest` (at `url` on the server directory `server`) streamed into `staging` one after the
/// other, each in a directory of its own and checked against its SHA-256: they and their size.
fn stream_packs(server: &str, url: &str, manifest: &Manifest, staging: &Path, progress: bool) -> Result<(Vec<StreamedPack>, u64), String> {
    let mut packs = Vec::new();
    let mut bytes = 0;
    for (i, id) in manifest.packs.iter().enumerate() {
        if !is_sha256(id) { return Err(format!("{url}: a pack not named by a SHA-256: {id}")); }
        let pack_url = format!("{server}/{}", pack_path(id));
        let root = staging.join(format!("pack-{i}"));
        let (files, pack_bytes) = stream_pack(&pack_url, id, staging, &root, Role::Artifacts, progress)?;
        packs.push(StreamedPack { url: pack_url, root, files });
        bytes += pack_bytes;
    }
    Ok((packs, bytes))
}

/// The artifacts of the streamed packs `packs` of the manifest at `url`, on the server directory `server`, each checked
/// ([`stage_pack`]), no artifact in two of them.
fn check_packs(packs: Vec<StreamedPack>, url: &str, server: &str) -> Result<Vec<StagedArtifact>, String> {
    let mut seen = std::collections::HashSet::new();
    let mut artifacts = Vec::new();
    for pack in packs {
        for a in stage_pack(pack.files, &pack.url, &pack.root, server)? {
            if !seen.insert(a.hash) { return Err(format!("{url}: artifact {} in two packs", crate::artifact::hex(&a.hash))); }
            artifacts.push(a);
        }
    }
    Ok(artifacts)
}

/// A published build of a binary that `leap cache get --baseline=ID` takes the dependencies of
/// (`FORMAT/producers/ID.json` on the server, written with each release and nightly build of main): its build identity,
/// which ID is, its toolchain set's key and its Lean core (`leap-elab cache-identity`). Its baseline manifests are under
/// [`baseline_key`]s, apart from the manifests a binary takes under its own keys.
#[derive(serde::Deserialize)]
pub(crate) struct Producer {
    #[serde(rename = "buildId")]
    pub build_id: String,
    #[serde(rename = "baseKey")]
    pub base_key: String,
    #[serde(rename = "coreId")]
    pub core_id: String,
}

impl Producer {
    /// The key of the producer's baseline manifest of package `package` ([`baseline_key`]) for a workspace pinning
    /// `pins`, of its modules `modules`.
    pub(crate) fn key(&self, pins: &[(String, String)], package: &str, rev: &str, modules: &[BaselineModule]) -> Result<Hash, String> {
        let base = crate::artifact::of_hex(&self.base_key).ok().filter(|b| crate::artifact::hex(b) == self.base_key)
            .ok_or_else(|| format!("producer {}: a base key not in hex: {}", self.build_id, self.base_key))?;
        Ok(baseline_key(&self.build_id, &base, pins, package, rev, modules))
    }
}

/// A module of a baseline's package ([`baseline_key`]): its name, its Lake settings as the plan has them, and the
/// fingerprint of the native libraries it takes (empty when it takes none).
#[derive(serde::Serialize, serde::Deserialize, Clone, PartialEq, Debug)]
pub(crate) struct BaselineModule {
    pub name: String,
    pub settings: String,
    pub native: String,
}

/// The key of a baseline manifest (`FORMAT/baselines/KEY.json.zst`, [`baseline_path`]): of the producer of build
/// identity `build_id` over the toolchain set `base`, a workspace pinning the git packages `pins` (name and revision:
/// those it overrides too), and package `package` at revision `rev` with its modules of the workspace's plan `modules`,
/// each with its settings and native fingerprint. Each field is length-prefixed and each list counted, pins and
/// modules sorted, so that equal keys are of equal inputs (release/cache-key.py `--baseline` computes it too).
pub(crate) fn baseline_key(build_id: &str, base: &Hash, pins: &[(String, String)], package: &str, rev: &str, modules: &[BaselineModule]) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("leap dependency baseline v1");
    let field = |h: &mut blake3::Hasher, bytes: &[u8]| { h.update(&(bytes.len() as u64).to_le_bytes()); h.update(bytes); };
    field(&mut h, build_id.as_bytes());
    h.update(base);
    let mut pins = pins.to_vec();
    pins.sort();
    h.update(&(pins.len() as u64).to_le_bytes());
    for (name, rev) in &pins { field(&mut h, name.as_bytes()); field(&mut h, rev.as_bytes()); }
    field(&mut h, package.as_bytes());
    field(&mut h, rev.as_bytes());
    let mut modules: Vec<&BaselineModule> = modules.iter().collect();
    modules.sort_by(|a, b| a.name.cmp(&b.name));
    h.update(&(modules.len() as u64).to_le_bytes());
    for m in modules {
        field(&mut h, m.name.as_bytes());
        field(&mut h, m.settings.as_bytes());
        field(&mut h, m.native.as_bytes());
    }
    *h.finalize().as_bytes()
}

/// The path on the server of the baseline manifest of `key`: `FORMAT/baselines/KEY.json.zst`, apart from the manifests
/// a binary takes under its own keys.
pub(crate) fn baseline_path(key: &Hash) -> String {
    format!("{}/baselines/{}.json.zst", crate::artifact::hex(&crate::artifact::toolchain()), crate::artifact::hex(key))
}

/// The baseline manifest `manifest` of `key` into `out` (`OUT/FORMAT/baselines/KEY.json.zst`): its packs alone, no index
/// entry and nothing derived. Refused when `out` has one.
pub(crate) fn write_baseline(key: &Hash, packs: Vec<String>, out: &Path) -> Result<PathBuf, String> {
    let path = out.join(baseline_path(key));
    let dir = path.parent().expect("the baselines' directory");
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let manifest = Manifest { packs, index: Default::default(), derived: None };
    let staging = path.with_extension(format!("zst.{}.tmp", std::process::id()));
    let bytes = zstd::encode_all(&serde_json::to_vec(&manifest).expect("a manifest")[..], 19).map_err(|e| format!("{}: {e}", staging.display()))?;
    std::fs::write(&staging, bytes).map_err(|e| format!("{}: {e}", staging.display()))?;
    if !put(&staging, &path)? { return Err(format!("{}: packed already", path.display())); }
    Ok(path)
}

/// The producer `id` on the server ([`Producer`]), its metadata staged beside the user's cache `cache`.
pub(crate) fn producer(id: &str, cache: &Path) -> Result<Producer, String> {
    let named = !id.is_empty() && !id.starts_with('.') && id.bytes().all(|b| b.is_ascii_alphanumeric() || b"-_.".contains(&b));
    if !named { return Err(format!("a producer not named by a build identity: {id}")); }
    let url = format!("{}/{}/producers/{id}.json", url(), crate::artifact::hex(&crate::artifact::toolchain()));
    let staging = tempdir(cache, "producer")?;
    let path = staging.join("producer.json");
    let result = match fetch(&url, &path, false) {
        Ok(true) => std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))
            .and_then(|bytes| serde_json::from_slice::<Producer>(&bytes).map_err(|e| format!("{url}: {e}"))),
        Ok(false) => Err(format!("{url}: the server has no producer {id} of this binary's artifact format")),
        Err(e) => Err(e),
    };
    let _ = std::fs::remove_dir_all(&staging);
    let producer = result?;
    if producer.build_id != id { return Err(format!("{url}: the metadata of producer {}", producer.build_id)); }
    Ok(producer)
}

/// The artifacts of the server's baseline manifest of `key` ([`baseline_path`]) of the modules `select` takes, checked against their hashes and moved
/// into the user's cache `cache` (`store`, content-addressed, with the records of partial ones), each with the module
/// its header names: none when the server has no manifest of the key. Refused when it holds two artifacts of a module
/// taken. Its index entries, of the binary that built it, and its other artifacts are not taken.
pub(crate) fn fetch_artifacts(key: &Hash, cache: &Path, select: impl Fn(&str) -> bool, progress: bool) -> Result<Option<Vec<(String, Hash)>>, String> {
    let server = url();
    let url = format!("{server}/{}", baseline_path(key));
    remove_abandoned_downloads(cache);
    let staging = tempdir(cache, "download")?;
    leap_sys::process::remove_dir_at_exit(staging.clone());
    let result = (|| {
        let compressed = staging.join("manifest.json.zst");
        if !fetch(&url, &compressed, false)? { return Ok(None); }
        let file = std::fs::File::open(&compressed).map_err(|e| format!("{}: {e}", compressed.display()))?;
        let decoder = zstd::stream::read::Decoder::new(file).map_err(|e| format!("{url}: {e}"))?;
        let manifest: Manifest = serde_json::from_reader(std::io::BufReader::new(decoder)).map_err(|e| format!("{url}: {e}"))?;
        if !manifest.index.is_empty() || manifest.derived.is_some() { return Err(format!("{url}: not a baseline manifest of packs alone")); }
        let (packs, _) = stream_packs(&server, &url, &manifest, &staging, progress)?;
        let artifacts = check_packs(packs, &url, &server)?;
        let selected: Vec<StagedArtifact> = artifacts.into_iter().filter(|a| select(&a.module)).collect();
        let mut modules = std::collections::HashSet::new();
        if let Some(a) = selected.iter().find(|a| !modules.insert(a.module.as_str())) {
            return Err(format!("{url}: two artifacts of module {}", a.module));
        }
        move_artifacts(&selected, &url, cache)?;
        Ok(Some(selected.into_iter().map(|a| (a.module, a.hash)).collect()))
    })();
    let _ = std::fs::remove_dir_all(&staging);
    result
}

/// Whether `name` is a SHA-256 in lowercase hex, as packs are named.
fn is_sha256(name: &str) -> bool {
    name.len() == 64 && name.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// The pack `id` at `url`, of the role `role`, unpacked into `root` as it streams in and checked against its SHA-256,
/// which `id` is: its files and its size. With `progress`, curl's progress bar on standard error when it is a terminal.
fn stream_pack(url: &str, id: &str, staging: &Path, root: &Path, role: Role, progress: bool) -> Result<(Vec<PathBuf>, u64), String> {
    let mut curl = std::process::Command::new("curl");
    let progress = progress && std::io::IsTerminal::is_terminal(&std::io::stderr());
    let curl_err = staging.join(format!("curl-{id}.err"));
    // curl retries a server's transient error (HTTP 408, 429, 5xx), which comes before any of the pack's bytes; a retry
    // after some had been written would fail the SHA-256.
    curl.args([if progress { "--progress-bar" } else { "--silent" }, "--show-error", "--location", "--fail", "--retry", "2", "--output", "-"])
        .arg(url)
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
    // The pack streams from curl through the SHA-256 into the decoder and the untar, so that it is unpacked when it has
    // arrived. Its files enter the cache only after the whole pack matched its SHA-256.
    let files = match extract(&mut reader, url, root, role) {
        Ok(files) => files,
        Err(e) => {
            // A curl that failed itself (a server error, a dropped connection) ended the stream early: its error is the
            // cause. One still running is stopped before its output closes, so that it does not fail writing.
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
    if actual != id { return Err(format!("{url}: SHA-256 {actual}, not the pack's")); }
    Ok((files, bytes))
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

/// What a pack holds: a package's artifacts, or what a build derived from a dependency set.
#[derive(Clone, Copy, PartialEq)]
enum Role {
    /// `artifacts/NAME`, `partial/NAME` and `deferred`, which names its deferred pack.
    Artifacts,
    /// A kernel image's files ([`IMAGE_FILES`]), under no name.
    Image,
    /// A dependency snapshot's files, under `snapshots/NAME/`.
    Snapshot,
}

/// The zstd-compressed tar archive of a pack of the role `role`, `archive` (named `what` in errors), unpacked into
/// `staging`: its files' paths. A pack holds regular files of its role's paths, each once.
fn extract(archive: impl Read, what: &str, staging: &Path, role: Role) -> Result<Vec<PathBuf>, String> {
    let mut decoder = zstd::stream::read::Decoder::new(archive).map_err(|e| format!("{what}: {e}"))?;
    decoder.window_log_max(WINDOW_LOG).map_err(|e| format!("{what}: {e}"))?;
    let mut tar = tar::Archive::new(decoder);
    let mut files = Vec::new();
    let mut seen = std::collections::HashSet::new();
    for entry in tar.entries().map_err(|e| format!("{what}: {e}"))? {
        let mut entry = entry.map_err(|e| format!("{what}: {e}"))?;
        let rel = entry.path().map_err(|e| format!("{what}: {e}"))?.into_owned();
        let depth = rel.components().count();
        let safe = rel.components().all(|c| matches!(c, std::path::Component::Normal(_)))
            && match (role, rel.components().next().map(|c| c.as_os_str())) {
                (Role::Artifacts, Some(d)) if d == "artifacts" || d == "partial" => depth == 2,
                (Role::Artifacts, Some(d)) if d == "deferred" => depth == 1,
                (Role::Image, Some(d)) => depth == 1 && PACKED_IMAGE_FILES.iter().any(|f| d == *f),
                (Role::Snapshot, Some(d)) if d == "snapshots" => depth >= 3,
                _ => false,
            };
        if !safe || !entry.header().entry_type().is_file() {
            return Err(format!("{what}: unexpected entry {}", rel.display()));
        }
        if !seen.insert(rel.clone()) { return Err(format!("{what}: {} twice", rel.display())); }
        let to = staging.join(&rel);
        std::fs::create_dir_all(to.parent().expect("an entry's directory")).map_err(|e| format!("{}: {e}", to.display()))?;
        entry.unpack(&to).map_err(|e| format!("{}: {e}", to.display()))?;
        files.push(rel);
    }
    Ok(files)
}

/// The artifacts of a pack of artifacts (named `what` in errors) whose files `files` are under `root`, checked: each
/// against its hash, a prefix against its hash and its record, which the pack holds beside it, its deferred part in the
/// deferred pack the pack names, on `server` ([`deferred_path`]). A pack names a deferred pack exactly when it holds a
/// record, and a record only of an artifact it holds. Each is checked while its bytes are fresh: the sets made from the
/// store take its artifacts as they are ([`super::deps::DependencySet::write`]).
fn stage_pack(files: Vec<PathBuf>, what: &str, root: &Path, server: &str) -> Result<Vec<StagedArtifact>, String> {
    let hash_of = |name: &Path, ext: &str| name.to_str().and_then(|n| n.strip_suffix(ext)).and_then(|h| crate::artifact::of_hex(h).ok());
    let held: std::collections::HashSet<Hash> = files.iter().filter_map(|rel| hash_of(rel.strip_prefix("artifacts").ok()?, ".oleap")).collect();
    let mut records = 0;
    for rel in &files {
        let Ok(name) = rel.strip_prefix("partial") else { continue };
        if !hash_of(name, ".json").is_some_and(|h| held.contains(&h)) {
            return Err(format!("{what}: a record of no artifact it holds: {}", rel.display()));
        }
        records += 1;
    }
    let deferred_url = match files.iter().any(|rel| rel == Path::new("deferred")) {
        true => {
            let named = std::fs::read_to_string(root.join("deferred")).map_err(|e| format!("{what}: {e}"))?;
            if !is_sha256(&named) { return Err(format!("{what}: a deferred pack not named by a SHA-256: {named}")); }
            Some(format!("{server}/{}", deferred_path(&named)))
        }
        false => None,
    };
    if deferred_url.is_some() != (records > 0) {
        return Err(format!("{what}: a deferred pack named {}", if records > 0 { "by no file of records' pack" } else { "with no record" }));
    }
    let artifacts = root.join("artifacts");
    let checked = super::par::map(&files, |rel| {
        let Ok(name) = rel.strip_prefix("artifacts") else { return Ok(None) };
        let hash = hash_of(name, ".oleap").ok_or_else(|| format!("{what}: an artifact not named by its hash: {}", rel.display()))?;
        let Some(mut record) = super::partial::record(root, &hash).map_err(|e| format!("{what}: {e}"))? else {
            let a = crate::artifact::Artifact::open(&artifacts, &hash).map_err(|e| format!("{what}: {e}"))?;
            a.verify().map_err(|e| format!("{what}: {e}"))?;
            return Ok(Some(StagedArtifact { root: root.to_path_buf(), rel: rel.clone(), hash, module: a.header.module.clone(), record: None }));
        };
        let bytes = std::fs::read(root.join(rel)).map_err(|e| format!("{}: {e}", rel.display()))?;
        super::partial::check_prefix(&bytes, &hash, &record).map_err(|e| format!("{what}: {}: {e}", rel.display()))?;
        if record.deferred.url != DEFERRED { return Err(format!("{what}: {}'s record names another deferred pack", rel.display())); }
        record.deferred.url = deferred_url.clone().expect("a deferred pack of a pack with records");
        let module = crate::artifact::Artifact::head(&bytes).map_err(|e| format!("{what}: {}: {e}", rel.display()))?.module;
        Ok(Some(StagedArtifact { root: root.to_path_buf(), rel: rel.clone(), hash, module, record: Some(record) }))
    });
    Ok(checked.into_iter().collect::<Result<Vec<_>, String>>()?.into_iter().flatten().collect())
}

/// The checked artifacts `artifacts` of a manifest's packs (named `what` in errors) into the user's cache `cache`, which
/// content-addresses them, unless it has them: each prefix with its record, which admits it, first.
fn move_artifacts(artifacts: &[StagedArtifact], what: &str, cache: &Path) -> Result<(), String> {
    for a in artifacts {
        let Some(record) = &a.record else { continue };
        super::partial::admit(cache, &a.hash, record, &a.root.join(&a.rel)).map_err(|e| format!("{what}: {e}"))?;
    }
    for a in artifacts.iter().filter(|a| a.record.is_none()) {
        let to = cache.join(&a.rel);
        if to.exists() { continue; }
        std::fs::create_dir_all(to.parent().expect("a cache directory")).map_err(|e| format!("{}: {e}", to.display()))?;
        std::fs::rename(a.root.join(&a.rel), &to).map_err(|e| format!("{}: {e}", to.display()))?;
    }
    Ok(())
}

/// The index entries of a staged manifest's files `files` in `staging`, whose artifacts are in the user's cache `cache`
/// ([`move_artifacts`]), into it.
fn admit_entries(files: &[PathBuf], staging: &Path, cache: &Path) -> Result<(), String> {
    for rel in files.iter().filter(|rel| rel.starts_with("index")) {
        let to = cache.join(rel);
        // A file the cache has stays, but an index entry scoped to source paths yields to the manifest's portable one.
        if to.exists() && !super::user_cache::yields_to(&to, &staging.join(rel)) { continue; }
        std::fs::create_dir_all(to.parent().expect("a cache directory")).map_err(|e| format!("{}: {e}", to.display()))?;
        std::fs::rename(staging.join(rel), &to).map_err(|e| format!("{}: {e}", to.display()))?;
    }
    Ok(())
}

/// What a build derived from the dependency set `set` (its key) that the user's cache `cache` has complete, for a pack
/// each: the kernel image's directory with its files ([`IMAGE_FILES`], under no name), and the dependency snapshot's
/// sealed files relative to `cache` with the visibility cache and parser import plan a build added to it. The startup caches stay:
/// the images' ones, keyed by the images' content, cost more to download than a first build takes to make them
/// (Mathlib's: 47 MB compressed against 0.4 s), and the others are keyed by this machine's files.
pub(crate) struct DerivedFiles {
    pub image: Option<(PathBuf, Vec<PathBuf>)>,
    pub snapshot: Option<Vec<PathBuf>>,
}

/// [`DerivedFiles`] of the set `set` in the user's cache `cache`.
pub(crate) fn derived_files(cache: &Path, set: &Hash) -> Result<DerivedFiles, String> {
    let snapshots = cache.join("snapshots");
    let image_name = super::cache::KernelImageKeys::dependencies().key(set);
    let image = super::cache::snapshot_complete(&snapshots.join(&image_name), &image_name).then(|| {
        let dir = snapshots.join(&image_name);
        let files = IMAGE_FILES.iter().map(PathBuf::from).filter(|f| dir.join(f).is_file()).collect();
        (dir, files)
    });
    // The snapshot's sealed files, and the visibility cache the first process loading it added
    // ([`crate::modules::VISIBILITY_CACHE`]), which its directory keys by the set and the binary: the other caches a
    // process adds to it are this machine's.
    let snapshot_name = super::cache::dependency_set(set);
    let rel = Path::new("snapshots").join(&snapshot_name);
    let visibility = cache.join(&rel).join(crate::modules::VISIBILITY_CACHE).is_file();
    let parsers: Vec<String> = match std::fs::read_dir(cache.join(&rel)) {
        Ok(entries) => entries.flatten().filter_map(|e| e.file_name().into_string().ok()).filter(|n| is_parser_cache(n)).collect(),
        Err(_) => Vec::new(),
    };
    let snapshot = super::cache::sealed_files(&cache.join(&rel), &snapshot_name).map_err(|e| format!("{}: {e}", rel.display()))?
        .map(|mut files| {
            if visibility { files.push(crate::modules::VISIBILITY_CACHE.into()); }
            files.extend(parsers);
            files.sort();
            files.into_iter().map(|f| rel.join(f)).collect()
        });
    Ok(DerivedFiles { image, snapshot })
}

/// Whether `name` is the parser cache a build adds to a dependency snapshot after its seal that travels with it: the
/// parser import plan (`parser-plan-KEY.bin`), under a key of its inputs' contents and the set, which a build over the
/// same set and binary computes alike on any machine, and which a build reading it checks whole before it interns its
/// names, making it again when it does not read. The base parsers (`parsers-base-KEY.bin`) stay: a build reads them
/// trusting them whole.
fn is_parser_cache(name: &str) -> bool {
    name.strip_prefix("parser-plan-").and_then(|rest| rest.strip_suffix(".bin"))
        .is_some_and(|key| key.len() == 64 && key.bytes().all(|b| b.is_ascii_hexdigit()))
}

/// The manifest `manifest` of `key`, as `OUT/FORMAT/manifests/KEY.json.zst`: refused when `OUT` has one, a manifest of
/// another workspace's build that its consumers rely on, also when two packers write it at once. Its path.
pub(crate) fn write_manifest(key: &Hash, manifest: &Manifest, out: &Path) -> Result<PathBuf, String> {
    let path = out.join(manifest_path(key));
    let dir = path.parent().expect("the manifests' directory");
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let staging = path.with_extension(format!("zst.{}-{n}.tmp", std::process::id()));
    let bytes = zstd::encode_all(&serde_json::to_vec(manifest).expect("a manifest")[..], 19).map_err(|e| format!("{}: {e}", staging.display()))?;
    std::fs::write(&staging, bytes).map_err(|e| format!("{}: {e}", staging.display()))?;
    if !put(&staging, &path)? { return Err(format!("{}: packed already", path.display())); }
    Ok(path)
}

/// The pack of the cache files `files` (paths relative to the user's cache `cache`): zstd at level 19 with a window of
/// 2^`WINDOW_LOG`, compressed on `threads` threads, its files in the order `files` gives them and their tar headers
/// without owner or time, so that the same files make the same bytes. It goes to `OUT/FORMAT/packs/ID.tar.zst`, ID its
/// SHA-256, with its artifacts' deferred parts beside it in a deferred pack named by its own SHA-256, which the pack's
/// `deferred` file names; `OUT` keeps either when it has it. Its ID and path.
pub(crate) fn write_pack(cache: &Path, files: &[PathBuf], out: &Path, threads: u32) -> Result<(String, PathBuf), String> {
    let dir = out.join(pack_path("x")).parent().expect("the packs' directory").to_path_buf();
    std::fs::create_dir_all(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let n = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let staging = dir.join(format!(".pack-{}-{n}.tmp", std::process::id()));
    let file = std::fs::File::create(&staging).map_err(|e| format!("{}: {e}", staging.display()))?;
    let mut encoder = zstd::stream::write::Encoder::new(file, 19).map_err(|e| format!("{}: {e}", staging.display()))?;
    encoder.long_distance_matching(true).and_then(|_| encoder.window_log(WINDOW_LOG)).and_then(|_| encoder.multithread(threads))
        .map_err(|e| format!("{}: {e}", staging.display()))?;
    // Each artifact's cut. One that has nothing past it goes whole; the others' suffixes go to the deferred pack in
    // frames of FRAME artifacts in the pack's order, compressed in parallel and written in order.
    let artifacts: Vec<(&PathBuf, Hash)> = files.iter().filter_map(|rel| {
        let name = rel.strip_prefix("artifacts").ok()?.to_str()?.strip_suffix(".oleap")?;
        Some((rel, crate::artifact::of_hex(name).ok()?))
    }).collect();
    let cuts = super::par::map(&artifacts, |(rel, hash)| {
        // A partial artifact of the packer's cache, which a `get` put there, completes first: a pack holds artifacts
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
    let deferred_staging = staging.with_extension("deferred.tmp");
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
            None => {
                // A file taken whole streams in under a header of a regular file of its size alone, as the cut ones do.
                let file = std::fs::File::open(cache.join(rel)).map_err(|e| format!("{}: {e}", rel.display()))?;
                let mut header = tar::Header::new_gnu();
                header.set_size(file.metadata().map_err(|e| format!("{}: {e}", rel.display()))?.len());
                header.set_mode(0o644);
                header.set_mtime(0);
                header.set_entry_type(tar::EntryType::Regular);
                tar.append_data(&mut header, rel, file).map_err(|e| format!("{}: {e}", rel.display()))?;
            }
        }
    }
    for &(_, hash, _, _) in &split {
        let path = Path::new("partial").join(format!("{}.json", crate::artifact::hex(&hash)));
        entry(&mut tar, &path, &serde_json::to_vec(&records[&hash]).expect("a record"))?;
    }
    // The deferred pack, by its SHA-256, which the pack's own then covers.
    let deferred_id = (!split.is_empty()).then(|| sha256(&deferred_staging)).transpose()?;
    if let Some(deferred_id) = &deferred_id { entry(&mut tar, Path::new("deferred"), deferred_id.as_bytes())?; }
    let encoder = tar.into_inner().map_err(|e| format!("{}: {e}", staging.display()))?;
    let mut file = encoder.finish().map_err(|e| format!("{}: {e}", staging.display()))?;
    file.flush().map_err(|e| format!("{}: {e}", staging.display()))?;
    drop(file);
    let id = sha256(&staging)?;
    let pack = out.join(pack_path(&id));
    // Each goes in unless `OUT` has it, the same bytes: the deferred pack first, which the pack names.
    match &deferred_id {
        Some(deferred_id) => { put(&deferred_staging, &out.join(deferred_path(deferred_id)))?; }
        None => { let _ = std::fs::remove_file(&deferred_staging); }
    }
    put(&staging, &pack)?;
    Ok((id, pack))
}

/// The file `staged` in place at `path` unless a file is there, which stays: whether it went in. A link, so that two
/// writers of one path never both succeed, nor does either replace the other's.
fn put(staged: &Path, path: &Path) -> Result<bool, String> {
    let linked = std::fs::hard_link(staged, path);
    let _ = std::fs::remove_file(staged);
    match linked {
        Ok(()) => Ok(true),
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => Ok(false),
        Err(e) => Err(format!("{}: {e}", path.display())),
    }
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

/// A new directory in `dir` of this process, apart from its others: a `get` stages each package's manifest and packs.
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

    /// [`baseline_key`] of `a_baseline_key_is_of_its_inputs`'s inputs.
    const BASELINE_KEY_VECTOR: &str = "675836fe22c37b19d45bad1e8d5700941a7b4c5c3eaeb93127a446fe98694ec3";

    /// A download from `server` admitted with every module its artifacts are of and every index key it stages.
    fn get_from(server: &str, key: &Hash, cache: &Path, derived: bool, downloading: impl FnOnce()) -> Result<Got, String> {
        let none = DependencyGraph(Vec::new());
        get_with(server, key, cache, derived.then_some(&none), |_| Err("no set here".into()), downloading)
    }

    /// [`get_from`] for a workspace of the dependency modules `graph`, whose admission of what the build derived takes
    /// the set `reconstruct` makes, in a cache that never needs to make its toolchain image.
    fn get_with(server: &str, key: &Hash, cache: &Path, graph: Option<&DependencyGraph>,
        reconstruct: impl FnOnce(&DerivedRefs) -> Result<VerifiedSet, String>, downloading: impl FnOnce()) -> Result<Got, String>
    {
        get_making(server, key, cache, graph, reconstruct, || panic!("a toolchain image made"), downloading)
    }

    /// [`get_with`], making the toolchain image with `make_toolchain_image` when an image to install needs it.
    fn get_making(server: &str, key: &Hash, cache: &Path, graph: Option<&DependencyGraph>,
        reconstruct: impl FnOnce(&DerivedRefs) -> Result<VerifiedSet, String>, make_toolchain_image: impl FnOnce() -> Result<(), String>,
        downloading: impl FnOnce()) -> Result<Got, String>
    {
        match download_from(server, key, cache, graph, false, downloading)? {
            Fetched::Staged(mut staged) => {
                staged.admit_artifacts(cache, |_| true)?;
                let keys = staged.index_keys().into_iter().collect();
                let got = staged.admit(cache, &keys)?;
                if let Some(derived) = staged.admit_derived(cache, reconstruct, make_toolchain_image) { derived?; }
                Ok(got)
            }
            Fetched::Had => Ok(Got::Had),
            Fetched::Missing => Ok(Got::Missing),
        }
    }

    /// The artifacts of the files `files` a pack (named `what`) unpacked into `staging`, checked, into the cache `cache`.
    fn admit_artifacts(files: &[PathBuf], what: &str, staging: &Path, cache: &Path) -> Result<(), String> {
        move_artifacts(&stage_pack(files.to_vec(), what, staging, "")?, what, cache)
    }

    /// The index entry of an artifact `hash`, as a build writes it.
    fn entry(hash: &Hash) -> serde_json::Value {
        serde_json::json!({"artifact": crate::artifact::hex(hash), "reads": [], "messages": ""})
    }

    /// A pack of `files` of `from` taken whole, as `write_pack` would were they not artifacts it cuts, in `out` under its
    /// SHA-256: for inputs `write_pack` refuses. Its ID.
    fn pack_of(from: &Path, files: &[PathBuf], out: &Path) -> String {
        let staging = out.join("pack.tmp");
        std::fs::create_dir_all(out).unwrap();
        let mut tar = tar::Builder::new(zstd::stream::write::Encoder::new(std::fs::File::create(&staging).unwrap(), 3).unwrap());
        for rel in files { tar.append_path_with_name(from.join(rel), rel).unwrap(); }
        tar.into_inner().unwrap().finish().unwrap();
        let id = sha256(&staging).unwrap();
        let pack = out.join(pack_path(&id));
        std::fs::create_dir_all(pack.parent().unwrap()).unwrap();
        std::fs::rename(&staging, &pack).unwrap();
        id
    }

    /// A manifest's packs' artifacts enter only when they are of its package's modules, and its index entries only under
    /// the keys its caller computed for them: an artifact of another module refuses the manifest, nothing of it entering;
    /// an entry under another key refuses it, its entries, derived files and marker kept out, its artifacts, which the
    /// store content-addresses, in. An entry not named by its key, or not of an entry's form, refuses it at download.
    #[test]
    fn a_manifest_enters_under_its_keys_alone() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-keys-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let from = root.join("from");
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), b"records");
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        let (own, other) = ([1u8; 32], [2u8; 32]);
        let key = [7; 32];
        let out = root.join("out");
        let (id, _) = write_pack(&from, std::slice::from_ref(&artifact), &out, 2).unwrap();
        let index = [own, other].iter().map(|k| (crate::artifact::hex(k), entry(&hash))).collect();
        write_manifest(&key, &Manifest { packs: vec![id.clone()], index, derived: None }, &out).unwrap();
        // A manifest once written stays: another under its key is refused.
        assert!(write_manifest(&key, &Manifest::default(), &out).is_err());
        let server = serve(out.clone());
        let admitted = |cache: &Path, module: &str, keys: &[[u8; 32]]| match download_from(&server, &key, cache, Some(&other_graph()), false, || {}).unwrap() {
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
        for (name, value) in [(lettered.to_uppercase(), entry(&hash)), ("k".to_string(), entry(&hash)), ("../../x".to_string(), entry(&hash)), (lettered, serde_json::json!({"artifact": "a"}))] {
            let out = root.join("out-bad");
            let _ = std::fs::remove_dir_all(&out);
            write_manifest(&[8; 32], &Manifest { packs: vec![id.clone()], index: [(name.clone(), value)].into(), derived: None }, &out).unwrap();
            std::fs::create_dir_all(out.join(pack_path(&id)).parent().unwrap()).unwrap();
            std::fs::copy(root.join("out").join(pack_path(&id)), out.join(pack_path(&id))).unwrap();
            let into = root.join("into");
            assert!(download_from(&serve(out), &[8; 32], &into, Some(&other_graph()), false, || {}).is_err(), "{name}");
            assert!(!into.join("index").join(&name).exists(), "{name}");
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A pack unpacks into another cache as the files it was packed from; the same files make the same pack, whatever
    /// the threads that compress it. A pack holds no index entries, and an artifact not named by its hash, or whose bytes
    /// are not its hash's, enters no store.
    #[test]
    fn pack_then_unpack() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, to, out) = (root.join("from"), root.join("to"), root.join("out"));
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), b"records");
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        let files = [artifact.clone()];
        let (id, pack) = write_pack(&from, &files, &out, 2).unwrap();
        assert_eq!(id, sha256(&pack).unwrap());
        for threads in [1, 4] {
            assert_eq!(write_pack(&from, &files, &root.join(format!("out-{threads}")), threads).unwrap().0, id, "{threads} threads");
        }
        assert_eq!(write_pack(&from, &files, &out, 2).unwrap().0, id, "packed again");
        let staging = tempdir(&to, "test").unwrap();
        let unpack = |pack: &Path, staging: &Path, cache: &Path| -> Result<usize, String> {
            let what = pack.display().to_string();
            let files = extract(std::fs::File::open(pack).unwrap(), &what, staging, Role::Artifacts)?;
            admit_artifacts(&files, &what, staging, cache)?;
            admit_entries(&files, staging, cache)?;
            Ok(files.len())
        };
        // The artifact's prefix, its record and the name of the deferred pack, which is beside the pack.
        assert_eq!(unpack(&pack, &staging, &to).unwrap(), 3);
        let deferred = std::fs::read_to_string(staging.join("deferred")).unwrap();
        assert_eq!(deferred, sha256(&out.join(deferred_path(&deferred))).unwrap());
        let record = super::super::partial::record(&to, &hash).unwrap().unwrap();
        assert_eq!(record.cold_exts, Some(vec!["Lean.declRangeExt".to_string()]), "the cold extensions the module data names");
        let whole = std::fs::read(from.join(&artifact)).unwrap();
        assert_eq!(std::fs::read(to.join(&artifact)).unwrap(), &whole[..record.cut as usize]);
        std::fs::create_dir_all(from.join("index")).unwrap();
        std::fs::write(from.join("index/k"), "{}").unwrap();
        for (name, bytes) in [("a.oleap", std::fs::read(from.join(&artifact)).unwrap()), (artifact.file_name().unwrap().to_str().unwrap(), b"other".to_vec()), ("k", b"{}".to_vec())] {
            let bad = root.join("bad");
            let _ = std::fs::remove_dir_all(&bad);
            let rel = if name == "k" { PathBuf::from("index/k") } else { PathBuf::from("artifacts").join(name) };
            std::fs::create_dir_all(bad.join(rel.parent().unwrap())).unwrap();
            std::fs::write(bad.join(&rel), bytes).unwrap();
            let out = root.join("out-bad").join(name);
            let id = pack_of(&bad, std::slice::from_ref(&rel), &out);
            let into = root.join("into");
            let staging = tempdir(&into, "test").unwrap();
            assert!(unpack(&out.join(pack_path(&id)), &staging, &into).is_err(), "{name}");
            assert!(!into.join(&rel).exists(), "{name}");
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A producer cache with what a build derived from a two-module set (one toolchain module, `Init`, then `B`): its
    /// kernel image and its snapshot, sealed under their names, neither of which loads, and a startup cache, which stays.
    /// The set as a consumer makes it.
    fn derived_fixture(from: &Path) -> VerifiedSet {
        let set = fixture_set();
        let key = set.key;
        let image = from.join("snapshots").join(super::super::cache::KernelImageKeys::dependencies().key(&key));
        std::fs::create_dir_all(&image).unwrap();
        std::fs::write(image.join("kernel.image"), super::super::slim_image::fixture_image(&[(8, b"toolchainrestof B".repeat(8))])).unwrap();
        seed_toolchain_image(from, &set);
        std::fs::write(image.join(super::super::driver::KERNEL_SECTIONS_FILE),
            super::super::driver::encode_kernel_sections_pairs(&[(0, [0x11; 32]), (1, [0x22; 32])])).unwrap();
        super::super::cache::seal(&image, image.file_name().unwrap().to_str().unwrap()).unwrap();
        let snapshot = from.join("snapshots").join(super::super::cache::dependency_set(&key));
        std::fs::create_dir_all(&snapshot).unwrap();
        std::fs::write(snapshot.join("data.bin"), b"a snapshot").unwrap();
        super::super::cache::seal(&snapshot, snapshot.file_name().unwrap().to_str().unwrap()).unwrap();
        std::fs::create_dir_all(from.join("startup/abc")).unwrap();
        std::fs::write(from.join("startup/abc/olean-entries.bin"), b"entries").unwrap();
        set
    }

    /// The toolchain image of [`derived_fixture`]'s set in the user's cache `cache`, over which its image is slim.
    fn seed_toolchain_image(cache: &Path, set: &VerifiedSet) {
        let root = cache.join("snapshots");
        let name = super::super::cache::KernelImageKeys::dependencies().key(&set.toolchain_artifacts);
        let staged = cache.join("toolchain-image").join(&name);
        std::fs::create_dir_all(&staged).unwrap();
        std::fs::create_dir_all(&root).unwrap();
        std::fs::write(staged.join("kernel.image"), super::super::slim_image::fixture_image(&[(8, b"toolchain".repeat(8))])).unwrap();
        super::super::cache::seal(&staged, &name).unwrap();
        assert!(super::super::cache::install(&root, &staged).unwrap());
    }

    /// The image pack's files of the image directory `dir` of a producer cache `from` ([`derived_files`]), in `to`: the
    /// image in its slim form over the toolchain image of `set`.
    fn slim_files(from: &Path, dir: &Path, files: &[PathBuf], set: &VerifiedSet, to: &Path) -> Vec<PathBuf> {
        std::fs::create_dir_all(to).unwrap();
        let (base, _lease) = toolchain_image(&from.join("snapshots"), &set.toolchain_artifacts).expect("the toolchain image");
        files.iter().map(|f| {
            if f == Path::new("kernel.image") {
                super::super::slim_image::write_file(&dir.join(f), &base, &to.join(SLIM_IMAGE)).unwrap();
                PathBuf::from(SLIM_IMAGE)
            } else {
                std::fs::copy(dir.join(f), to.join(f)).unwrap();
                f.clone()
            }
        }).collect()
    }

    /// The set of [`derived_fixture`], as a consumer makes it.
    fn fixture_set() -> VerifiedSet {
        let module = |name: &str, artifact: u8, kernel: u8| SetModule {
            name: name.into(), artifact: [artifact; 32], path: PathBuf::from("/nonexistent"), constants: (0, 0), kernel: [kernel; 32], imports: vec![],
        };
        let modules = vec![module("Init", 1, 0x11), module("B", 2, 0x22)];
        let key = super::super::deps::DependencySet::key_of(modules.iter().map(|m| &m.artifact));
        VerifiedSet { key, toolchain: 1, toolchain_artifacts: super::super::deps::DependencySet::key_of(&[[1u8; 32]]), modules, authority: vec![[2; 32]] }
    }

    /// The set of [`fixture_set`]'s modules but another key.
    fn other_set() -> VerifiedSet {
        VerifiedSet { key: [9; 32], ..fixture_set() }
    }

    /// A workspace of the fixture's set, `B` alone, and one of no dependency module.
    fn set_graph() -> DependencyGraph { DependencyGraph(vec![("B".into(), vec![])]) }
    fn other_graph() -> DependencyGraph { DependencyGraph(vec![]) }

    /// The parser cache a snapshot ships is the import plan under a full key, and nothing else.
    #[test]
    fn parser_caches_are_named_by_their_keys() {
        let key = "a".repeat(64);
        assert!(is_parser_cache(&format!("parser-plan-{key}.bin")));
        for name in [format!("parser-plan-{}.bin", &key[1..]), format!("parser-plan-{key}.bin.tmp"), format!("parsers-base-{key}.bin"),
                     "parser-plan-.bin".to_string(), format!("parser-plan-{}.bin", "g".repeat(64)), "nodes.bin".to_string()] {
            assert!(!is_parser_cache(&name), "{name}");
        }
    }

    /// A baseline key of fixed inputs: release/cache-key.py `--baseline` computes the same (deferred-tier.sh checks it).
    #[test]
    fn a_baseline_key_is_of_its_inputs() {
        let modules = [BaselineModule { name: "B".into(), settings: "[]".into(), native: String::new() },
            BaselineModule { name: "A".into(), settings: "{}".into(), native: "n".into() }];
        let pins = [("dep".to_string(), "2".repeat(40)), ("base".to_string(), "1".repeat(40))];
        let key = baseline_key("build", &[7; 32], &pins, "dep", &"2".repeat(40), &modules);
        assert_eq!(crate::artifact::hex(&key), BASELINE_KEY_VECTOR);
        let reordered = [modules[1].clone(), modules[0].clone()];
        assert_eq!(baseline_key("build", &[7; 32], &[pins[1].clone(), pins[0].clone()], "dep", &"2".repeat(40), &reordered), key);
        assert_ne!(baseline_key("build", &[7; 32], &pins, "dep", &"2".repeat(40), &modules[..1]), key);
        assert_ne!(baseline_key("build", &[7; 32], &pins[..1], "dep", &"2".repeat(40), &modules), key);
    }

    /// The closure of roots: the modules they import, transitively, and themselves, and no other.
    #[test]
    fn a_graph_is_the_closure_of_its_roots_alone() {
        let graph = DependencyGraph(vec![("A".into(), vec![]), ("B".into(), vec!["A".into()]), ("C".into(), vec!["B".into()])]);
        assert!(graph.is_closure_of(&["C".into()]));
        assert!(graph.is_closure_of(&["B".into(), "C".into()]));
        assert!(!graph.is_closure_of(&["B".into()]));
        assert!(!graph.is_closure_of(&["D".into()]));
        assert!(!graph.is_closure_of(&[]));
    }

    /// What a build derived from a set travels in packs of their own, the startup caches staying, and enters a consumer's
    /// cache only for the set it makes itself when that is the set the manifest names, and only when it loads: an image
    /// without its file, an empty one, one whose sections are not the set's or one that does not load, and a snapshot that
    /// does not load, each install nothing and leave the marker unwritten. A workspace of other modules than the set's
    /// does not download the snapshot.
    #[test]
    fn derived_files_install_for_their_set_alone() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-derived-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, out) = (root.join("from"), root.join("out"));
        let set = derived_fixture(&from);
        let derived = derived_files(&from, &set.key).unwrap();
        let (dir, files) = derived.image.expect("the image");
        assert_eq!(files, [PathBuf::from("kernel.image"), PathBuf::from(super::super::driver::KERNEL_SECTIONS_FILE)]);
        let slim = root.join("slim");
        let files = slim_files(&from, &dir, &files, &set, &slim);
        let dir = slim;
        let snapshot_files = derived.snapshot.expect("the snapshot");
        assert!(snapshot_files.iter().all(|f| f.starts_with("snapshots")), "{snapshot_files:?}");
        let snapshot = write_pack(&from, &snapshot_files, &out, 2).unwrap().0;
        let image_name = super::super::cache::KernelImageKeys::dependencies().key(&set.key);
        let snapshot_name = super::super::cache::dependency_set(&set.key);
        let installed = |cache: &Path, name: &str| super::super::cache::snapshot_complete(&cache.join("snapshots").join(name), name);
        // A manifest of key `n` whose image pack holds `files` of `dir`.
        let publish = |n: u8, dir: &Path, files: &[PathBuf]| {
            let image = write_pack(dir, files, &out, 2).unwrap().0;
            let refs = DerivedRefs { set: crate::artifact::hex(&set.key), roots: vec!["B".into()], image: Some(image), snapshot: Some(snapshot.clone()) };
            write_manifest(&[n; 32], &Manifest { packs: vec![], index: Default::default(), derived: Some(refs) }, &out).unwrap();
            [n; 32]
        };
        let key = publish(7, &dir, &files);
        let server = serve(out.clone());
        let made = std::cell::Cell::new(0);
        // A get into the cache `cache` with its toolchain image, of a workspace of `graph` that makes `set`, refused.
        let refused = |cache: &str, key: &Hash, graph: &DependencyGraph, set: VerifiedSet| -> String {
            let cache = root.join(cache);
            seed_toolchain_image(&cache, &fixture_set());
            let e = get_with(&server, key, &cache, Some(graph), |_| Ok(set), || {}).map(|_| ()).unwrap_err();
            assert!(!installed(&cache, &image_name) && !installed(&cache, &snapshot_name), "{e}");
            assert!(derived_missing(key, &cache, graph), "{e}");
            e
        };
        // Another set than the named one.
        let e = refused("other", &key, &set_graph(), other_set());
        assert!(e.contains("not the one"), "{e}");
        // The named set, whose image and snapshot do not load.
        let e = refused("to", &key, &set_graph(), fixture_set());
        assert!(e.contains("kernel.image") && e.contains("the snapshot: not the files a build writes"), "{e}");
        // A workspace of other modules: the image alone.
        let e = refused("fewer", &key, &other_graph(), fixture_set());
        assert!(e.contains("kernel.image") && !e.contains("the snapshot"), "{e}");
        // A cache without this binary's toolchain image, over which the image is slim: it makes it for the image alone,
        // and a failure to make it refuses the image, while the package and the snapshot's own admission stand.
        let bare = root.join("bare");
        let make = || { made.set(made.get() + 1); Err("no toolchain here".to_string()) };
        let e = get_making(&server, &key, &bare, Some(&set_graph()), |_| Ok(fixture_set()), make, || {}).map(|_| ()).unwrap_err();
        assert!(e.contains("the kernel image: no toolchain here") && e.contains("the snapshot: not the files a build writes"), "{e}");
        assert_eq!(made.get(), 1);
        assert!(had(&key, &bare) && derived_missing(&key, &bare, &set_graph()), "{e}");
        let unmade = root.join("unmade");
        let e = get_making(&server, &key, &unmade, Some(&other_graph()), |_| Ok(fixture_set()), || { made.set(made.get() + 1); Ok(()) }, || {})
            .map(|_| ()).unwrap_err();
        assert!(e.contains("toolchain image is not here"), "{e}");
        assert_eq!(made.get(), 2);
        // A set other than the one named makes no toolchain image.
        let e = get_making(&server, &key, &root.join("bare-other"), Some(&set_graph()), |_| Ok(other_set()), make, || {}).map(|_| ()).unwrap_err();
        assert!(e.contains("not the one"), "{e}");
        assert_eq!(made.get(), 2);
        // An image whose sections replay a module's other section.
        let mut wrong = fixture_set();
        wrong.modules[1].kernel = [0x33; 32];
        let e = refused("wrong", &key, &set_graph(), wrong);
        assert!(e.contains("its sections are not the set's"), "{e}");
        // An image of its section order alone, and one whose slim image is damaged.
        let sections = publish(8, &dir, &files[1..]);
        let e = refused("sections", &sections, &set_graph(), fixture_set());
        assert!(e.contains("kernel.slim: No such file"), "{e}");
        let damaged = root.join("damaged");
        std::fs::create_dir_all(&damaged).unwrap();
        let mut bytes = std::fs::read(dir.join(SLIM_IMAGE)).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        std::fs::write(damaged.join(SLIM_IMAGE), bytes).unwrap();
        std::fs::copy(dir.join(&files[1]), damaged.join(&files[1])).unwrap();
        let damaged = publish(9, &damaged, &files);
        let e = refused("damaged", &damaged, &set_graph(), fixture_set());
        assert!(e.contains("not the image it was made of"), "{e}");
        assert!(!root.join("to/startup").exists());
        let _ = std::fs::remove_dir_all(&root);
    }

    /// A manifest of two packs of cut artifacts, each with its own deferred pack: both download, and `get --full`'s
    /// completion completes the artifacts of each from its own deferred pack. A pack is refused whole when it holds a
    /// record without naming a deferred pack, a file twice, or a file of another role, and a manifest when it names an
    /// artifact in two packs.
    #[test]
    fn packs_hold_their_own_role_and_deferred_parts() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-packs-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, out) = (root.join("from"), root.join("out"));
        // Two artifacts whose deferred parts differ, so that their packs name two deferred packs.
        let hashes = [(b"records one".as_slice(), 4u8), (b"records two", 5)].map(|(r, c)| super::super::partial::tests::artifact_with(&from.join("artifacts"), r, &[c; 5000]));
        let rels = hashes.map(|h| crate::artifact::path(Path::new("artifacts"), &h));
        let ids: Vec<String> = rels.iter().map(|rel| write_pack(&from, std::slice::from_ref(rel), &out, 2).unwrap().0).collect();
        let index = hashes.iter().enumerate().map(|(i, h)| (crate::artifact::hex(&[i as u8 + 1; 32]), entry(h))).collect();
        let key = [7; 32];
        write_manifest(&key, &Manifest { packs: ids.clone(), index, derived: None }, &out).unwrap();
        let server = serve(out.clone());
        let full = root.join("full");
        assert!(matches!(get_from(&server, &key, &full, false, || {}), Ok(Got::Unpacked { modules: 2, .. })));
        let urls: std::collections::HashSet<String> = hashes.iter().map(|h| super::super::partial::record(&full, h).unwrap().unwrap().deferred.url).collect();
        assert_eq!(urls.len(), 2, "each pack's own deferred pack");
        assert_eq!(super::super::partial::complete_all(&full, &hashes).unwrap(), 2);
        for (h, rel) in hashes.iter().zip(&rels) { assert_eq!(std::fs::read(full.join(rel)).unwrap(), std::fs::read(from.join(rel)).unwrap(), "{}", crate::artifact::hex(h)); }
        // The files of the first pack, to pack again wrongly.
        let unpacked = root.join("unpacked");
        let files = extract(std::fs::File::open(out.join(pack_path(&ids[0]))).unwrap(), "pack", &unpacked, Role::Artifacts).unwrap();
        std::fs::create_dir_all(unpacked.join("snapshots/s")).unwrap();
        std::fs::write(unpacked.join("snapshots/s/data.bin"), b"x").unwrap();
        let without_deferred: Vec<PathBuf> = files.iter().filter(|f| *f != Path::new("deferred")).cloned().collect();
        let twice: Vec<PathBuf> = files.iter().chain(files.first()).cloned().collect();
        let mixed: Vec<PathBuf> = files.iter().cloned().chain([PathBuf::from("snapshots/s/data.bin")]).collect();
        for (name, files) in [("without its deferred pack", without_deferred), ("a file twice", twice), ("a derived file", mixed)] {
            let bad = root.join("bad").join(name.replace(' ', "-"));
            let id = pack_of(&unpacked, &files, &bad);
            std::fs::create_dir_all(bad.join(deferred_path("x")).parent().unwrap()).unwrap();
            for d in std::fs::read_dir(out.join(pack_path(&ids[0])).parent().unwrap()).unwrap().flatten() {
                if d.file_name().to_string_lossy().ends_with(".deferred") { std::fs::copy(d.path(), bad.join(pack_path("x")).with_file_name(d.file_name())).unwrap(); }
            }
            write_manifest(&key, &Manifest { packs: vec![id], index: Default::default(), derived: None }, &bad).unwrap();
            assert!(get_from(&serve(bad), &key, &root.join("into"), false, || {}).is_err(), "{name}");
        }
        let twice = root.join("twice");
        std::fs::create_dir_all(twice.join(pack_path("x")).parent().unwrap()).unwrap();
        for d in std::fs::read_dir(out.join(pack_path(&ids[0])).parent().unwrap()).unwrap().flatten() { std::fs::copy(d.path(), twice.join(pack_path("x")).with_file_name(d.file_name())).unwrap(); }
        write_manifest(&key, &Manifest { packs: vec![ids[0].clone(), ids[0].clone()], index: Default::default(), derived: None }, &twice).unwrap();
        let e = get_from(&serve(twice), &key, &root.join("into-twice"), false, || {}).map(|_| ()).unwrap_err();
        assert!(e.contains("in two packs"), "{e}");
        let _ = std::fs::remove_dir_all(&root);
    }

    /// What the build derived is had apart: a manifest taken without it, as a package a top package depends on, is asked
    /// for it as the top package's. A workspace of other modules than the set's takes no snapshot, and once the manifest's
    /// derived files are in the cache as far as it takes them, its next get asks the server nothing; a workspace of the
    /// set's then asks for the snapshot. A part of them the cache lets go is asked for again.
    #[test]
    fn the_derived_pack_is_had_apart() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-derived-apart-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, out) = (root.join("from"), root.join("out"));
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), b"records");
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        let set = derived_fixture(&from);
        let (id, _) = write_pack(&from, std::slice::from_ref(&artifact), &out, 2).unwrap();
        let snapshot_files = derived_files(&from, &set.key).unwrap().snapshot.unwrap();
        let (snapshot_id, _) = write_pack(&from, &snapshot_files, &out, 2).unwrap();
        let key = [7; 32];
        let index = [(crate::artifact::hex(&[1; 32]), entry(&hash))].into();
        let refs = DerivedRefs { set: crate::artifact::hex(&set.key), roots: vec!["B".into()], image: None, snapshot: Some(snapshot_id) };
        write_manifest(&key, &Manifest { packs: vec![id], index, derived: Some(refs.clone()) }, &out).unwrap();
        let server = serve(out.clone());
        let offline = "http://127.0.0.1:1";
        let cache = root.join("cache");
        let fixture = || Ok(fixture_set());
        // As a package another depends on: nothing derived.
        assert!(matches!(get_with(&server, &key, &cache, None, |_| fixture(), || {}), Ok(Got::Unpacked { .. })));
        assert!(derived_missing(&key, &cache, &other_graph()));
        // As the top package of a workspace of other modules: no snapshot, and had, offline too.
        assert!(matches!(get_with(&server, &key, &cache, Some(&other_graph()), |_| fixture(), || {}), Ok(Got::Had)));
        assert!(!derived_missing(&key, &cache, &other_graph()));
        assert!(matches!(get_with(offline, &key, &cache, Some(&other_graph()), |_| fixture(), || {}), Ok(Got::Had)));
        // A workspace of the set's asks for its snapshot.
        assert!(derived_missing(&key, &cache, &set_graph()));
        assert!(get_with(offline, &key, &cache, Some(&set_graph()), |_| fixture(), || {}).is_err());
        // The snapshot and an image in the cache, as the marker names them: had; each let go, missing.
        let refs = DerivedRefs { image: Some("i".into()), ..refs };
        std::fs::write(cache.join("downloads").join(crate::artifact::hex(&key)).with_extension("derived"), serde_json::to_string(&Some(&refs)).unwrap()).unwrap();
        let snapshots = cache.join("snapshots");
        let image_name = super::super::cache::KernelImageKeys::dependencies().key(&set.key);
        let snapshot_name = super::super::cache::dependency_set(&set.key);
        for name in [&image_name, &snapshot_name] {
            std::fs::create_dir_all(snapshots.join(name)).unwrap();
            std::fs::write(snapshots.join(name).join("data.bin"), b"x").unwrap();
            super::super::cache::seal(&snapshots.join(name), name).unwrap();
        }
        assert!(!derived_missing(&key, &cache, &set_graph()));
        std::fs::remove_dir_all(snapshots.join(&snapshot_name)).unwrap();
        assert!(derived_missing(&key, &cache, &set_graph()) && !derived_missing(&key, &cache, &other_graph()));
        std::fs::remove_dir_all(snapshots.join(&image_name)).unwrap();
        assert!(derived_missing(&key, &cache, &other_graph()));
        let _ = std::fs::remove_dir_all(&root);
    }

    /// The derived packs download while the package is admitted, into its staging, which stays until their download ends:
    /// past a refused admission, and past `admit_derived`, which waits for it on every return.
    #[test]
    fn the_derived_packs_download_within_their_staging() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-derived-staging-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, out) = (root.join("from"), root.join("out"));
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), b"records");
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        let set = derived_fixture(&from);
        let (id, _) = write_pack(&from, std::slice::from_ref(&artifact), &out, 2).unwrap();
        let snapshot_files = derived_files(&from, &set.key).unwrap().snapshot.unwrap();
        let (snapshot_id, _) = write_pack(&from, &snapshot_files, &out, 2).unwrap();
        let key = [7; 32];
        let index_key = [1; 32];
        let index = [(crate::artifact::hex(&index_key), entry(&hash))].into();
        let refs = DerivedRefs { set: crate::artifact::hex(&set.key), roots: vec!["B".into()], image: None, snapshot: Some(snapshot_id.clone()) };
        write_manifest(&key, &Manifest { packs: vec![id], index, derived: Some(refs) }, &out).unwrap();
        let gate = PathBuf::from(format!("{}.gate", out.join(pack_path(&snapshot_id)).display()));
        let server = serve(out.clone());
        let cache = root.join("cache");
        let staged = || match download_from(&server, &key, &cache, Some(&set_graph()), false, || {}).unwrap() {
            Fetched::Staged(staged) => staged,
            _ => panic!("a staged download"),
        };
        let held = |thread: &std::thread::JoinHandle<_>| {
            std::thread::sleep(std::time::Duration::from_millis(200));
            !thread.is_finished()
        };
        // Refused: the staging goes once the snapshot's download ends.
        std::fs::write(&gate, b"").unwrap();
        let mut refused = staged();
        let staging = refused.staging.clone();
        assert!(refused.admit_artifacts(&cache, |_| false).is_err());
        let dropping = std::thread::spawn(move || drop(refused));
        assert!(held(&dropping) && staging.is_dir(), "a refused download's staging waits for its derived packs");
        std::fs::remove_file(&gate).unwrap();
        dropping.join().unwrap();
        assert!(!staging.exists());
        // A set not reconstructed: `admit_derived` returns once the snapshot's download ends, and the staging goes with it.
        std::fs::write(&gate, b"").unwrap();
        let mut admitted = staged();
        let staging = admitted.staging.clone();
        let into = cache.clone();
        let admitting = std::thread::spawn(move || {
            admitted.admit_artifacts(&into, |_| true).unwrap();
            assert!(matches!(admitted.admit(&into, &[index_key].into()), Ok(Got::Unpacked { .. })));
            let derived = admitted.admit_derived(&into, |_| Err("no set".into()), || panic!("a toolchain image made"));
            assert!(matches!(derived, Some(Err(e)) if e.contains("no set")));
            assert!(admitted.staging.is_dir());
        });
        assert!(held(&admitting) && staging.is_dir(), "admit_derived waits for the derived packs");
        std::fs::remove_file(&gate).unwrap();
        admitting.join().unwrap();
        assert!(!staging.exists());
        let _ = std::fs::remove_dir_all(&root);
    }

    /// Of packers writing one manifest at once, one writes it and the others are refused.
    #[test]
    fn one_of_racing_packers_writes_a_manifest() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-race-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let written = std::thread::scope(|s| {
            let racers: Vec<_> = (0..8u8).map(|i| {
                let root = &root;
                s.spawn(move || write_manifest(&[9; 32], &Manifest { packs: vec![format!("{i}")], ..Default::default() }, root).is_ok())
            }).collect();
            racers.into_iter().map(|r| r.join().unwrap()).filter(|&ok| ok).count()
        });
        assert_eq!(written, 1);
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
                // A file with a gate beside it (`FILE.gate`) is answered once the gate is gone, and missing when the gate
                // stays for 10 s, so that a test whose download waits on its own gate fails instead of hanging.
                let gate = PathBuf::from(format!("{}.gate", file.display()));
                let opened = std::time::Instant::now();
                while gate.exists() && opened.elapsed() < std::time::Duration::from_secs(10) { std::thread::sleep(std::time::Duration::from_millis(10)); }
                let held = gate.exists();
                // A range request (`Range: bytes=A-B`) gets those bytes.
                let range = request.lines().find_map(|l| l.to_ascii_lowercase().strip_prefix("range: bytes=").map(str::to_owned))
                    .and_then(|r| r.split_once('-').map(|(a, b)| (a.trim().parse::<usize>().unwrap(), b.trim().parse::<usize>().unwrap())));
                let read = if held { Err(std::io::ErrorKind::NotFound.into()) } else { std::fs::read(&file) };
                let _ = match read {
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

    /// A served manifest's pack streams into the cache; a manifest the server lacks is missing, and a pack the server
    /// lacks, that arrives cut off, or whose bytes are not its SHA-256's leaves nothing in the cache and no staging behind,
    /// and says why. A dead process's staging goes.
    #[test]
    fn get_streams_and_fails_closed() {
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-get-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let from = root.join("from");
        // Incompressible, so that the pack is still arriving when a corrupt start fails the untar.
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let records: Vec<u8> = (0..4 << 20).map(|_| { state ^= state << 13; state ^= state >> 7; state ^= state << 17; state as u8 }).collect();
        let hash = super::super::partial::tests::artifact(&from.join("artifacts"), &records);
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        let entry_key = [1; 32];
        let key = [7; 32];
        let good = root.join("good");
        let (id, pack) = write_pack(&from, std::slice::from_ref(&artifact), &good, 2).unwrap();
        let manifest = Manifest { packs: vec![id.clone()], index: [(crate::artifact::hex(&entry_key), entry(&hash))].into(), derived: None };
        write_manifest(&key, &manifest, &good).unwrap();
        let bytes = std::fs::read(&pack).unwrap();
        // A server like the good one, with its pack as given or none.
        let server = |name: &str, pack: Option<&[u8]>| {
            let dir = root.join(name);
            write_manifest(&key, &manifest, &dir).unwrap();
            let at = dir.join(pack_path(&id));
            std::fs::create_dir_all(at.parent().unwrap()).unwrap();
            if let Some(pack) = pack { std::fs::write(&at, pack).unwrap(); }
            (dir, at)
        };
        let staged = |cache: &Path| std::fs::read_dir(cache).unwrap().flatten().any(|e| e.file_name().to_string_lossy().starts_with(".download-"));

        let cache = root.join("cache-good");
        std::fs::create_dir_all(cache.join(".download-4294967295")).unwrap();
        let good_server = serve(good.clone());
        assert!(matches!(get_from(&good_server, &key, &cache, true, || {}), Ok(Got::Unpacked { modules: 1, .. })));
        // The artifact's prefix and its record, which names the deferred pack the server has beside the pack; the
        // artifact completes from it.
        let whole = std::fs::read(from.join(&artifact)).unwrap();
        let record = super::super::partial::record(&cache, &hash).unwrap().unwrap();
        let deferred = std::fs::read_dir(good.join(pack_path(&id)).parent().unwrap()).unwrap().flatten()
            .find_map(|e| e.file_name().to_str()?.strip_suffix(".deferred").map(str::to_owned)).unwrap();
        assert_eq!(record.deferred.url, format!("{good_server}/{}", deferred_path(&deferred)));
        assert_eq!(std::fs::read(cache.join(&artifact)).unwrap(), &whole[..record.cut as usize]);
        super::super::partial::complete(&cache, &hash, &cache.join(&artifact)).unwrap();
        assert_eq!(std::fs::read(cache.join(&artifact)).unwrap(), whole);
        assert!(cache.join("downloads").join(crate::artifact::hex(&key)).is_file());
        assert!(!staged(&cache));
        // `get --full`'s completion: the deferred frames downloaded together, the artifacts completed from them.
        let full = root.join("cache-full");
        assert!(matches!(get_from(&good_server, &key, &full, true, || {}), Ok(Got::Unpacked { modules: 1, .. })));
        assert_eq!(admitted(&full, &key).unwrap(), vec![hash], "the marker names the manifest's artifacts");
        assert_eq!(super::super::partial::complete_all(&full, &[hash]).unwrap(), 1);
        assert_eq!(std::fs::read(full.join(&artifact)).unwrap(), whole);
        assert_eq!(super::super::partial::complete_all(&full, &[hash]).unwrap(), 0);
        // A server without the manifest: missing, and not asked again for a while.
        let none = root.join("cache-none");
        assert!(matches!(get_from(&serve(root.join("empty")), &key, &none, true, || {}), Ok(Got::Missing)));
        assert!(none.join("downloads").join(format!("{}.missing", crate::artifact::hex(&key))).is_file());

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
            assert!(!cache.join("index").join(crate::artifact::hex(&entry_key)).exists(), "{name}");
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
