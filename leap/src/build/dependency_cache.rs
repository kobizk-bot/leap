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
//! [`DEFAULT_URL`]'s.
use crate::artifact::Hash;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

/// The release server's cache of the binary's Lean version: `https://leap.mitscha-baude.at/cache/LEAN`.
pub(crate) const DEFAULT_URL: &str = concat!("https://leap.mitscha-baude.at/cache/", env!("LEAN_VERSION"));

/// The zstd window of an archive (`--long=27`): a decoder takes up to 128 MiB for it.
const WINDOW_LOG: u32 = 27;

/// The server's directory of the binary's Lean version: `LEAP_CACHE_URL`, else [`DEFAULT_URL`].
pub(crate) fn url() -> String {
    std::env::var("LEAP_CACHE_URL").unwrap_or_else(|_| DEFAULT_URL.to_string()).trim_end_matches('/').to_string()
}

/// How long a server's answer that it has no archive of a key stands.
const MISSING_FOR: std::time::Duration = std::time::Duration::from_secs(3600);

/// The key of package `package` at revision `rev`, whose own manifest pins the packages `pinned` (name and revision),
/// built over the base set `base` (its key) by this binary.
pub(crate) fn key(base: &Hash, package: &str, rev: &str, pinned: &[(String, String)]) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("leap dependency cache v1");
    h.update(env!("LEAP_BUILD_ID").as_bytes());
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
pub(crate) fn archive_path(key: &Hash) -> String {
    format!("{}/{}.tar.zst", crate::artifact::hex(&crate::artifact::toolchain()), crate::artifact::hex(key))
}

/// What a download did.
pub(crate) enum Got {
    /// The server's archive, unpacked into the user's cache: its compressed size and the files it held.
    Unpacked { bytes: u64, files: usize },
    /// The user's cache holds the archive already: an earlier `get` unpacked it (`downloads/KEY` in the cache).
    Had,
    /// The server has no archive of the key.
    Missing,
}

/// The server's archive of `key`, verified against its SHA-256 and unpacked into the user's cache `cache`
/// (`~/.cache/leap`): each file written beside its place and renamed into it, a file the cache already has kept. Once
/// unpacked, `downloads/KEY` in the cache records it, and a later `get` of the key downloads nothing. A server without
/// the archive is asked again only after [`MISSING_FOR`] (`downloads/KEY.missing`).
pub(crate) fn get(key: &Hash, cache: &Path, downloading: impl FnOnce()) -> Result<Got, String> {
    let url = format!("{}/{}", url(), archive_path(key));
    let marker = cache.join("downloads").join(crate::artifact::hex(key));
    if marker.exists() { return Ok(Got::Had); }
    let missing = marker.with_extension("missing");
    let recent = |m: std::fs::Metadata| m.modified().ok().and_then(|t| t.elapsed().ok()).is_some_and(|age| age < MISSING_FOR);
    if std::fs::metadata(&missing).is_ok_and(recent) { return Ok(Got::Missing); }
    std::fs::create_dir_all(marker.parent().expect("the downloads' directory")).map_err(|e| format!("{}: {e}", cache.display()))?;
    let staging = tempdir(cache, "download")?;
    let result = (|| {
        // The SHA-256 first, small: an archive the server lacks is known before anything large downloads.
        let sum = staging.join("archive.sha256");
        if !fetch(&format!("{url}.sha256"), &sum, false)? {
            std::fs::write(&missing, format!("{url}\n")).map_err(|e| format!("{}: {e}", missing.display()))?;
            return Ok(Got::Missing);
        }
        downloading();
        let archive = staging.join("archive.tar.zst");
        if !fetch(&url, &archive, std::io::IsTerminal::is_terminal(&std::io::stderr()))? { return Err(format!("{url}: not on the server")); }
        let expected = std::fs::read_to_string(&sum).map_err(|e| format!("{}: {e}", sum.display()))?;
        let expected = expected.split_whitespace().next().unwrap_or_default().to_ascii_lowercase();
        let actual = sha256(&archive)?;
        if actual != expected { return Err(format!("{url}: SHA-256 {actual}, the server's {expected}")); }
        let bytes = std::fs::metadata(&archive).map_err(|e| format!("{}: {e}", archive.display()))?.len();
        let files = unpack(&archive, &staging.join("files"), cache)?;
        std::fs::write(&marker, format!("{url}\n")).map_err(|e| format!("{}: {e}", marker.display()))?;
        Ok(Got::Unpacked { bytes, files })
    })();
    let _ = std::fs::remove_dir_all(&staging);
    result
}

/// `url` into `to` with curl: false when the server has none (404). With `progress`, curl's progress bar on standard
/// error.
fn fetch(url: &str, to: &Path, progress: bool) -> Result<bool, String> {
    let mut curl = std::process::Command::new("curl");
    curl.args([if progress { "--progress-bar" } else { "--silent" }, "--show-error", "--location", "--retry", "2", "--write-out", "%{http_code}", "--output"]);
    if progress { curl.stderr(std::process::Stdio::inherit()); }
    let out = curl.arg(to).arg(url).output().map_err(|e| format!("curl: {e}"))?;
    let code = String::from_utf8_lossy(&out.stdout).trim().to_string();
    match code.as_str() {
        "200" if out.status.success() => Ok(true),
        "404" => Ok(false),
        _ => Err(format!("{url}: {} (HTTP {code})", String::from_utf8_lossy(&out.stderr).trim())),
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

/// The archive `archive` unpacked into `staging`, then each of its files renamed into the cache `cache` unless the
/// cache has it: the number of files. An archive holds regular files under `artifacts/` and `index/` only.
fn unpack(archive: &Path, staging: &Path, cache: &Path) -> Result<usize, String> {
    let file = std::fs::File::open(archive).map_err(|e| format!("{}: {e}", archive.display()))?;
    let mut decoder = zstd::stream::read::Decoder::new(file).map_err(|e| format!("{}: {e}", archive.display()))?;
    decoder.window_log_max(WINDOW_LOG).map_err(|e| format!("{}: {e}", archive.display()))?;
    let mut tar = tar::Archive::new(decoder);
    let mut files = Vec::new();
    for entry in tar.entries().map_err(|e| format!("{}: {e}", archive.display()))? {
        let mut entry = entry.map_err(|e| format!("{}: {e}", archive.display()))?;
        let rel = entry.path().map_err(|e| format!("{}: {e}", archive.display()))?.into_owned();
        let safe = rel.components().all(|c| matches!(c, std::path::Component::Normal(_)))
            && matches!(rel.components().next(), Some(std::path::Component::Normal(d)) if d == "artifacts" || d == "index");
        if !safe || !entry.header().entry_type().is_file() {
            return Err(format!("{}: unexpected entry {}", archive.display(), rel.display()));
        }
        let to = staging.join(&rel);
        std::fs::create_dir_all(to.parent().expect("an entry's directory")).map_err(|e| format!("{}: {e}", to.display()))?;
        entry.unpack(&to).map_err(|e| format!("{}: {e}", to.display()))?;
        files.push(rel);
    }
    // Each artifact is checked against its hash as it enters the user's store, while its bytes are fresh: the sets made
    // from the store take its artifacts as they are ([`super::deps::DependencySet::write`]).
    let artifacts = staging.join("artifacts");
    let checked = super::par::map(&files, |rel| {
        let Ok(name) = rel.strip_prefix("artifacts") else { return Ok(()) };
        let hash = name.to_str().and_then(|n| n.strip_suffix(".oleap")).and_then(|h| crate::artifact::of_hex(h).ok())
            .ok_or_else(|| format!("{}: an artifact not named by its hash: {}", archive.display(), rel.display()))?;
        crate::artifact::Artifact::open(&artifacts, &hash).and_then(|a| a.verify()).map_err(|e| format!("{}: {e}", archive.display()))
    });
    checked.into_iter().collect::<Result<Vec<()>, String>>()?;
    for rel in &files {
        let to = cache.join(rel);
        if to.exists() { continue; }
        std::fs::create_dir_all(to.parent().expect("a cache directory")).map_err(|e| format!("{}: {e}", to.display()))?;
        std::fs::rename(staging.join(rel), &to).map_err(|e| format!("{}: {e}", to.display()))?;
    }
    Ok(files.len())
}

/// The archive of the cache files `files` (paths relative to the user's cache `cache`), as `OUT/FORMAT/KEY.tar.zst`
/// with its SHA-256 beside it: zstd at level 19 with a window of 2^27, compressed on `threads` threads. Its path.
pub(crate) fn pack(key: &Hash, cache: &Path, files: &[PathBuf], out: &Path, threads: u32) -> Result<PathBuf, String> {
    let archive = out.join(archive_path(key));
    let dir = archive.parent().expect("the format's directory");
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let staging = archive.with_extension(format!("zst.{}.tmp", std::process::id()));
    let file = std::fs::File::create(&staging).map_err(|e| format!("{}: {e}", staging.display()))?;
    let mut encoder = zstd::stream::write::Encoder::new(file, 19).map_err(|e| format!("{}: {e}", staging.display()))?;
    encoder.long_distance_matching(true).and_then(|_| encoder.window_log(WINDOW_LOG)).and_then(|_| encoder.multithread(threads))
        .map_err(|e| format!("{}: {e}", staging.display()))?;
    let mut tar = tar::Builder::new(encoder);
    tar.mode(tar::HeaderMode::Deterministic);
    for rel in files {
        tar.append_path_with_name(cache.join(rel), rel).map_err(|e| format!("{}: {e}", rel.display()))?;
    }
    let encoder = tar.into_inner().map_err(|e| format!("{}: {e}", staging.display()))?;
    let mut file = encoder.finish().map_err(|e| format!("{}: {e}", staging.display()))?;
    file.flush().map_err(|e| format!("{}: {e}", staging.display()))?;
    drop(file);
    let sum = sha256(&staging)?;
    let name = archive.file_name().expect("the archive's name").to_string_lossy().into_owned();
    std::fs::write(archive.with_extension("zst.sha256"), format!("{sum}  {name}\n")).map_err(|e| format!("{}: {e}", archive.display()))?;
    std::fs::rename(&staging, &archive).map_err(|e| format!("{}: {e}", archive.display()))?;
    Ok(archive)
}

/// A new directory in `dir` of this process.
fn tempdir(dir: &Path, what: &str) -> Result<PathBuf, String> {
    let t = dir.join(format!(".{what}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&t);
    std::fs::create_dir_all(&t).map_err(|e| format!("{}: {e}", t.display()))?;
    Ok(t)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A packed archive unpacks into another cache as the files it was packed from; a cache's own copy stays.
    #[test]
    fn pack_then_unpack() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-dependency-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (from, to, out) = (root.join("from"), root.join("to"), root.join("out"));
        // A store artifact, named by its hash, and an index entry.
        let header = Header { module: "A".into(), origin: Origin::Built, base: [1; 32], direct: Vec::new() };
        let hash = crate::artifact::store(&from.join("artifacts"), &header, &[], &[(Section::Constants, b"constants")]).unwrap();
        let artifact = crate::artifact::path(Path::new("artifacts"), &hash);
        std::fs::create_dir_all(from.join("index")).unwrap();
        std::fs::write(from.join("index/k"), "{\"artifact\":\"a\"}").unwrap();
        let files = [artifact.clone(), PathBuf::from("index/k")];
        let key = [7; 32];
        let archive = pack(&key, &from, &files, &out, 2).unwrap();
        assert!(archive.with_extension("zst.sha256").is_file());
        std::fs::create_dir_all(to.join("index")).unwrap();
        std::fs::write(to.join("index/k"), "kept").unwrap();
        let staging = tempdir(&to, "test").unwrap();
        assert_eq!(unpack(&archive, &staging, &to).unwrap(), 2);
        assert_eq!(std::fs::read(to.join(&artifact)).unwrap(), std::fs::read(from.join(&artifact)).unwrap());
        assert_eq!(std::fs::read_to_string(to.join("index/k")).unwrap(), "kept");
        // An artifact not named by its hash, or whose bytes are not its hash's, enters no store.
        for (name, bytes) in [("a.oleap", std::fs::read(from.join(&artifact)).unwrap()), (artifact.file_name().unwrap().to_str().unwrap(), b"other".to_vec())] {
            let bad = root.join("bad");
            let _ = std::fs::remove_dir_all(&bad);
            std::fs::create_dir_all(bad.join("artifacts")).unwrap();
            std::fs::write(bad.join("artifacts").join(name), bytes).unwrap();
            let archive = pack(&[8; 32], &bad, &[PathBuf::from("artifacts").join(name)], &out, 2).unwrap();
            let into = root.join("into");
            let staging = tempdir(&into, "test").unwrap();
            assert!(unpack(&archive, &staging, &into).is_err(), "{name}");
            assert!(!into.join("artifacts").join(name).exists(), "{name}");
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
}
