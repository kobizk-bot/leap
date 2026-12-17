//! A mapped dependency index with hash fingerprints in the unused bits of each term ID.
#![forbid(unsafe_code)]
use super::{Info, replace_with};
use crate::expr;
use memmap2::Mmap;
use std::fs::File;
use std::io::{ErrorKind, Read, Write};
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

/// An index file's header, which is its cache key: the format, the prefix length, the identities of the snapshot's
/// `info.bin` and `table.bin`, the binary's build identity, and at `SOURCE` the snapshot directory's canonical path
/// (its length, then its bytes). A page, so that the payload stays page-aligned.
const HEADER: usize = 4096;
const MAGIC: &[u8; 8] = b"LEXIDX03";
const SOURCE: usize = 192;

fn mapped(file: &File) -> std::io::Result<Mmap> {
    let map = crate::artifact::map_immutable(file)?;
    // Lookups probe the table and read nodes' properties scattered over the file: readahead around each fault would
    // read all of it.
    map.advise(memmap2::Advice::Random)?;
    Ok(map)
}

/// Read the exact index of this snapshot prefix. Its source-file identities and binary build identity
/// invalidate the disk cache without reading the source tables on a warm load.
pub(super) fn load(dir: &Path, nodes: usize) -> (&'static [Info], &'static [u32], &'static [u16]) {
    let cache = crate::elab::lean_meta::cache_dir().join("term-index");
    load_cached(dir, nodes, &cache)
}

fn load_cached(dir: &Path, nodes: usize, cache: &Path) -> (&'static [Info], &'static [u32], &'static [u16]) {
    if nodes == 0 {
        return (&[], &[], &[]);
    }
    let info_file = File::open(dir.join("info.bin")).expect("info.bin");
    let table_file = File::open(dir.join("table.bin")).expect("table.bin");
    let info_id = lean_rt::region::file_identity(&info_file.metadata().expect("info.bin identity"));
    let table_meta = table_file.metadata().expect("table.bin identity");
    let table_id = lean_rt::region::file_identity(&table_meta);
    let source = std::fs::canonicalize(dir).expect("dependency snapshot path");
    let source = source.as_os_str().as_bytes();
    assert!(SOURCE + 2 + source.len() <= HEADER, "dependency snapshot path longer than an index header holds: {}", dir.display());
    let mut header = [0; HEADER];
    header[..8].copy_from_slice(MAGIC);
    header[8..16].copy_from_slice(&(nodes as u64).to_le_bytes());
    header[16..72].copy_from_slice(&info_id);
    header[72..128].copy_from_slice(&table_id);
    header[128..SOURCE].copy_from_slice(env!("LEAP_BUILD_ID").as_bytes());
    header[SOURCE..SOURCE + 2].copy_from_slice(&(source.len() as u16).to_le_bytes());
    header[SOURCE + 2..][..source.len()].copy_from_slice(source);
    let path = cache.join(format!("{}.bin", blake3::hash(&header)));
    let index = cached(&path, &header, table_meta.len() + nodes as u64 * 2).expect("read dependency term index").unwrap_or_else(|| {
        std::fs::create_dir_all(cache).expect("create dependency term index cache");
        // Each snapshot a build or test run makes and removes would otherwise leave its index (hundreds of MB) behind.
        sweep(cache).expect("remove dependency term indexes of removed snapshots");
        let raw = mapped(&table_file).expect("map dependency term table");
        let raw: &[u32] = bytemuck::cast_slice(&raw);
        let infos = mapped(&info_file).expect("map dependency term info");
        let full_info: &[Info] = bytemuck::cast_slice(&infos);
        let info = &full_info[..nodes];
        let mut prefix;
        let raw = if nodes == full_info.len() { raw } else {
            prefix = raw.to_vec();
            for id in (nodes..full_info.len()).rev() {
                expr::table_remove_last(&mut prefix, id as u32, full_info[id].hash);
            }
            &prefix
        };
        let encoded = expr::encode_index(raw, info);
        assert_eq!(info_id, lean_rt::region::file_identity(&info_file.metadata().expect("info.bin identity")), "dependency term info changed while indexing");
        assert_eq!(table_id, lean_rt::region::file_identity(&table_file.metadata().expect("table.bin identity")), "dependency term table changed while indexing");
        replace_with(&path, |out| {
            out.write_all(&header)?;
            out.write_all(bytemuck::cast_slice(&encoded))?;
            // Ordinary traversals need only the flags and binder range, not the hash. A sentinel
            // refers to the full word in info.bin for expressions with a large binder range.
            let mut properties = Vec::with_capacity(8192);
            for chunk in info.chunks(8192) {
                properties.clear();
                properties.extend(chunk.iter().map(|i| u16::try_from(i.data).unwrap_or(u16::MAX)));
                out.write_all(bytemuck::cast_slice(&properties))?;
            }
            // Map the file we wrote before publication. Concurrent builders can publish this key independently.
            mapped(out)
        }).expect("publish dependency term index")
    });
    let infos = Box::leak(Box::new(mapped(&info_file).expect("map full term info")));
    let index = Box::leak(Box::new(index));
    let (table, properties) = index[HEADER..].split_at(table_meta.len() as usize);
    (&bytemuck::cast_slice(infos)[..nodes], bytemuck::cast_slice(table), bytemuck::cast_slice(properties))
}

fn cached(path: &Path, expected: &[u8; HEADER], payload_bytes: u64) -> std::io::Result<Option<Mmap>> {
    let mut file = match File::open(path) {
        Ok(file) => file,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
    };
    if file.metadata()?.len() != HEADER as u64 + payload_bytes { return Ok(None); }
    let mut header = [0; HEADER];
    file.read_exact(&mut header)?;
    if &header != expected { return Ok(None); }
    let index = mapped(&file)?;
    // The machine's disk guard prunes cached files by last use.
    let _ = file.set_modified(std::time::SystemTime::now());
    Ok(Some(index))
}

/// Remove the indexes in `cache` whose snapshot files are gone or replaced, which no reader can hit again since their
/// identities are part of the key, and the temporaries of writers that exited. Processes that mapped a removed index
/// keep reading it. Files of other formats are left to the machine's disk trims, as an older binary may still read
/// them.
fn sweep(cache: &Path) -> std::io::Result<()> {
    for entry in std::fs::read_dir(cache)? {
        let path = entry?.path();
        let dead = if path.extension().is_some_and(|e| e == "new") { super::abandoned(&path) } else { orphaned(&path)? };
        if dead {
            match std::fs::remove_file(&path) {
                Err(e) if e.kind() != ErrorKind::NotFound => return Err(e),
                _ => {}
            }
        }
    }
    Ok(())
}

/// Whether the index at `path` belongs to a snapshot that no longer has the files it was made from.
fn orphaned(path: &Path) -> std::io::Result<bool> {
    let mut header = [0; HEADER];
    match File::open(path).and_then(|mut file| file.read_exact(&mut header)) {
        Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::UnexpectedEof) => return Ok(false),
        result => result?,
    }
    if &header[..8] != MAGIC { return Ok(false); }
    let len = u16::from_le_bytes([header[SOURCE], header[SOURCE + 1]]) as usize;
    let dir = Path::new(std::ffi::OsStr::from_bytes(&header[SOURCE + 2..][..len]));
    let unchanged = |name: &str, identity: &[u8]| match std::fs::metadata(dir.join(name)) {
        Ok(metadata) => Ok(lean_rt::region::file_identity(&metadata) == identity),
        Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => Ok(false),
        Err(e) => Err(e),
    };
    Ok(!(unchanged("info.bin", &header[16..72])? && unchanged("table.bin", &header[72..128])?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::expr::{Node, E};
    use std::os::unix::fs::MetadataExt;

    fn infos() -> Vec<Info> {
        (0..1000).map(|n| Info { hash: expr::hash_node(&Node::of(E::Nat(n))), data: n as u32 * 257 }).collect()
    }

    /// A snapshot directory `dir` with the term info and table of `infos`.
    fn snapshot(dir: &Path, infos: &[Info]) -> Vec<u32> {
        std::fs::create_dir_all(dir).unwrap();
        let table = expr::build_table(infos.len(), infos.iter().map(|inf| inf.hash));
        super::super::replace(&dir.join("info.bin"), bytemuck::cast_slice(infos)).unwrap();
        super::super::replace(&dir.join("table.bin"), bytemuck::cast_slice(&table)).unwrap();
        table
    }

    fn entries(cache: &Path) -> Vec<std::path::PathBuf> {
        let mut entries: Vec<_> = std::fs::read_dir(cache).unwrap().map(|entry| entry.unwrap().path()).collect();
        entries.sort();
        entries
    }

    #[test]
    fn cached_index_tracks_the_open_inputs_and_prefix() {
        let dir = std::env::temp_dir().join(format!("leap-term-index-{}", std::process::id()));
        let infos = infos();
        let table = snapshot(&dir, &infos);
        let cache = dir.join("cache");
        let (info, full, properties) = load_cached(&dir, infos.len(), &cache);
        assert_eq!(properties[1], 257);
        assert_eq!(properties[300], u16::MAX);
        let nodes = Vec::leak((0..infos.len()).map(|n| Node::of(E::Nat(n as u64))).collect());
        let exprs = expr::Exprs::new(expr::Base { nodes: expr::BaseNodes::from_static(nodes), info, table: full, properties }, vec![], vec![], vec![]);
        for (id, entry) in infos.iter().enumerate() {
            let e = expr::Expr(id as u32);
            assert_eq!((exprs.lbr(e), exprs.flags(e)), (entry.data >> 8, entry.data & 0xff));
        }
        assert_eq!(full, expr::encode_index(&table, &infos));
        let files = entries(&cache);
        assert_eq!(files.len(), 1);
        let index = &files[0];
        let inode = std::fs::metadata(index).unwrap().ino();
        assert_eq!(load_cached(&dir, infos.len(), &cache).1, full);
        assert_eq!(std::fs::metadata(index).unwrap().ino(), inode);
        let (_, prefix, short_prefix) = load_cached(&dir, 123, &cache);
        assert_eq!(short_prefix, &properties[..123]);
        let mut raw = table.clone();
        for id in (123..infos.len()).rev() { expr::table_remove_last(&mut raw, id as u32, infos[id].hash); }
        assert_eq!(prefix, expr::encode_index(&raw, &infos[..123]));
        assert_eq!(entries(&cache).len(), 2);
        assert_eq!(load_cached(&dir, infos.len(), &cache).1, full);
        assert_eq!(std::fs::metadata(index).unwrap().ino(), inode);
        // A replaced info.bin makes a new index, and the indexes of the replaced file go.
        super::super::replace(&dir.join("info.bin"), bytemuck::cast_slice(&infos)).unwrap();
        assert_eq!(load_cached(&dir, infos.len(), &cache).1, full);
        let files = entries(&cache);
        assert_eq!(files.len(), 1);
        assert_ne!(&files[0], index);
        std::fs::remove_dir_all(dir).unwrap();
    }

    /// Publishing an index removes those of snapshots that were removed and the temporaries of exited writers, and
    /// keeps those of live snapshots, of other formats and of running writers.
    #[test]
    fn publishing_removes_indexes_of_removed_snapshots() {
        let root = std::env::temp_dir().join(format!("leap-term-index-sweep-{}", std::process::id()));
        let cache = root.join("cache");
        let infos = infos();
        let (run, kept, next) = (root.join("run"), root.join("kept"), root.join("next"));
        snapshot(&run, &infos);
        snapshot(&kept, &infos[..500]);
        load_cached(&run, infos.len(), &cache);
        load_cached(&kept, 500, &cache);
        let before = entries(&cache);
        assert_eq!(before.len(), 2);
        let mut exited = std::process::Command::new("true").spawn().unwrap();
        exited.wait().unwrap();
        let abandoned = cache.join(format!("x.bin.{}.0.new", exited.id()));
        let writing = cache.join(format!("y.bin.{}.0.new", std::process::id()));
        let foreign = cache.join("z.bin");
        for f in [&abandoned, &writing] { std::fs::write(f, b"partial").unwrap(); }
        std::fs::write(&foreign, b"LEXIDX02").unwrap();
        std::fs::remove_dir_all(&run).unwrap();
        snapshot(&next, &infos);
        load_cached(&next, infos.len(), &cache);
        let after = entries(&cache);
        assert!(!after.contains(&abandoned));
        assert!(after.contains(&writing) && after.contains(&foreign));
        let indexes: Vec<_> = after.iter().filter(|p| p.extension().is_some_and(|e| e == "bin") && **p != foreign).collect();
        assert_eq!(indexes.len(), 2);
        let survivors: Vec<_> = before.iter().filter(|p| after.contains(p)).collect();
        assert_eq!(survivors.len(), 1, "the removed snapshot's index went, the live one's stayed");
        assert_eq!(load_cached(&kept, 500, &cache).2.len(), 500);
        assert!(entries(&cache).contains(survivors[0]));
        std::fs::remove_dir_all(root).unwrap();
    }

    /// Builders loading one snapshot at once into an empty cache all read the same index, published once.
    #[test]
    fn concurrent_builders_publish_one_index() {
        let root = std::env::temp_dir().join(format!("leap-term-index-concurrent-{}", std::process::id()));
        let cache = root.join("cache");
        let infos = infos();
        let table = snapshot(&root, &infos);
        let barrier = std::sync::Barrier::new(8);
        let loads: Vec<_> = std::thread::scope(|s| {
            let threads: Vec<_> = (0..8).map(|_| s.spawn(|| { barrier.wait(); load_cached(&root, infos.len(), &cache).1 })).collect();
            threads.into_iter().map(|t| t.join().unwrap()).collect()
        });
        let expected = expr::encode_index(&table, &infos);
        assert!(loads.iter().all(|l| *l == expected));
        assert_eq!(entries(&cache).len(), 1);
        std::fs::remove_dir_all(root).unwrap();
    }
}
