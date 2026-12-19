//! The locations of each extension's exported arrays in the immutable dependency images.
#![forbid(unsafe_code)]
use lean_rt::images::{ImageEntries, Images};
use lean_rt::obj::Persistent;
use lean_rt::region::{Region, RegionRange};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::path::PathBuf;
use std::sync::Arc;

/// An array may belong to an earlier part of the same compaction.
#[derive(Serialize, Deserialize)]
struct Location {
    module: u32,
    private: bool,
    part: u8,
    offset: u64,
}

impl Location {
    fn from_bounds(module: usize, private: bool, parts: &[(usize, usize); 3], cold: Option<&[(usize, usize); 3]>, array: usize) -> Option<Self> {
        for (part, &(begin, size)) in parts.iter().enumerate() {
            if let Some(offset) = array.checked_sub(begin)
                && offset < size
            {
                return Some(Self { module: module.try_into().ok()?, private, part: part as u8, offset: offset as u64 });
            }
        }
        if let Some(cold) = cold {
            for (part, &(begin, size)) in cold.iter().enumerate() {
                if let Some(offset) = array.checked_sub(begin)
                    && offset < size
                {
                    return Some(Self { module: module.try_into().ok()?, private, part: (3 + part) as u8, offset: offset as u64 });
                }
            }
        }
        None
    }

    fn from_ir_bounds(module: usize, ir: (usize, usize), ir_sig: Option<(usize, usize)>, array: usize) -> Option<Self> {
        for (part, region) in [Some(ir), ir_sig].into_iter().enumerate() {
            if let Some((begin, size)) = region
                && let Some(offset) = array.checked_sub(begin)
                && offset < size
            {
                return Some(Self { module: module.try_into().ok()?, private: false, part: part as u8, offset: offset as u64 });
            }
        }
        None
    }

    #[cfg(test)]
    fn new(module: usize, private: bool, parts: &[Region; 3], cold: Option<&[Region; 3]>, array: usize) -> Option<Self> {
        let p = parts.map(|r| (r.begin, r.size));
        let c = cold.map(|c| c.map(|r| (r.begin, r.size)));
        Self::from_bounds(module, private, &p, c.as_ref(), array)
    }

    #[cfg(test)]
    fn new_ir(module: usize, ir: &Region, ir_sig: Option<&Region>, array: usize) -> Option<Self> {
        Self::from_ir_bounds(module, (ir.begin, ir.size), ir_sig.map(|r| (r.begin, r.size)), array)
    }

    fn ir_array(&self, ir: &Region, ir_sig: Option<&Region>) -> Option<Persistent> {
        let r = match self.part {
            0 => ir,
            1 => ir_sig?,
            _ => return None,
        };
        Images::entry_at(r, self.offset)
    }

    fn array(&self, parts: &[Region; 3], cold: Option<&[Region; 3]>) -> Option<Persistent> {
        let r = if self.part < 3 {
            parts.get(self.part as usize)?
        } else {
            cold?.get((self.part - 3) as usize)?
        };
        Images::entry_at(r, self.offset)
    }
}

type Directory = FxHashMap<Arc<str>, Vec<Location>>;

const LOEI_MAGIC: &[u8; 8] = b"LOEI0001";
const LOEI_LOC_LEN: usize = 4 + 1 + 1 + 8;
const LOEI_MOD_LEN: usize = 32 * 3;

#[derive(Serialize, Deserialize)]
struct CachedIndex {
    build_id: String,
    /// Per-module `(ir.fingerprint, olean[2].fingerprint, cold_olean[2].fingerprint)` in module order, enabling prefix reuse
    /// when a larger dependency set extends an earlier startup cache.
    modules: Vec<([u8; 32], [u8; 32], [u8; 32])>,
    directory: Directory,
    ir_directory: Directory,
}

fn encode_directory(out: &mut Vec<u8>, dir: &Directory) {
    out.extend_from_slice(&u32::try_from(dir.len()).expect("extension count fits u32").to_le_bytes());
    for (name, locs) in dir {
        let nb = name.as_bytes();
        out.extend_from_slice(&u32::try_from(nb.len()).expect("extension name length fits u32").to_le_bytes());
        out.extend_from_slice(nb);
        out.extend_from_slice(&u32::try_from(locs.len()).expect("location count fits u32").to_le_bytes());
        for loc in locs {
            out.extend_from_slice(&loc.module.to_le_bytes());
            out.push(u8::from(loc.private));
            out.push(loc.part);
            out.extend_from_slice(&loc.offset.to_le_bytes());
        }
    }
}

fn encode_index(cached: &CachedIndex) -> Vec<u8> {
    let dir_locs: usize = cached.directory.values().map(Vec::len).sum();
    let ir_locs: usize = cached.ir_directory.values().map(Vec::len).sum();
    let est = LOEI_MAGIC.len()
        + 4
        + cached.build_id.len()
        + 8
        + 8
        + (cached.directory.len() + cached.ir_directory.len()) * 40
        + (dir_locs + ir_locs) * LOEI_LOC_LEN
        + 4
        + cached.modules.len() * LOEI_MOD_LEN;
    let mut out = Vec::with_capacity(est);
    out.extend_from_slice(LOEI_MAGIC);
    let bid = cached.build_id.as_bytes();
    out.extend_from_slice(&u32::try_from(bid.len()).expect("build_id fits u32").to_le_bytes());
    out.extend_from_slice(bid);
    let mod_off_pos = out.len();
    out.extend_from_slice(&0u64.to_le_bytes());
    encode_directory(&mut out, &cached.directory);
    encode_directory(&mut out, &cached.ir_directory);
    let mod_off = out.len() as u64;
    out[mod_off_pos..mod_off_pos + 8].copy_from_slice(&mod_off.to_le_bytes());
    out.extend_from_slice(&u32::try_from(cached.modules.len()).expect("module count fits u32").to_le_bytes());
    for (a, b, c) in &cached.modules {
        out.extend_from_slice(a);
        out.extend_from_slice(b);
        out.extend_from_slice(c);
    }
    out
}

#[inline]
fn take_u32<'a>(cur: &mut &'a [u8]) -> Option<u32> {
    let (head, rest) = cur.split_at_checked(4)?;
    *cur = rest;
    Some(u32::from_le_bytes(head.try_into().ok()?))
}

#[inline]
fn take_u64<'a>(cur: &mut &'a [u8]) -> Option<u64> {
    let (head, rest) = cur.split_at_checked(8)?;
    *cur = rest;
    Some(u64::from_le_bytes(head.try_into().ok()?))
}

#[inline]
fn take_bytes<'a>(cur: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (head, rest) = cur.split_at_checked(n)?;
    *cur = rest;
    Some(head)
}

#[inline]
fn decode_loc(rec: &[u8]) -> Option<Location> {
    let module = u32::from_le_bytes(rec[0..4].try_into().ok()?);
    let private = match rec[4] {
        0 => false,
        1 => true,
        _ => return None,
    };
    let part = rec[5];
    let offset = u64::from_le_bytes(rec[6..14].try_into().ok()?);
    Some(Location { module, private, part, offset })
}

fn decode_directory_flat(cur: &mut &[u8]) -> Option<Directory> {
    let ext_count = take_u32(cur)? as usize;
    let mut dir = Directory::with_capacity_and_hasher(ext_count.min(cur.len() / 8), Default::default());
    for _ in 0..ext_count {
        let name_len = take_u32(cur)? as usize;
        let name = std::str::from_utf8(take_bytes(cur, name_len)?).ok()?;
        let loc_count = take_u32(cur)? as usize;
        let raw_locs = take_bytes(cur, loc_count.checked_mul(LOEI_LOC_LEN)?)?;
        let mut locs = Vec::with_capacity(loc_count);
        for rec in raw_locs.chunks_exact(LOEI_LOC_LEN) {
            locs.push(decode_loc(rec)?);
        }
        if dir.insert(Arc::from(name), locs).is_some() {
            return None;
        }
    }
    Some(dir)
}

fn decode_and_resolve_directory_flat(
    cur: &mut &[u8],
    regions: &[([Region; 3], Option<[Region; 3]>)],
) -> Option<ImageEntries> {
    let ext_count = take_u32(cur)? as usize;
    let mut indices = ImageEntries::with_capacity_and_hasher(ext_count.min(cur.len() / 8), Default::default());
    for _ in 0..ext_count {
        let name_len = take_u32(cur)? as usize;
        let name = std::str::from_utf8(take_bytes(cur, name_len)?).ok()?;
        let loc_count = take_u32(cur)? as usize;
        let raw_locs = take_bytes(cur, loc_count.checked_mul(LOEI_LOC_LEN)?)?;
        let std::collections::hash_map::Entry::Vacant(slot_entry) = indices.entry(Arc::from(name)) else {
            return None;
        };
        let mut rows: Vec<(usize, [Option<Persistent>; 2])> = Vec::with_capacity(loc_count);
        for rec in raw_locs.chunks_exact(LOEI_LOC_LEN) {
            let loc = decode_loc(rec)?;
            let i = loc.module as usize;
            let (parts, cold) = regions.get(i)?;
            let array = loc.array(parts, cold.as_ref())?;
            if rows.last().is_some_and(|r| r.0 > i) { return None; }
            if rows.last().is_none_or(|r| r.0 != i) { rows.push((i, [None; 2])); }
            let slot = &mut rows.last_mut()?.1[usize::from(loc.private)];
            if slot.is_some() { return None; }
            *slot = Some(array);
        }
        slot_entry.insert(rows);
    }
    Some(indices)
}

fn decode_and_resolve_ir_directory_flat(
    cur: &mut &[u8],
    ir_regions: &[(Region, Option<Region>)],
) -> Option<ImageEntries> {
    let ext_count = take_u32(cur)? as usize;
    let mut indices = ImageEntries::with_capacity_and_hasher(ext_count.min(cur.len() / 8), Default::default());
    for _ in 0..ext_count {
        let name_len = take_u32(cur)? as usize;
        let name = std::str::from_utf8(take_bytes(cur, name_len)?).ok()?;
        let loc_count = take_u32(cur)? as usize;
        let raw_locs = take_bytes(cur, loc_count.checked_mul(LOEI_LOC_LEN)?)?;
        let std::collections::hash_map::Entry::Vacant(slot_entry) = indices.entry(Arc::from(name)) else {
            return None;
        };
        let mut rows: Vec<(usize, [Option<Persistent>; 2])> = Vec::with_capacity(loc_count);
        for rec in raw_locs.chunks_exact(LOEI_LOC_LEN) {
            let loc = decode_loc(rec)?;
            let i = loc.module as usize;
            let (ir, ir_sig) = ir_regions.get(i)?;
            let array = loc.ir_array(ir, ir_sig.as_ref())?;
            if rows.last().is_some_and(|r| r.0 >= i) { return None; }
            rows.push((i, [Some(array), None]));
        }
        slot_entry.insert(rows);
    }
    Some(indices)
}

fn parse_flat_header<'a>(payload: &'a [u8]) -> Option<(&'a [u8], usize, &'a [u8])> {
    let mut cur = payload;
    if take_bytes(&mut cur, LOEI_MAGIC.len())? != LOEI_MAGIC {
        return None;
    }
    let bid_len = take_u32(&mut cur)? as usize;
    let bid = std::str::from_utf8(take_bytes(&mut cur, bid_len)?).ok()?;
    if bid != env!("LEAP_IMAGE_CACHE_ID") {
        return None;
    }
    let mod_off = usize::try_from(take_u64(&mut cur)?).ok()?;
    let dir_end = mod_off.checked_sub(payload.len() - cur.len())?;
    let (dirs_slice, mods_slice) = cur.split_at_checked(dir_end)?;
    Some((dirs_slice, mod_off, mods_slice))
}

fn module_fingerprints(images: &Images, regions: &[([Region; 3], Option<[Region; 3]>)]) -> Vec<([u8; 32], [u8; 32], [u8; 32])> {
    images.modules().iter().zip(regions).map(|(m, (parts, _))| {
        (m.ir.fingerprint, parts[2].fingerprint, m.cold_fingerprint().unwrap_or([0; 32]))
    }).collect()
}

#[inline]
fn update_module_key(h: &mut blake3::Hasher, images: &Images, i: usize, ir_fp: &[u8; 32], olean2_fp: &[u8; 32], cold_fp: &[u8; 32]) {
    let name = lean_rt::name::to_string(images.module_name(i));
    h.update(&(name.len() as u64).to_le_bytes());
    h.update(name.as_bytes());
    h.update(ir_fp);
    h.update(olean2_fp);
    h.update(cold_fp);
}

fn full_key(images: &Images, regions: &[([Region; 3], Option<[Region; 3]>)]) -> blake3::Hash {
    let mut h = blake3::Hasher::new();
    h.update(env!("LEAP_IMAGE_CACHE_ID").as_bytes());
    for (i, (m, (parts, _))) in images.modules().iter().zip(regions).enumerate() {
        let cold = m.cold_fingerprint().unwrap_or([0; 32]);
        update_module_key(&mut h, images, i, &m.ir.fingerprint, &parts[2].fingerprint, &cold);
    }
    h.finalize()
}

fn prefix_keys(images: &Images, regions: &[([Region; 3], Option<[Region; 3]>)]) -> (blake3::Hash, Vec<blake3::Hash>) {
    let mut h = blake3::Hasher::new();
    h.update(env!("LEAP_IMAGE_CACHE_ID").as_bytes());
    let mut pkeys = Vec::with_capacity(images.modules().len());
    for (i, (m, (parts, _))) in images.modules().iter().zip(regions).enumerate() {
        let cold = m.cold_fingerprint().unwrap_or([0; 32]);
        update_module_key(&mut h, images, i, &m.ir.fingerprint, &parts[2].fingerprint, &cold);
        pkeys.push(h.finalize());
    }
    let full = pkeys.last().copied().unwrap_or_else(|| h.finalize());
    (full, pkeys)
}

fn resolve_directory(directory: &Directory, regions: &[([Region; 3], Option<[Region; 3]>)]) -> Option<ImageEntries> {
    let mut indices = ImageEntries::default();
    for (name, entries) in directory {
        let rows = indices.entry(Arc::clone(name)).or_default();
        for loc in entries {
            let i = loc.module as usize;
            let (parts, cold) = regions.get(i)?;
            let array = loc.array(parts, cold.as_ref())?;
            if rows.last().is_some_and(|r| r.0 > i) { return None; }
            if rows.last().is_none_or(|r| r.0 != i) { rows.push((i, [None; 2])); }
            let slot = &mut rows.last_mut()?.1[usize::from(loc.private)];
            if slot.is_some() { return None; }
            *slot = Some(array);
        }
    }
    Some(indices)
}

fn resolve_ir_directory(directory: &Directory, ir_regions: &[(Region, Option<Region>)]) -> Option<ImageEntries> {
    let mut indices = ImageEntries::default();
    for (name, entries) in directory {
        let rows = indices.entry(Arc::clone(name)).or_default();
        for loc in entries {
            let i = loc.module as usize;
            let (ir, ir_sig) = ir_regions.get(i)?;
            let array = loc.ir_array(ir, ir_sig.as_ref())?;
            if rows.last().is_some_and(|r| r.0 >= i) { return None; }
            rows.push((i, [Some(array), None]));
        }
    }
    Some(indices)
}

fn verify_framing<'a>(raw: &'a [u8], expected_key: Option<blake3::Hash>) -> Option<&'a [u8]> {
    let (header, payload) = raw.split_at_checked(64)?;
    if let Some(k) = expected_key
        && &header[..32] != k.as_bytes()
    {
        return None;
    }
    if &header[32..] != blake3::hash(payload).as_bytes() {
        return None;
    }
    Some(payload)
}

fn decode_cached_legacy(payload: &[u8]) -> Option<CachedIndex> {
    let cached: CachedIndex = bincode::deserialize(payload).ok()?;
    if cached.build_id != env!("LEAP_IMAGE_CACHE_ID") {
        return None;
    }
    Some(cached)
}

fn decode_matching_prefix(
    raw: &[u8],
    expected_key: Option<blake3::Hash>,
    fps: &[([u8; 32], [u8; 32], [u8; 32])],
    min_p: usize,
) -> Option<(usize, Directory, Directory)> {
    let payload = verify_framing(raw, expected_key)?;
    if payload.starts_with(LOEI_MAGIC) {
        let (mut dirs_slice, _mod_off, mut mods_slice) = parse_flat_header(payload)?;
        let p = take_u32(&mut mods_slice)? as usize;
        if p == 0 || p <= min_p || p > fps.len() {
            return None;
        }
        if mods_slice.len() != p.checked_mul(LOEI_MOD_LEN)? {
            return None;
        }
        for (rec, (a, b, c)) in mods_slice.chunks_exact(LOEI_MOD_LEN).zip(&fps[..p]) {
            if &rec[0..32] != a || &rec[32..64] != b || &rec[64..96] != c {
                return None;
            }
        }
        let directory = decode_directory_flat(&mut dirs_slice)?;
        let ir_directory = decode_directory_flat(&mut dirs_slice)?;
        if !dirs_slice.is_empty() {
            return None;
        }
        return Some((p, directory, ir_directory));
    }
    let cached = decode_cached_legacy(payload)?;
    let p = cached.modules.len();
    if p == 0 || p <= min_p || p > fps.len() || cached.modules.as_slice() != &fps[..p] {
        return None;
    }
    Some((p, cached.directory, cached.ir_directory))
}

fn decode(
    raw: &[u8],
    key: blake3::Hash,
    regions: &[([Region; 3], Option<[Region; 3]>)],
    ir_regions: &[(Region, Option<Region>)],
) -> Option<(ImageEntries, ImageEntries)> {
    let payload = verify_framing(raw, Some(key))?;
    if payload.starts_with(LOEI_MAGIC) {
        let (mut dirs_slice, _mod_off, mut mods_slice) = parse_flat_header(payload)?;
        let mod_count = take_u32(&mut mods_slice)? as usize;
        if mods_slice.len() != mod_count.checked_mul(LOEI_MOD_LEN)? {
            return None;
        }
        let indices = decode_and_resolve_directory_flat(&mut dirs_slice, regions)?;
        let ir_indices = decode_and_resolve_ir_directory_flat(&mut dirs_slice, ir_regions)?;
        if !dirs_slice.is_empty() {
            return None;
        }
        return Some((indices, ir_indices));
    }
    let cached = decode_cached_legacy(payload)?;
    Some((resolve_directory(&cached.directory, regions)?, resolve_ir_directory(&cached.ir_directory, ir_regions)?))
}

/// Find the longest cached prefix of `fps` across `search_dirs` by checking only direct
/// `<root>/olean-entries.bin` files and exact `startup_cache` hex directory names for `pkeys` (longest first),
/// without reading unrelated cache directories or touching any mapped module pages.
fn find_best_prefix(
    search_dirs: &[PathBuf],
    fps: &[([u8; 32], [u8; 32], [u8; 32])],
    pkeys: &[blake3::Hash],
) -> Option<(usize, Directory, Directory)> {
    let mut best: Option<(usize, Directory, Directory)> = None;
    let try_file = |path: &std::path::Path, expected_key: Option<blake3::Hash>, best: &mut Option<(usize, Directory, Directory)>| {
        let Ok(raw) = std::fs::read(path) else { return false };
        let min_p = best.as_ref().map_or(0, |(bp, _, _)| *bp);
        let Some((p, directory, ir_directory)) = decode_matching_prefix(&raw, expected_key, fps, min_p) else {
            return false;
        };
        *best = Some((p, directory, ir_directory));
        true
    };
    let mut root_dirs: Vec<(&PathBuf, FxHashSet<String>)> = Vec::with_capacity(search_dirs.len());
    for root in search_dirs {
        let direct = root.join("olean-entries.bin");
        if direct.is_file() {
            try_file(&direct, None, &mut best);
        }
        let mut names = FxHashSet::default();
        if let Ok(entries) = std::fs::read_dir(root) {
            for entry in entries.flatten() {
                if let Ok(name) = entry.file_name().into_string() {
                    names.insert(name);
                }
            }
        }
        root_dirs.push((root, names));
    }
    for p in (1..=pkeys.len().min(fps.len())).rev() {
        if best.as_ref().is_some_and(|(bp, _, _)| *bp >= p) {
            break;
        }
        let pkey = pkeys[p - 1];
        let dir_name = lean_rt::native::hex(&pkey.as_bytes()[..16]);
        for (root, names) in &root_dirs {
            if !names.contains(&dir_name) { continue; }
            let cand = root.join(&dir_name).join("olean-entries.bin");
            if cand.is_file() && try_file(&cand, Some(pkey), &mut best) {
                break;
            }
        }
    }
    best
}

/// Release clean file-backed pages of an un-displaced region back to the OS (`MADV_DONTNEED`).
/// A displaced region (`begin != base`) holds relocated pointers in private anon pages and must not be dropped.
fn release_region(r: &Region) {
    r.release_pages();
}

/// Issue parallel `MADV_WILLNEED` across un-displaced mapped regions so cold disk scans run with I/O concurrency.
fn prefetch_regions(ranges: &[RegionRange]) {
    if ranges.len() >= 16 {
        crate::build::par::map(ranges, |&r| r.prefetch());
    }
}

/// The three module-system parts must be fresh mappings seen only by the read-only index scan.
/// A displaced part can force pointer fixups even in later parts at their preferred addresses.
fn release_scan_pages(parts: &[Region; 3]) {
    if parts.iter().all(|r| r.begin == r.base) {
        let mut seen = [0usize; 3];
        let mut n = 0;
        for r in parts {
            if seen[..n].contains(&r.begin) { continue; }
            seen[n] = r.begin;
            n += 1;
            release_region(r);
        }
    }
}

/// Release clean scanned `Section::Ir` / `.ir` pages after `lean_rt::load` builds or restores its function directory.
pub(super) fn release_ir_pages(images: &Images) {
    for module in images.modules() {
        if module.ir_sig.is_none_or(|s| s.begin == s.base) {
            release_region(&module.ir);
            if let Some(sig) = module.ir_sig {
                release_region(&sig);
            }
        }
    }
}

/// Release clean un-displaced immutable mapped regions back to the OS (`MADV_DONTNEED`).
pub(super) fn release_regions(regions: &[Region]) {
    for r in regions {
        r.release_pages();
    }
}

/// Release clean mapped dependency `.olean` / `Section::Entries` pages from the zygote's page tables so
/// pages faulted during startup or `build_image_caches` are not retained or inherited by forked lanes.
pub(super) fn release_entries_pages(images: &Images) {
    for module in images.modules() {
        if let Some(parts) = module.mapped_olean() {
            release_scan_pages(&parts);
        }
        if let Some(cold) = module.mapped_cold_olean() {
            release_scan_pages(&cold);
        }
    }
}

/// Index the images' extension arrays from their startup cache (`super::startup_cache`, by the images and the code
/// that reads them) or extend the longest matching prefix cache, and name the runtime's function directory cache next to it.
fn populate(images: &mut Images) -> Result<(), lean_rt::region::Error> {
    let regions: Vec<_> = (0..images.modules().len())
        .map(|i| Ok::<_, lean_rt::region::Error>((images.olean(i)?, images.modules()[i].mapped_cold_olean())))
        .collect::<Result<_, _>>()?;
    let ir_regions: Vec<_> = images.modules().iter().map(|m| (m.ir, m.ir_sig)).collect();
    let key = full_key(images, &regions);
    let dir_name = lean_rt::native::hex(&key.as_bytes()[..16]);
    let mut search_dirs = vec![super::cache_dir().join("startup")];
    for bundled in crate::build::cache::bundled_startup_roots() {
        if !search_dirs.contains(&bundled) {
            search_dirs.push(bundled);
        }
    }
    let dir = super::startup_cache(&key);
    let path = dir.join("olean-entries.bin");
    let path = path.as_path();
    images.registration_cache = Some((dir.join("ir-functions.bin"), key));
    images.startup_search_dirs = search_dirs.clone();
    for root in &search_dirs {
        let cand = root.join(&dir_name).join("olean-entries.bin");
        if let Ok(raw) = std::fs::read(&cand)
            && let Some((indices, ir_indices)) = decode(&raw, key, &regions, &ir_regions)
        {
            images.set_entry_directory(indices, ir_indices);
            if !search_dirs.iter().any(|r| r.join(&dir_name).join("ir-functions.bin").is_file()) {
                images.startup_prefix_keys = prefix_keys(images, &regions).1;
            }
            return Ok(());
        }
    }
    let (_, pkeys) = prefix_keys(images, &regions);
    images.startup_prefix_keys = pkeys.clone();
    let fps = module_fingerprints(images, &regions);
    let (prefix_len, mut directory, mut ir_directory) = find_best_prefix(&search_dirs, &fps, &pkeys)
        .unwrap_or_else(|| (0, Directory::default(), Directory::default()));
    if prefix_len < images.modules().len() {
        let entry_bounds: Vec<([(usize, usize); 3], Option<[(usize, usize); 3]>)> = regions
            .iter()
            .map(|(parts, cold)| {
                let b = |ps: &[Region; 3]| ps.map(|r| (r.begin, r.size));
                (b(parts), cold.as_ref().map(b))
            })
            .collect();
        let ir_bounds: Vec<((usize, usize), Option<(usize, usize)>)> = ir_regions
            .iter()
            .map(|(ir, sig)| ((ir.begin, ir.size), sig.map(|s| (s.begin, s.size))))
            .collect();
        // Scan `ModuleData.entries` in parallel without `MADV_WILLNEED` over full `Section::Entries` payloads:
        // scanning only reads top-level extension names and array pointers, so parallel random-advised faults avoid
        // pulling >1 GB of untouched extension payloads off disk while higher I/O queue depth keeps cold scans fast.
        const CHUNK: usize = 512;
        const SLICE: usize = 8;
        const IO_WORKERS: usize = 32;
        let mut chunk_start = prefix_len;
        while chunk_start < images.modules().len() {
            let chunk_end = (chunk_start + CHUNK).min(images.modules().len());
            let slices: Vec<std::ops::Range<usize>> = (chunk_start..chunk_end)
                .step_by(SLICE)
                .map(|s| s..(s + SLICE).min(chunk_end))
                .collect();
            let im: &Images = &*images;
            let eb = &entry_bounds;
            let ib = &ir_bounds;
            let next_slice = std::sync::atomic::AtomicUsize::new(0);
            let workers = IO_WORKERS.min(slices.len()).max(1);
            let mut ordered: Vec<Option<Result<(Directory, Directory), lean_rt::region::Error>>> =
                (0..slices.len()).map(|_| None).collect();
            let per_worker: Vec<Vec<(usize, Result<(Directory, Directory), lean_rt::region::Error>)>> =
                std::thread::scope(|scope| {
                    let handles: Vec<_> = (0..workers)
                        .map(|_| {
                            scope.spawn(|| {
                                let mut out = Vec::new();
                                loop {
                                    let idx = next_slice.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                    let Some(range) = slices.get(idx) else { break };
                                    let item = (|| -> Result<(Directory, Directory), lean_rt::region::Error> {
                                        let mut sub_dir = Directory::default();
                                        let scanned = im.scan_entries_range(range.clone())?;
                                        for (name, rows) in &scanned {
                                            let locations = sub_dir.entry(name.clone()).or_default();
                                            for &(i, arrays) in rows {
                                                for (side, array) in arrays.into_iter().enumerate() {
                                                    let Some(array) = array else { continue };
                                                    locations.push(
                                                        Location::from_bounds(i, side == 1, &eb[i].0, eb[i].1.as_ref(), array.get().addr())
                                                            .ok_or_else(|| lean_rt::region::Error::Format(format!("extension {name} outside its compacted image")))?,
                                                    );
                                                }
                                            }
                                        }
                                        let mut sub_ir_dir = Directory::default();
                                        let ir_scanned = im.scan_ir_entries_range(range.clone())?;
                                        for (name, rows) in &ir_scanned {
                                            let locations = sub_ir_dir.entry(name.clone()).or_default();
                                            for &(i, arrays) in rows {
                                                let Some(array) = arrays[0] else { continue };
                                                locations.push(
                                                    Location::from_ir_bounds(i, ib[i].0, ib[i].1, array.get().addr())
                                                        .ok_or_else(|| lean_rt::region::Error::Format(format!("IR extension {name} outside its compacted image")))?,
                                                );
                                            }
                                        }
                                        Ok((sub_dir, sub_ir_dir))
                                    })();
                                    out.push((idx, item));
                                }
                                out
                            })
                        })
                        .collect();
                    handles.into_iter().map(|h| h.join().expect("image index scan worker")).collect()
                });
            for batch in per_worker {
                for (idx, item) in batch {
                    ordered[idx] = Some(item);
                }
            }
            for res in ordered.into_iter().flatten() {
                let (sub_dir, sub_ir_dir) = res?;
                for (name, locs) in sub_dir {
                    directory.entry(name).or_default().extend(locs);
                }
                for (name, locs) in sub_ir_dir {
                    ir_directory.entry(name).or_default().extend(locs);
                }
            }
            // Release scanned read-only pages of both module-system `.olean` parts and artifact `Section::Entries`/`ColdEntries`.
            for (parts, cold) in &regions[chunk_start..chunk_end] {
                release_scan_pages(parts);
                if let Some(cold) = cold {
                    release_scan_pages(cold);
                }
            }
            for (ir, ir_sig) in &ir_regions[chunk_start..chunk_end] {
                if ir_sig.is_none_or(|s| s.begin == s.base) {
                    release_region(ir);
                }
            }
            chunk_start = chunk_end;
        }
    }
    // If `ir-functions.bin` is not yet cached in any startup root, prefetch un-displaced `Section::Ir` mappings in parallel before `load_rt`.
    if !search_dirs.iter().any(|r| r.join(&dir_name).join("ir-functions.bin").is_file()) {
        let ir_ranges: Vec<RegionRange> = images
            .modules()
            .iter()
            .skip(prefix_len)
            .filter_map(|m| m.ir.undisplaced_range())
            .collect();
        let total_ir: usize = ir_ranges.iter().map(|r| r.size()).sum();
        if total_ir <= 512 << 20 {
            prefetch_regions(&ir_ranges);
        }
    }
    if let (Some(indices), Some(ir_indices)) = (resolve_directory(&directory, &regions), resolve_ir_directory(&ir_directory, &ir_regions)) {
        images.set_entry_directory(indices, ir_indices);
    }
    let cached = CachedIndex {
        build_id: env!("LEAP_IMAGE_CACHE_ID").to_string(),
        modules: fps,
        directory,
        ir_directory,
    };
    let payload = encode_index(&cached);
    // A pruning process may have removed the directory meanwhile: the next process then builds the index again.
    match crate::env::replace_parts(path, &[key.as_bytes(), blake3::hash(&payload).as_bytes(), &payload]) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        r => r?,
    }
    Ok(())
}

/// Index the images' extension arrays and set up the runtime's function directory cache, both kept by the images'
/// content in this machine's cache (`startup/`), so that every process loading the same images reads them.
pub(super) fn imported(search: Vec<PathBuf>, roots: &[lean_rt::obj::Ref<'static, lean_rt::views::Name>], provided: &mut dyn FnMut(&str) -> Option<lean_rt::images::Provided>) -> Images {
    let mut images = Images::imported(search, roots, provided).unwrap_or_else(|e| panic!("loading imported Lean images: {e}"));
    populate(&mut images).expect("index imported Lean extension entries");
    images
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scan_preserves_pointer_fixups_in_parts_at_their_preferred_address() {
        // Model three separate parts. The second and third contain relocated pointers
        // into the first, which could not be mapped at its preferred address.
        const PART_SIZE: usize = 64 * 1024;
        let mut map = memmap2::MmapMut::map_anon(3 * PART_SIZE).unwrap();
        let base_addr = map.as_ptr() as usize;
        let mut parts = std::array::from_fn(|i| {
            let begin = base_addr + i * PART_SIZE;
            Region { base: begin, begin, root: std::ptr::null_mut(), size: PART_SIZE, fingerprint: [0; 32] }
        });
        parts[0].base = 0;
        let target = parts[0].begin.to_ne_bytes();
        for i in 1..3 {
            map[i * PART_SIZE..i * PART_SIZE + size_of::<usize>()].copy_from_slice(&target);
        }
        release_scan_pages(&parts);
        for i in 1..3 {
            let got = usize::from_ne_bytes(map[i * PART_SIZE..i * PART_SIZE + size_of::<usize>()].try_into().unwrap());
            assert_eq!(got, parts[0].begin);
        }
    }

    #[test]
    fn index_relocates_arrays_from_earlier_parts_and_rejects_changed_inputs() {
        let region = |begin| Region { base: 0, begin, size: 256, root: std::ptr::null_mut(), fingerprint: [0; 32] };
        let old = [region(4096), region(8192), region(12288)];
        let new = [region(16384), region(20480), region(24576)];
        let cold_old = [region(32768), region(36864), region(40960)];
        let cold_new = [region(49152), region(53248), region(57344)];
        let loc = Location::new(0, true, &old, Some(&cold_old), old[0].begin + 128).unwrap();
        assert_eq!(loc.part, 0);
        assert_eq!(loc.array(&new, Some(&cold_new)).map(|p| p.get().addr()), Some(new[0].begin + 128));
        let cold_loc = Location::new(0, true, &old, Some(&cold_old), cold_old[2].begin + 128).unwrap();
        assert_eq!(cold_loc.part, 5);
        assert_eq!(cold_loc.array(&new, Some(&cold_new)).map(|p| p.get().addr()), Some(cold_new[2].begin + 128));
        assert!(cold_loc.array(&new, None).is_none());
        let ir_old = region(65536);
        let ir_new = region(81920);
        let ir_loc = Location::new_ir(0, &ir_old, None, ir_old.begin + 128).unwrap();
        assert_eq!(ir_loc.part, 0);
        assert_eq!(ir_loc.ir_array(&ir_new, None).map(|p| p.get().addr()), Some(ir_new.begin + 128));
        let key = blake3::hash(b"images");
        let serialize = |offset| {
            let loc = Location { offset, ..loc };
            let entries = Directory::from_iter([("ext".into(), vec![loc])]);
            let ir_entries = Directory::from_iter([("Lean.IR.declMapExt".into(), vec![Location { offset, ..ir_loc }])]);
            let cached = CachedIndex {
                build_id: env!("LEAP_IMAGE_CACHE_ID").to_string(),
                modules: vec![([0; 32], [0; 32], [0; 32])],
                directory: entries,
                ir_directory: ir_entries,
            };
            let data = bincode::serialize(&cached).unwrap();
            [key.as_bytes().as_slice(), blake3::hash(&data).as_bytes(), &data].concat()
        };
        let mut raw = serialize(128);
        let (indices, ir_indices) = decode(&raw, key, &[(new, None)], &[(ir_new, None)]).unwrap();
        assert_eq!(indices["ext"][0].0, 0);
        assert!(indices["ext"][0].1[0].is_none());
        assert_eq!(indices["ext"][0].1[1].unwrap().get().addr(), new[0].begin + 128);
        assert_eq!(ir_indices["Lean.IR.declMapExt"][0].0, 0);
        assert_eq!(ir_indices["Lean.IR.declMapExt"][0].1[0].unwrap().get().addr(), ir_new.begin + 128);
        assert!(decode(&raw, blake3::hash(b"replacement"), &[(new, None)], &[(ir_new, None)]).is_none());
        *raw.last_mut().unwrap() ^= 1;
        assert!(decode(&raw, key, &[(new, None)], &[(ir_new, None)]).is_none());
        assert!(decode(&serialize(248), key, &[(new, None)], &[(ir_new, None)]).is_none());

        // Flat LOEI0001 format: direct streaming decode, prefix matching, and corruption rejection.
        let fp0 = (*blake3::hash(b"ir0").as_bytes(), *blake3::hash(b"ol0").as_bytes(), [0u8; 32]);
        let fp1 = (*blake3::hash(b"ir1").as_bytes(), *blake3::hash(b"ol1").as_bytes(), [0u8; 32]);
        let flat_cached = CachedIndex {
            build_id: env!("LEAP_IMAGE_CACHE_ID").to_string(),
            modules: vec![fp0],
            directory: Directory::from_iter([("ext".into(), vec![Location { offset: 128, ..loc }])]),
            ir_directory: Directory::from_iter([("Lean.IR.declMapExt".into(), vec![Location { offset: 128, ..ir_loc }])]),
        };
        let flat_payload = encode_index(&flat_cached);
        let flat_raw = [key.as_bytes().as_slice(), blake3::hash(&flat_payload).as_bytes(), &flat_payload].concat();
        let (f_idx, f_ir) = decode(&flat_raw, key, &[(new, None)], &[(ir_new, None)]).expect("flat LOEI0001 decode");
        assert_eq!(f_idx["ext"][0].0, 0);
        assert!(f_idx["ext"][0].1[0].is_none());
        assert_eq!(f_idx["ext"][0].1[1].unwrap().get().addr(), new[0].begin + 128);
        assert_eq!(f_ir["Lean.IR.declMapExt"][0].0, 0);
        assert_eq!(f_ir["Lean.IR.declMapExt"][0].1[0].unwrap().get().addr(), ir_new.begin + 128);

        let (p, p_dir, p_ir) = decode_matching_prefix(&flat_raw, Some(key), &[fp0, fp1], 0).expect("prefix match");
        assert_eq!(p, 1);
        assert_eq!(p_dir["ext"].len(), 1);
        assert_eq!(p_ir["Lean.IR.declMapExt"].len(), 1);
        assert!(decode_matching_prefix(&flat_raw, Some(key), &[fp1], 0).is_none(), "mismatched fp must not match");
        assert!(decode_matching_prefix(&flat_raw, Some(key), &[fp0, fp1], 1).is_none(), "shorter/equal min_p must skip");

        // Corrupt trailing byte inside modules section (with re-hashed outer frame) must be rejected.
        let mut bad_payload = flat_payload.clone();
        bad_payload.push(0);
        let bad_raw = [key.as_bytes().as_slice(), blake3::hash(&bad_payload).as_bytes(), &bad_payload].concat();
        assert!(decode(&bad_raw, key, &[(new, None)], &[(ir_new, None)]).is_none());
        assert!(decode_matching_prefix(&bad_raw, Some(key), &[fp0, fp1], 0).is_none());

        // Corrupt `private` flag byte (> 1) must be rejected.
        let mut bad_priv_payload = flat_payload;
        // Locate `private` byte for the single location in `directory` (right before `part = 0`, `offset = 128`).
        let needle = [0u8, 0, 0, 0, 1, 0, 128, 0, 0, 0, 0, 0, 0, 0];
        let pos = bad_priv_payload.windows(needle.len()).position(|w| w == needle).expect("loc bytes");
        bad_priv_payload[pos + 4] = 2;
        let bad_priv_raw = [key.as_bytes().as_slice(), blake3::hash(&bad_priv_payload).as_bytes(), &bad_priv_payload].concat();
        assert!(decode(&bad_priv_raw, key, &[(new, None)], &[(ir_new, None)]).is_none());
    }
}
