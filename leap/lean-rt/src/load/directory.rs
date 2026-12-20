//! The linked function directory of an immutable import closure. Names and declarations are
//! image-relative addresses. Only a name collision, a function call or a registered override
//! needs the underlying Lean objects on a warm load.
#![allow(unsafe_code)]
use crate::images::Images;
use crate::interp::{Fun, Functions, Host, Kind, Rt};
use crate::ir::Head;
use crate::obj::*;
use crate::region::{Error, Region};
use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::hash::BuildHasher;
use std::io::{self, Write};
use std::path::PathBuf;

#[derive(Clone, Default)]
enum FunctionSlots {
    #[default]
    Empty,
    Owned(Vec<u32>),
    Mapped(&'static [u8]),
}

impl FunctionSlots {
    #[inline]
    fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::Owned(v) => v.len(),
            Self::Mapped(b) => b.len() / 4,
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    fn get(&self, i: usize) -> u32 {
        match self {
            Self::Empty => 0,
            Self::Owned(v) => v[i],
            Self::Mapped(b) => {
                let off = i * 4;
                u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
            }
        }
    }
}

#[derive(Clone, Default)]
pub(crate) struct FunctionIndex {
    slots: FunctionSlots,
    id_mask: u32,
}

impl FunctionIndex {
    pub(crate) fn release_pages(&self) {
        if let FunctionSlots::Mapped(bytes) = &self.slots {
            crate::region::release_arena_slice(bytes);
        }
    }

    pub(crate) fn new_prefix<H: Host>(fns: &Functions<H>, count: usize) -> Self {
        let hashes: Vec<u64> = fns.iter().take(count).map(|fun| FxBuildHasher.hash_one(crate::name::hash(fun.name()))).collect();
        Self::from_hashes(&hashes)
    }

    pub(crate) fn from_hashes(hashes: &[u64]) -> Self {
        let count = hashes.len();
        let len = u32::try_from(count).expect("IR function count");
        let id_mask = u32::MAX >> len.leading_zeros().min(31);
        let capacity = (count + count / 2 + 1).next_power_of_two();
        let mut slots = vec![0; capacity];
        for (id, &hash) in hashes.iter().enumerate() {
            let mut i = hash as usize & (capacity - 1);
            while slots[i] != 0 { i = (i + 1) & (capacity - 1); }
            slots[i] = (id as u32 + 1) | ((hash >> 32) as u32 & !id_mask);
        }
        Self { slots: FunctionSlots::Owned(slots), id_mask }
    }

    fn from_mapped(bytes: &'static [u8], id_mask: u32) -> Self {
        Self { slots: FunctionSlots::Mapped(bytes), id_mask }
    }

    fn as_le_bytes(&self) -> Vec<u8> {
        match &self.slots {
            FunctionSlots::Empty => Vec::new(),
            FunctionSlots::Mapped(b) => b.to_vec(),
            FunctionSlots::Owned(v) => {
                let mut out = Vec::with_capacity(v.len() * 4);
                for &w in v {
                    out.extend_from_slice(&w.to_le_bytes());
                }
                out
            }
        }
    }

    pub(crate) fn is_empty(&self) -> bool { self.slots.is_empty() }

    #[inline]
    pub(crate) fn find<H: Host>(&self, name: Ref<'_, crate::views::Name>, fns: &Functions<H>) -> Option<u32> {
        let hash = FxBuildHasher.hash_one(crate::name::hash(name));
        self.find_hashed(hash, fns, |candidate| crate::name::eq(name, candidate))
    }

    #[inline]
    pub(crate) fn find_hashed<H: Host>(&self, hash: u64, fns: &Functions<H>, mut matches: impl FnMut(Ref<'_, crate::views::Name>) -> bool) -> Option<u32> {
        let len = self.slots.len();
        if len == 0 { return None; }
        let mask = len - 1;
        let mut i = hash as usize & mask;
        let fingerprint = (hash >> 32) as u32 & !self.id_mask;
        loop {
            let word = self.slots.get(i);
            if word == 0 { return None; }
            if word & !self.id_mask == fingerprint {
                let id = (word & self.id_mask) - 1;
                if matches(fns.imported_name(id as usize)) { return Some(id); }
            }
            i = (i + 1) & mask;
        }
    }
}

#[derive(Serialize, Deserialize)]
pub(crate) struct Location {
    pub(crate) region: u32,
    offset: u64,
}

pub(crate) struct Regions {
    ordered: Vec<Region>,
    by_address: Vec<usize>,
}

impl Regions {
    pub(crate) fn new(images: &Images) -> Self {
        let ordered: Vec<_> = images.modules().iter().flat_map(|m| [m.ir_sig.unwrap_or(m.ir), m.ir]).collect();
        let mut by_address: Vec<_> = (0..ordered.len()).collect();
        by_address.sort_unstable_by_key(|&i| ordered[i].begin);
        Self { ordered, by_address }
    }

    /// The location of the object at `address`, or of the scalar it is.
    pub(crate) fn locate(&self, address: usize) -> Option<Location> {
        if address & 1 == 1 { return Some(Location { region: u32::MAX, offset: address as u64 }); }
        let end = self.by_address.partition_point(|&i| self.ordered[i].begin <= address);
        let region = *self.by_address.get(end.checked_sub(1)?)?;
        let r = self.ordered[region];
        let offset = address - r.begin;
        (offset < r.size).then_some(Location { region: region.try_into().ok()?, offset: offset as u64 })
    }

    fn resolve(&self, loc: &Location) -> Option<Ref<'static>> {
        if loc.region == u32::MAX { return (loc.offset == 1).then_some(Ref::scalar(0)); }
        let r = self.ordered.get(loc.region as usize)?;
        let offset = usize::try_from(loc.offset).ok()?;
        // A declaration or a name follows the image header and has at least one object field.
        r.object_at(offset, 16)
    }
}

const FLAT_ROW_BYTES: usize = 32;
const DIRECTORY_FORMAT_VERSION: u32 = 5;

const BINDING_SHIFT: u32 = 29;
const BINDING_PAYLOAD_MASK: u32 = (1u32 << BINDING_SHIFT) - 1;
const BINDING_IR: u32 = 0 << BINDING_SHIFT;
const BINDING_MISSING: u32 = 1 << BINDING_SHIFT;
const BINDING_REGISTERED: u32 = 2 << BINDING_SHIFT;
const BINDING_ALIAS: u32 = 3 << BINDING_SHIFT;
const BINDING_EXPAND: u32 = 4 << BINDING_SHIFT;

/// Read-only `mmap`ped view of `ir-rows-*.bin` backing lazy chunked [`Functions`] decoding.
pub(crate) struct MappedRows {
    rows: &'static [u8],
    regions: Box<[Region]>,
    sig_table: u16,
    signatures: &'static [u8],
    len: usize,
    /// Optional per-image mask restricting resolved IR declarations to the target's actual import closure.
    allowed_modules: Option<Box<[bool]>>,
}

impl MappedRows {
    /// Restrict decoded IR declarations to images marked `true` in `mask`.
    pub(crate) fn set_allowed_modules(&mut self, mask: Box<[bool]>) {
        self.allowed_modules = Some(mask);
    }

    #[inline(always)]
    fn is_allowed_region(&self, decl_region: u32) -> bool {
        match &self.allowed_modules {
            None => true,
            Some(mask) => {
                decl_region == u32::MAX
                    || mask.get((decl_region / 2) as usize).copied().unwrap_or(false)
            }
        }
    }

    /// Both sidecars are whole, permanent, read-only file mappings.
    pub(crate) fn release_pages(&self) {
        crate::region::release_arena_slice(self.rows);
        crate::region::release_arena_slice(self.signatures);
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    fn resolve_raw(&self, region: u32, offset: u64) -> Option<Ref<'static>> {
        if region == u32::MAX {
            return (offset == 1).then_some(Ref::scalar(0));
        }
        let r = self.regions.get(region as usize)?;
        let off = usize::try_from(offset).ok()?;
        r.object_at(off, 16)
    }

    #[inline]
    pub(crate) fn name_at(&self, id: usize) -> Ref<'static, crate::views::Name> {
        let base = id * FLAT_ROW_BYTES;
        let chunk = &self.rows[base..base + FLAT_ROW_BYTES];
        let region = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        let offset = u64::from_le_bytes([chunk[8], chunk[9], chunk[10], chunk[11], chunk[12], chunk[13], chunk[14], chunk[15]]);
        self.resolve_raw(region, offset)
            .expect("validated mapped IR name location")
            .downcast()
            .expect("IR decl name")
    }

    #[inline]
    pub(crate) fn decl_addr_at(&self, id: usize) -> Option<usize> {
        let base = id * FLAT_ROW_BYTES;
        let chunk = &self.rows[base..base + FLAT_ROW_BYTES];
        let region = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        if !self.is_allowed_region(region) {
            return None;
        }
        let offset = u64::from_le_bytes([chunk[16], chunk[17], chunk[18], chunk[19], chunk[20], chunk[21], chunk[22], chunk[23]]);
        Some(if region == u32::MAX {
            offset as usize
        } else {
            self.regions[region as usize].begin + offset as usize
        })
    }

    #[inline(always)]
    pub(crate) fn is_pure_ir_at(&self, id: usize) -> bool {
        let base = id * FLAT_ROW_BYTES;
        let chunk = &self.rows[base..base + FLAT_ROW_BYTES];
        let decl_region = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        if !self.is_allowed_region(decl_region) {
            return false;
        }
        let binding_word = u32::from_le_bytes([chunk[28], chunk[29], chunk[30], chunk[31]]);
        (binding_word & !BINDING_PAYLOAD_MASK) == BINDING_IR
    }

    /// `(arity, is_extern, is_registered_binding, is_missing)` for row `id` without decoding `Fun<H>`
    /// or touching IR image pages.
    #[inline(always)]
    pub(crate) fn quick_slot_info(&self, id: usize) -> (u16, bool, bool, bool) {
        let base = id * FLAT_ROW_BYTES;
        let chunk = &self.rows[base..base + FLAT_ROW_BYTES];
        let decl_region = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        let binding_word = u32::from_le_bytes([chunk[28], chunk[29], chunk[30], chunk[31]]);
        let tag = binding_word & !BINDING_PAYLOAD_MASK;
        if !self.is_allowed_region(decl_region) {
            return (0, true, tag == BINDING_REGISTERED, true);
        }
        let signature = u32::from_le_bytes([chunk[24], chunk[25], chunk[26], chunk[27]]) as usize;
        let sig = &self.signatures[signature..];
        let is_extern = sig[0] != 0;
        let arity = u16::from_le_bytes([sig[2], sig[3]]);
        (arity, is_extern, tag == BINDING_REGISTERED, tag == BINDING_MISSING)
    }

    #[inline]
    pub(crate) fn decode_fun<H: Host>(&self, id: usize, registered: &FxHashMap<u32, (Kind<H>, bool)>) -> Fun<H> {
        let base = id * FLAT_ROW_BYTES;
        let chunk = &self.rows[base..base + FLAT_ROW_BYTES];
        let name_region = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        let decl_region = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        let name_offset = u64::from_le_bytes([chunk[8], chunk[9], chunk[10], chunk[11], chunk[12], chunk[13], chunk[14], chunk[15]]);
        let name = self.resolve_raw(name_region, name_offset).expect("ir-rows name location");
        if !self.is_allowed_region(decl_region) {
            let (kind, host) = registered
                .get(&(id as u32))
                .cloned()
                .unwrap_or((Kind::Missing, false));
            return Fun::new_deferred(name, None, kind, host);
        }
        let decl_offset = u64::from_le_bytes([chunk[16], chunk[17], chunk[18], chunk[19], chunk[20], chunk[21], chunk[22], chunk[23]]);
        let signature = u32::from_le_bytes([chunk[24], chunk[25], chunk[26], chunk[27]]);
        let binding_word = u32::from_le_bytes([chunk[28], chunk[29], chunk[30], chunk[31]]);
        assert!((signature as usize) < self.signatures.len(), "ir-rows signature offset out of bounds");
        let source = self.resolve_raw(decl_region, decl_offset).expect("ir-rows decl location");
        assert!(!source.is_scalar(), "ir-rows decl is scalar");
        let payload = binding_word & BINDING_PAYLOAD_MASK;
        let (kind, host) = match binding_word & !BINDING_PAYLOAD_MASK {
            BINDING_IR => (Kind::Ir, false),
            BINDING_MISSING => (Kind::Missing, false),
            BINDING_REGISTERED => registered
                .get(&(id as u32))
                .cloned()
                .expect("registered IR function id in directory"),
            BINDING_ALIAS => {
                assert!((payload as usize) < self.len, "ir-rows alias target out of bounds");
                (Kind::Alias(payload), false)
            }
            BINDING_EXPAND => {
                assert!((payload as usize) < self.len, "ir-rows expand target out of bounds");
                (Kind::Expand(payload), false)
            }
            other => panic!("ir-rows unknown binding tag {other:#x}"),
        };
        Fun::new_deferred(name, Some(Head::from_image_packed(source, self.sig_table, signature)), kind, host)
    }
}

fn encode_flat_row(out: &mut Vec<u8>, name: Location, decl: Location, binding: u32, signature: u32) {
    out.extend_from_slice(&name.region.to_le_bytes());
    out.extend_from_slice(&decl.region.to_le_bytes());
    out.extend_from_slice(&name.offset.to_le_bytes());
    out.extend_from_slice(&decl.offset.to_le_bytes());
    out.extend_from_slice(&signature.to_le_bytes());
    out.extend_from_slice(&binding.to_le_bytes());
}

#[derive(Serialize, Deserialize)]
struct Directory {
    version: u32,
    /// Per-module `m.ir.fingerprint` in module order, for prefix reuse when a superset dependency set extends
    /// an earlier startup cache.
    modules: Vec<[u8; 32]>,
    /// Hash of the runtime's host/primitive registrations and `first` flags.
    registrations_hash: [u8; 32],
    /// Number of imported functions (`ir-rows-<hash>.bin` has `row_count * FLAT_ROW_BYTES` bytes).
    row_count: u32,
    /// The flat rows file beside the directory, named by its content hash, and its length.
    rows_file: ([u8; 32], u64),
    /// The flat name-hashes file (`row_count * 8` bytes, opened only on prefix extension).
    hashes_file: ([u8; 32], u64),
    /// The flat `FunctionIndex` slots file beside the directory (`slots_len * 4` bytes) and `id_mask`.
    slots_file: ([u8; 32], u64, u32),
    /// The signatures file beside the directory, named by its content hash, and its length.
    signatures: ([u8; 32], u64),
    inits: FxHashMap<u32, u32>,
    init_order: Vec<u32>,
    init_origins: Vec<(usize, bool)>,
    reduced: FxHashMap<u32, u32>,
    exported: FxHashMap<u32, u32>,
    /// `@[export sym]` mappings `(symbol, fn_id)` from `0..modules.len()`, reused when extending a prefix.
    exports: Vec<(String, u32)>,
    /// Function IDs whose binding is `BINDING_REGISTERED` (host overrides and runtime primitives), resolved eagerly
    /// while all other rows decode lazily from the `mmap`ped `ir-rows` sidecar.
    registered_ids: Vec<u32>,
    /// Unconditional cross-module duplicate IR declaration or `@[export]` symbol pairs `(a, b)` in `0..modules.len()`.
    ir_dup_collisions: Vec<(u32, u32)>,
    /// Unconditional cross-module `(provider_mod, consumer_mod)` pairs from `@[extern]`->`@[export]` and `[init]` links.
    extern_links: Vec<(u32, u32)>,
}

pub(super) struct PrefixRestore {
    pub(super) modules: usize,
    pub(super) fns: usize,
    pub(super) name_hashes: Vec<u64>,
    pub(super) exports: Vec<(String, u32)>,
    pub(super) ir_dup_collisions: Vec<(u32, u32)>,
    pub(super) extern_links: Vec<(u32, u32)>,
    pub(super) signatures: &'static [u8],
    pub(super) row_sig_offsets: Vec<u32>,
}

pub(super) struct Cache {
    path: PathBuf,
    pub(super) key: blake3::Hash,
    registrations_hash: [u8; 32],
    no_first_order: bool,
}

impl Cache {
    pub(super) fn new<H: Host>(rt: &Rt<H>, images: &Images, first: &[bool]) -> Option<Self> {
        if !rt.fns.is_empty() { return None; }
        let (path, identity) = images.registration_cache.as_ref()?;
        let marked: Vec<u8> = (0..images.modules().len()).map(|i| first.get(i).copied().unwrap_or(false) as u8).collect();
        let no_first_order = marked.iter().all(|&b| b == 0);
        let mut rh = blake3::Hasher::new();
        rh.update(&[u8::from(no_first_order)]);
        for r in rt.registrations() {
            rh.update(&(r.len() as u64).to_le_bytes());
            rh.update(r.as_bytes());
        }
        let registrations_hash = *rh.finalize().as_bytes();
        let mut h = blake3::Hasher::new();
        h.update(identity.as_bytes());
        // The images whose IR registers first decide which declaration a shared name's function is.
        h.update(&marked);
        h.update(&registrations_hash);
        Some(Self { path: path.clone(), key: h.finalize(), registrations_hash, no_first_order })
    }

    pub(super) fn restore<H: Host>(&self, rt: &mut Rt<H>, im: &Images) -> Result<bool, Error> {
        let mut candidates = vec![self.path.clone()];
        if let Some(dir_name) = self.path.parent().and_then(std::path::Path::file_name) {
            for root in &im.startup_search_dirs {
                let cand = root.join(dir_name).join("ir-functions.bin");
                if !candidates.contains(&cand) {
                    candidates.push(cand);
                }
            }
        }
        for cand in candidates {
            let data = match std::fs::read(&cand) {
                Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                other => other?,
            };
            let Some((header, payload)) = data.split_at_checked(64) else { continue };
            if &header[..32] != self.key.as_bytes() || &header[32..] != blake3::hash(payload).as_bytes() {
                continue;
            }
            let Ok(dir) = bincode::deserialize::<Directory>(payload) else { continue };
            drop(data);
            if Self::apply_directory(rt, im, dir, &cand, false)?.is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn find_best_prefix_candidate(&self, im: &Images) -> Option<(usize, PathBuf, Directory)> {
        if !self.no_first_order || im.startup_search_dirs.is_empty() {
            return None;
        }
        let fps: Vec<[u8; 32]> = im.modules().iter().map(|m| m.ir.fingerprint).collect();
        let mut best: Option<(usize, PathBuf, Directory)> = None;
        let try_candidate = |cand: PathBuf, expected_key: Option<blake3::Hash>, best: &mut Option<(usize, PathBuf, Directory)>| {
            let Ok(data) = std::fs::read(&cand) else { return false };
            let Some((header, payload)) = data.split_at_checked(64) else { return false };
            if let Some(k) = expected_key && &header[..32] != k.as_bytes() { return false; }
            if &header[32..] != blake3::hash(payload).as_bytes() { return false; }
            let Ok(dir) = bincode::deserialize::<Directory>(payload) else { return false };
            if dir.version != DIRECTORY_FORMAT_VERSION { return false; }
            let p = dir.modules.len();
            if p == 0 || p > fps.len() || dir.registrations_hash != self.registrations_hash || dir.modules.as_slice() != &fps[..p] {
                return false;
            }
            if best.as_ref().is_none_or(|(bp, _, _)| p > *bp) {
                *best = Some((p, cand, dir));
                return true;
            }
            false
        };
        let keyed = !im.startup_prefix_keys.is_empty() || im.startup_prefix_key_salt.is_some();
        let lazy_pkeys: Vec<blake3::Hash>;
        let prefix_keys: &[blake3::Hash] = if !im.startup_prefix_keys.is_empty() {
            &im.startup_prefix_keys
        } else if let Some(salt) = im.startup_prefix_key_salt {
            lazy_pkeys = im.compute_startup_prefix_keys(salt);
            &lazy_pkeys
        } else {
            &[]
        };
        if keyed {
            // Check direct `<toolchain>/startup/ir-functions.bin` files first, then look up only the exact
            // hex directory names corresponding to prefixes `modules[..p]` (longest first) instead of reading
            // every unrelated entry in `~/.cache/leap/startup`. Never fall back to an unrestricted scan when
            // startup prefix keys are in use (including when keys were deferred on an exact `olean-entries.bin` hit).
            let mut root_dirs: Vec<(&PathBuf, FxHashSet<String>)> = Vec::with_capacity(im.startup_search_dirs.len());
            for root in &im.startup_search_dirs {
                let direct = root.join("ir-functions.bin");
                if direct.is_file() {
                    try_candidate(direct, None, &mut best);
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
            let zeros = [0u8; 256];
            for p in (1..prefix_keys.len().min(fps.len())).rev() {
                if best.as_ref().is_some_and(|(bp, _, _)| *bp >= p) {
                    break;
                }
                let pkey = prefix_keys[p - 1];
                let dir_name = crate::native::hex(&pkey.as_bytes()[..16]);
                let mut expected: Option<blake3::Hash> = None;
                for (root, names) in &root_dirs {
                    if !names.contains(&dir_name) { continue; }
                    let cand = root.join(&dir_name).join("ir-functions.bin");
                    if !cand.is_file() { continue; }
                    let exp = *expected.get_or_insert_with(|| {
                        let mut kh = blake3::Hasher::new();
                        kh.update(pkey.as_bytes());
                        let mut rem = p;
                        while rem > 0 {
                            let step = rem.min(zeros.len());
                            kh.update(&zeros[..step]);
                            rem -= step;
                        }
                        kh.update(&self.registrations_hash);
                        kh.finalize()
                    });
                    if try_candidate(cand, Some(exp), &mut best) {
                        break;
                    }
                }
            }
        } else {
            for root in &im.startup_search_dirs {
                let direct = root.join("ir-functions.bin");
                if direct.is_file() {
                    try_candidate(direct, None, &mut best);
                }
                let Ok(entries) = std::fs::read_dir(root) else { continue };
                for entry in entries.flatten() {
                    let cand = entry.path().join("ir-functions.bin");
                    if cand.is_file() {
                        try_candidate(cand, None, &mut best);
                        if best.as_ref().is_some_and(|(bp, _, _)| *bp == fps.len()) { break; }
                    }
                }
            }
        }
        best
    }

    /// Search `im.startup_search_dirs` for the longest matching prefix cache (`0..p`) so extending a dependency
    /// set (e.g. toolchain -> toolchain + deps) touches zero IR pages of modules `0..p`.
    pub(super) fn restore_prefix<H: Host>(&self, rt: &mut Rt<H>, im: &Images) -> Result<Option<PrefixRestore>, Error> {
        let Some((_, cand_path, dir)) = self.find_best_prefix_candidate(im) else { return Ok(None) };
        Self::apply_directory(rt, im, dir, &cand_path, true)
    }

    fn apply_directory<H: Host>(
        rt: &mut Rt<H>, im: &Images, dir: Directory, dir_path: &std::path::Path, need_prefix: bool,
    ) -> Result<Option<PrefixRestore>, Error> {
        if dir.version != DIRECTORY_FORMAT_VERSION { return Ok(None); }
        let n = dir.row_count as usize;
        if dir.rows_file.1 != (n as u64) * (FLAT_ROW_BYTES as u64)
            || dir.hashes_file.1 != (n as u64) * 8
            || dir.slots_file.1 % 4 != 0
        {
            return Ok(None);
        }
        let slots_len = (dir.slots_file.1 / 4) as usize;
        if !slots_len.is_power_of_two() || slots_len <= n {
            return Ok(None);
        }
        let valid = |id: &u32| (*id as usize) < n;
        if dir.init_order.iter().any(|id| !valid(id))
            || dir.inits.iter().chain(&dir.reduced).chain(&dir.exported).any(|(a, b)| !valid(a) || !valid(b))
            || dir.exports.iter().any(|(_, id)| !valid(id))
            || dir.registered_ids.iter().any(|id| !valid(id))
            || dir.ir_dup_collisions.iter().chain(&dir.extern_links).any(|&(a, b)| (a as usize) >= dir.modules.len() || (b as usize) >= dir.modules.len())
        {
            return Ok(None);
        }
        let sig_path = sidecar_path_beside(dir_path, "ir-signatures", &dir.signatures.0);
        let Some(signatures) = map_readonly_file(&sig_path, dir.signatures.1, true)? else { return Ok(None) };
        let rows_path = sidecar_path_beside(dir_path, "ir-rows", &dir.rows_file.0);
        let Some(rows_bytes) = map_readonly_file(&rows_path, dir.rows_file.1, !need_prefix)? else { return Ok(None) };
        let slots_path = sidecar_path_beside(dir_path, "ir-slots", &dir.slots_file.0);
        let Some(slots_bytes) = map_readonly_file(&slots_path, dir.slots_file.1, true)? else { return Ok(None) };
        let regions = Regions::new(im);
        let sig_table = crate::ir::register_packed_signatures(signatures);
        let (name_hashes, row_sig_offsets) = if !need_prefix {
            let mapped = MappedRows {
                rows: rows_bytes,
                regions: regions.ordered.into_boxed_slice(),
                sig_table,
                signatures,
                len: n,
                allowed_modules: None,
            };
            let mut registered = FxHashMap::with_capacity_and_hasher(dir.registered_ids.len(), Default::default());
            for &id in &dir.registered_ids {
                let base = (id as usize) * FLAT_ROW_BYTES;
                let chunk = &rows_bytes[base..base + FLAT_ROW_BYTES];
                let name_region = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
                let name_offset = u64::from_le_bytes([chunk[8], chunk[9], chunk[10], chunk[11], chunk[12], chunk[13], chunk[14], chunk[15]]);
                let Some(raw_name) = mapped.resolve_raw(name_region, name_offset) else { return Ok(None) };
                let Ok(name) = raw_name.downcast::<crate::views::Name>() else { return Ok(None) };
                registered.insert(id, rt.registered_kind(name));
            }
            rt.install_mapped_imports(mapped, registered);
            (Vec::new(), Vec::new())
        } else {
            let hashes_path = sidecar_path_beside(dir_path, "ir-hashes", &dir.hashes_file.0);
            let Some(hashes_bytes) = map_readonly_file(&hashes_path, dir.hashes_file.1, false)? else { return Ok(None) };
            let name_hashes: Vec<u64> = hashes_bytes
                .chunks_exact(8)
                .map(|c| u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]))
                .collect();
            let mut functions = Vec::with_capacity(n);
            let mut row_sig_offsets = Vec::with_capacity(n);
            for chunk in rows_bytes.chunks_exact(FLAT_ROW_BYTES) {
                let name_loc = Location {
                    region: u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]),
                    offset: u64::from_le_bytes([chunk[8], chunk[9], chunk[10], chunk[11], chunk[12], chunk[13], chunk[14], chunk[15]]),
                };
                let decl_loc = Location {
                    region: u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]),
                    offset: u64::from_le_bytes([chunk[16], chunk[17], chunk[18], chunk[19], chunk[20], chunk[21], chunk[22], chunk[23]]),
                };
                let signature = u32::from_le_bytes([chunk[24], chunk[25], chunk[26], chunk[27]]);
                if signature as usize >= signatures.len() { return Ok(None); }
                let binding_word = u32::from_le_bytes([chunk[28], chunk[29], chunk[30], chunk[31]]);
                let (Some(name), Some(source)) = (regions.resolve(&name_loc), regions.resolve(&decl_loc)) else { return Ok(None) };
                if source.is_scalar() { return Ok(None); }
                let payload = binding_word & BINDING_PAYLOAD_MASK;
                let (kind, host) = match binding_word & !BINDING_PAYLOAD_MASK {
                    BINDING_IR => (Kind::Ir, false),
                    BINDING_MISSING => (Kind::Missing, false),
                    BINDING_REGISTERED => rt.registered_kind(name.downcast().expect("IR decl name")),
                    BINDING_ALIAS if valid(&payload) => (Kind::Alias(payload), false),
                    BINDING_EXPAND if valid(&payload) => (Kind::Expand(payload), false),
                    _ => return Ok(None),
                };
                functions.push(Fun::new_deferred(name, Some(Head::from_image_packed(source, sig_table, signature)), kind, host));
                row_sig_offsets.push(signature);
            }
            rt.install_imports(functions);
            (name_hashes, row_sig_offsets)
        };
        rt.imported_names = FunctionIndex::from_mapped(slots_bytes, dir.slots_file.2);
        rt.inits = dir.inits;
        rt.init_order = dir.init_order;
        rt.init_origins = dir.init_origins;
        rt.reduced_original = dir.reduced;
        rt.exported_original = dir.exported;
        rt.export_symbols = std::sync::Arc::new(dir.exports.iter().cloned().collect());
        rt.ir_dup_collisions = dir.ir_dup_collisions.clone();
        rt.extern_links = dir.extern_links.clone();
        Ok(Some(PrefixRestore {
            modules: dir.modules.len(),
            fns: n,
            name_hashes,
            exports: if need_prefix { dir.exports } else { Vec::new() },
            ir_dup_collisions: if need_prefix { dir.ir_dup_collisions } else { Vec::new() },
            extern_links: if need_prefix { dir.extern_links } else { Vec::new() },
            signatures,
            row_sig_offsets,
        }))
    }

    /// Once the sidecars are published, the linking process can use the same
    /// lazy directory as readers. Keep the linked functions until every mapping
    /// is ready since cache pruning can race publication.
    pub(super) fn save_and_map<H: Host>(
        &self, rt: &mut Rt<H>, im: &Images, prefix: Option<&PrefixRestore>, exports: Vec<(String, u32)>,
    ) -> Result<bool, Error> {
        let Some(dir) = self.save(rt, im, prefix, exports)? else { return Ok(false) };
        Ok(Self::apply_directory(rt, im, dir, &self.path, false)?.is_some())
    }

    fn save<H: Host>(
        &self, rt: &Rt<H>, im: &Images, prefix: Option<&PrefixRestore>, exports: Vec<(String, u32)>,
    ) -> Result<Option<Directory>, Error> {
        let regions = Regions::new(im);
        let mut packed = Vec::new();
        let prefix_fns = prefix.map_or(0, |p| p.fns);
        if let Some(p) = prefix {
            packed.extend_from_slice(p.signatures);
        }
        let n = rt.fns.len();
        let mut all_hashes = Vec::with_capacity(n);
        let mut rows_bytes = Vec::with_capacity(n * FLAT_ROW_BYTES);
        let mut registered_ids = Vec::new();
        for (id, f) in rt.fns.iter().enumerate() {
            let binding = match f.kind {
                Kind::Ir => BINDING_IR,
                Kind::PrimBorrow(_) | Kind::PrimDecl(_) | Kind::PrimTyped(_) => {
                    registered_ids.push(id as u32);
                    BINDING_REGISTERED
                }
                // A C function's address is this process's: the next one finds it again.
                Kind::Missing | Kind::Foreign(_) => BINDING_MISSING,
                Kind::Alias(g) => {
                    assert!(g <= BINDING_PAYLOAD_MASK, "IR function id exceeds flat binding limit");
                    BINDING_ALIAS | g
                }
                Kind::Expand(g) => {
                    assert!(g <= BINDING_PAYLOAD_MASK, "IR function id exceeds flat binding limit");
                    BINDING_EXPAND | g
                }
            };
            let Some(head) = f.head.as_ref() else {
                return Err(Error::Format("imported IR function missing head".into()));
            };
            let (signature, name_hash) = if id < prefix_fns {
                let p = prefix.unwrap();
                (p.row_sig_offsets[id], p.name_hashes[id])
            } else {
                let sig = u32::try_from(packed.len()).expect("packed signatures below 4 GiB");
                head.pack_uncached(&mut packed);
                (sig, FxBuildHasher.hash_one(crate::name::hash(f.name())))
            };
            let (Some(name), Some(declaration)) = (regions.locate(f.name_addr()), regions.locate(head.source_addr())) else {
                return Err(Error::Format("imported IR function outside its compacted images".into()));
            };
            all_hashes.push(name_hash);
            encode_flat_row(&mut rows_bytes, name, declaration, binding, signature);
        }
        let names = FunctionIndex::from_hashes(&all_hashes);
        let slots_bytes = names.as_le_bytes();
        let mut hashes_bytes = Vec::with_capacity(all_hashes.len() * 8);
        for &h in &all_hashes {
            hashes_bytes.extend_from_slice(&h.to_le_bytes());
        }
        let Some(sig_hash) = write_sidecar(&self.path, "ir-signatures", &packed)? else { return Ok(None) };
        let Some(rows_hash) = write_sidecar(&self.path, "ir-rows", &rows_bytes)? else { return Ok(None) };
        let Some(hashes_hash) = write_sidecar(&self.path, "ir-hashes", &hashes_bytes)? else { return Ok(None) };
        let Some(slots_hash) = write_sidecar(&self.path, "ir-slots", &slots_bytes)? else { return Ok(None) };
        let modules: Vec<[u8; 32]> = im.modules().iter().map(|m| m.ir.fingerprint).collect();
        let dir = Directory {
            version: DIRECTORY_FORMAT_VERSION,
            modules,
            registrations_hash: self.registrations_hash,
            row_count: u32::try_from(n).expect("IR function count"),
            rows_file: (rows_hash, rows_bytes.len() as u64),
            hashes_file: (hashes_hash, hashes_bytes.len() as u64),
            slots_file: (slots_hash, slots_bytes.len() as u64, names.id_mask),
            signatures: (sig_hash, packed.len() as u64),
            inits: rt.inits.clone(),
            init_order: rt.init_order.clone(),
            init_origins: rt.init_origins.clone(),
            reduced: rt.reduced_original.clone(),
            exported: rt.exported_original.clone(),
            exports,
            registered_ids,
            ir_dup_collisions: rt.ir_dup_collisions.clone(),
            extern_links: rt.extern_links.clone(),
        };
        let payload = bincode::serialize(&dir).expect("serialize imported IR directory");
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let sequence = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let tmp = self.path.with_extension(format!("{}.{}.tmp", std::process::id(), sequence));
        let write = || -> io::Result<()> {
            let mut file = std::fs::File::create(&tmp)?;
            file.write_all(self.key.as_bytes())?;
            file.write_all(blake3::hash(&payload).as_bytes())?;
            file.write_all(&payload)?;
            std::fs::rename(&tmp, &self.path)
        };
        match write() {
            // A pruning process may have removed the directory meanwhile: the next process then links the images again.
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => {
                let _ = std::fs::remove_file(tmp);
                return Err(e.into());
            }
            Ok(()) => {}
        }
        Ok(Some(dir))
    }
}

/// A content-addressed sidecar file `<prefix>-<hash>.bin` beside `dir_path`.
fn sidecar_path_beside(dir_path: &std::path::Path, prefix: &str, hash: &[u8; 32]) -> PathBuf {
    let name = hash.iter().map(|b| format!("{b:02x}")).collect::<String>();
    dir_path.with_file_name(format!("{prefix}-{name}.bin"))
}

fn write_sidecar(dir_path: &std::path::Path, prefix: &str, bytes: &[u8]) -> Result<Option<[u8; 32]>, Error> {
    let hash = *blake3::hash(bytes).as_bytes();
    let path = sidecar_path_beside(dir_path, prefix, &hash);
    if !path.exists() {
        let tmp = path.with_extension(format!("{}.tmp", std::process::id()));
        match std::fs::write(&tmp, bytes).and_then(|()| std::fs::rename(&tmp, &path)) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => {
                let _ = std::fs::remove_file(tmp);
                return Err(e.into());
            }
            Ok(()) => {}
        }
    }
    Ok(Some(hash))
}

/// Map a content-addressed read-only sidecar file of exact length `len` for the process.
/// Returns `None` when it is missing or has another length.
fn map_readonly_file(path: &std::path::Path, len: u64, random: bool) -> Result<Option<&'static [u8]>, Error> {
    use std::os::fd::AsRawFd;
    let file = match std::fs::File::open(path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        other => other?,
    };
    if file.metadata()?.len() != len { return Ok(None); }
    if len == 0 { return Ok(Some(&[])); }
    let size = usize::try_from(len).map_err(|_| Error::Format("directory sidecar too large".into()))?;
    // SAFETY: the file is named by its content and replaced only by rename; the mapping lives for the process.
    unsafe {
        let at = libc::mmap(std::ptr::null_mut(), size, libc::PROT_READ, libc::MAP_PRIVATE, file.as_raw_fd(), 0);
        if at == libc::MAP_FAILED { return Err(io::Error::last_os_error().into()); }
        let advice = if random { libc::MADV_RANDOM } else { libc::MADV_SEQUENTIAL };
        if libc::madvise(at, size, advice) != 0 { return Err(io::Error::last_os_error().into()); }
        Ok(Some(std::slice::from_raw_parts(at as *const u8, size)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct NoHost;
    impl Host for NoHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> crate::interp::R<usize> {
            crate::interp::trap("external object")
        }
        fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> crate::interp::R<Ref<'a>> {
            crate::interp::trap("external object")
        }
        fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> crate::interp::R<u64> {
            crate::interp::trap("external object")
        }
    }

    fn write_dir_file(path: &std::path::Path, key: blake3::Hash, dir: &Directory) {
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).unwrap();
        }
        let payload = bincode::serialize(dir).unwrap();
        let mut bytes = Vec::with_capacity(64 + payload.len());
        bytes.extend_from_slice(key.as_bytes());
        bytes.extend_from_slice(blake3::hash(&payload).as_bytes());
        bytes.extend_from_slice(&payload);
        std::fs::write(path, bytes).unwrap();
    }

    fn make_dummy_dir(modules: Vec<[u8; 32]>, registrations_hash: [u8; 32]) -> Directory {
        Directory {
            version: DIRECTORY_FORMAT_VERSION,
            modules,
            registrations_hash,
            row_count: 0,
            rows_file: ([0; 32], 0),
            hashes_file: ([0; 32], 0),
            slots_file: ([0; 32], 8, 1),
            signatures: ([0; 32], 0),
            inits: FxHashMap::default(),
            init_order: Vec::new(),
            init_origins: Vec::new(),
            reduced: FxHashMap::default(),
            exported: FxHashMap::default(),
            exports: Vec::new(),
            registered_ids: Vec::new(),
            ir_dup_collisions: Vec::new(),
            extern_links: Vec::new(),
        }
    }

    #[test]
    fn deferred_prefix_keys_reject_unrelated_same_ir_cache_on_exact_ir_failure() {
        let dir = std::env::temp_dir().join(format!("leap-rt-deferred-pkeys-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let root = dir.join("startup");
        std::fs::create_dir_all(&root).unwrap();

        let ir_a = *blake3::hash(b"ir-a").as_bytes();
        let ir_b = *blake3::hash(b"ir-b").as_bytes();
        let olean_a_current = *blake3::hash(b"olean-a-current").as_bytes();
        let olean_a_other = *blake3::hash(b"olean-a-other").as_bytes();
        let olean_b = *blake3::hash(b"olean-b").as_bytes();

        let mut im = Images::from_test_modules(&[("ModA", ir_a, olean_a_current), ("ModB", ir_b, olean_b)]);
        let salt = "test-image-cache-id";
        let expected_pkeys = im.compute_startup_prefix_keys(salt);
        assert_eq!(expected_pkeys.len(), 2);
        let exact_identity = expected_pkeys[1];
        let exact_dir_name = crate::native::hex(&exact_identity.as_bytes()[..16]);
        let exact_path = root.join(&exact_dir_name).join("ir-functions.bin");

        // Defer startup_prefix_keys (exact `olean-entries.bin` hit), leaving only `startup_prefix_key_salt`.
        im.registration_cache = Some((exact_path.clone(), exact_identity));
        im.startup_search_dirs = vec![root.clone()];
        im.startup_prefix_keys.clear();
        im.startup_prefix_key_salt = Some(salt);

        let rt = Rt::new(NoHost);
        let cache = Cache::new(&rt, &im, &[false, false]).expect("cache");

        // Exact IR file exists on disk (as after a valid olean-entries.bin hit) but is truncated and rejected.
        std::fs::create_dir_all(exact_path.parent().unwrap()).unwrap();
        std::fs::write(&exact_path, b"truncated").unwrap();
        let mut rt_restore = Rt::new(NoHost);
        assert!(!cache.restore(&mut rt_restore, &im).unwrap());

        // Write an unrelated hashed cache directory with the EXACT same IR fingerprints and registrations_hash,
        // but for a different olean[2] entry fingerprint (`olean_a_other`).
        let other_im = Images::from_test_modules(&[("ModA", ir_a, olean_a_other), ("ModB", ir_b, olean_b)]);
        let other_pkeys = other_im.compute_startup_prefix_keys(salt);
        let other_dir_name = crate::native::hex(&other_pkeys[1].as_bytes()[..16]);
        assert_ne!(other_dir_name, exact_dir_name);
        let other_cache_key = {
            let mut h = blake3::Hasher::new();
            h.update(other_pkeys[1].as_bytes());
            h.update(&[0u8; 2]);
            h.update(&cache.registrations_hash);
            h.finalize()
        };
        write_dir_file(
            &root.join(&other_dir_name).join("ir-functions.bin"),
            other_cache_key,
            &make_dummy_dir(vec![ir_a, ir_b], cache.registrations_hash),
        );

        // Lazy keyed prefix lookup must NOT accept the unrelated same-IR/different-entries hashed directory.
        assert!(cache.find_best_prefix_candidate(&im).is_none());

        // Also cover a syntactically valid exact IR file whose sidecar is missing: `restore` must reject it,
        // and lazy keyed prefix lookup (even while the broken exact file stays on disk) still ignores the
        // unrelated hashed directory and falls back only to a matching keyed prefix.
        write_dir_file(&exact_path, cache.key, &make_dummy_dir(vec![ir_a, ir_b], cache.registrations_hash));
        assert!(!cache.restore(&mut rt_restore, &im).unwrap());
        assert!(cache.find_best_prefix_candidate(&im).is_none());
        assert!(cache.restore_prefix(&mut rt_restore, &im).unwrap().is_none());

        // Writing a matching keyed prefix cache for `[ModA]` with `olean_a_current` must be found lazily.
        let prefix1_dir_name = crate::native::hex(&expected_pkeys[0].as_bytes()[..16]);
        let prefix1_cache_key = {
            let mut h = blake3::Hasher::new();
            h.update(expected_pkeys[0].as_bytes());
            h.update(&[0u8; 1]);
            h.update(&cache.registrations_hash);
            h.finalize()
        };
        write_dir_file(
            &root.join(&prefix1_dir_name).join("ir-functions.bin"),
            prefix1_cache_key,
            &make_dummy_dir(vec![ir_a], cache.registrations_hash),
        );
        let (p, path, _) = cache.find_best_prefix_candidate(&im).expect("keyed prefix match");
        assert_eq!(p, 1);
        assert_eq!(path, root.join(&prefix1_dir_name).join("ir-functions.bin"));

        let _ = std::fs::remove_dir_all(&dir);
    }
}
