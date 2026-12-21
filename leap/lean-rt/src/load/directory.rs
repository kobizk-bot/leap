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

/// The bytes of a directory part: a sidecar file mapped for the rest of the process, or this process's own.
#[derive(Clone)]
pub(crate) enum Bytes {
    Mapped(&'static [u8]),
    Own(std::sync::Arc<[u8]>),
}

impl std::ops::Deref for Bytes {
    type Target = [u8];
    #[inline(always)]
    fn deref(&self) -> &[u8] {
        match self {
            Self::Mapped(b) => b,
            Self::Own(b) => b,
        }
    }
}

impl Bytes {
    /// Release the clean pages of a mapped file, which it reads back on use. The process's own bytes have no file
    /// to read them back from, and stay.
    fn release_pages(&self) {
        if let Self::Mapped(b) = self {
            crate::region::release_arena_slice(b);
        }
    }
}

#[derive(Clone, Default)]
enum FunctionSlots {
    #[default]
    Empty,
    Owned(Vec<u32>),
    Bytes(Bytes),
}

impl FunctionSlots {
    #[inline]
    fn len(&self) -> usize {
        match self {
            Self::Empty => 0,
            Self::Owned(v) => v.len(),
            Self::Bytes(b) => b.len() / 4,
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
            Self::Bytes(b) => {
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
        if let FunctionSlots::Bytes(bytes) = &self.slots {
            bytes.release_pages();
        }
    }

    pub(crate) fn new_prefix<H: Host>(fns: &Functions<H>, count: usize) -> Self {
        let hashes: Vec<u64> = fns.iter().take(count).map(|fun| FxBuildHasher.hash_one(crate::name::hash(fun.name()))).collect();
        Self::from_hashes(&hashes)
    }

    fn layout(count: usize) -> (u32, usize) {
        let len = u32::try_from(count).expect("IR function count");
        let id_mask = u32::MAX >> len.leading_zeros().min(31);
        let capacity = (count + count / 2 + 1).next_power_of_two();
        (id_mask, capacity)
    }

    #[inline]
    fn probe_insert(
        capacity: usize,
        id_mask: u32,
        id: u32,
        hash: u64,
        mut try_insert: impl FnMut(usize, u32) -> bool,
    ) -> bool {
        let mask = capacity - 1;
        let entry = (id + 1) | ((hash >> 32) as u32 & !id_mask);
        let mut i = hash as usize & mask;
        for _ in 0..capacity {
            if try_insert(i, entry) {
                return true;
            }
            i = (i + 1) & mask;
        }
        false
    }

    pub(crate) fn from_hashes(hashes: &[u64]) -> Self {
        let (id_mask, capacity) = Self::layout(hashes.len());
        let mut slots = vec![0u32; capacity];
        for (id, &hash) in hashes.iter().enumerate() {
            let ok = Self::probe_insert(capacity, id_mask, id as u32, hash, |i, w| {
                if slots[i] == 0 {
                    slots[i] = w;
                    true
                } else {
                    false
                }
            });
            debug_assert!(ok, "FunctionIndex capacity exceeds count");
        }
        Self { slots: FunctionSlots::Owned(slots), id_mask }
    }

    fn from_hash_byte_parts(parts: &[&[u8]]) -> Self {
        let total_bytes: usize = parts.iter().map(|p| p.len()).sum();
        debug_assert!(parts.iter().all(|p| p.len() % 8 == 0));
        let (id_mask, capacity) = Self::layout(total_bytes / 8);
        let mut slots = vec![0u32; capacity];
        let mut id = 0u32;
        for part in parts {
            for chunk in part.chunks_exact(8) {
                let hash = u64::from_le_bytes([
                    chunk[0], chunk[1], chunk[2], chunk[3],
                    chunk[4], chunk[5], chunk[6], chunk[7],
                ]);
                let ok = Self::probe_insert(capacity, id_mask, id, hash, |i, w| {
                    if slots[i] == 0 {
                        slots[i] = w;
                        true
                    } else {
                        false
                    }
                });
                debug_assert!(ok, "FunctionIndex capacity exceeds count");
                id += 1;
            }
        }
        Self { slots: FunctionSlots::Owned(slots), id_mask }
    }

    fn extend_mapped_bytes<'a>(
        prefix_slots: &'a [u8],
        prefix_id_mask: u32,
        prefix_fns: usize,
        new_hashes: &[u64],
    ) -> Option<(std::borrow::Cow<'a, [u8]>, u32)> {
        let (id_mask, capacity) = Self::layout(prefix_fns + new_hashes.len());
        if prefix_id_mask != id_mask || prefix_slots.len() != capacity * 4 {
            return None;
        }
        if new_hashes.is_empty() {
            return Some((std::borrow::Cow::Borrowed(prefix_slots), id_mask));
        }
        let mut out = prefix_slots.to_vec();
        for (offset, &hash) in new_hashes.iter().enumerate() {
            let id = (prefix_fns + offset) as u32;
            let ok = Self::probe_insert(capacity, id_mask, id, hash, |i, w| {
                let off = i * 4;
                if u32::from_le_bytes([out[off], out[off + 1], out[off + 2], out[off + 3]]) == 0 {
                    out[off..off + 4].copy_from_slice(&w.to_le_bytes());
                    true
                } else {
                    false
                }
            });
            if !ok {
                return None;
            }
        }
        Some((std::borrow::Cow::Owned(out), id_mask))
    }

    fn from_bytes(bytes: Bytes, id_mask: u32) -> Self {
        Self { slots: FunctionSlots::Bytes(bytes), id_mask }
    }

    /// The slots of the index of `base_fns` functions whose slots are `base` (or none) and name hashes `base_hashes`,
    /// extended by the functions of name hashes `new_hashes` (`new_hash_bytes` little-endian), and their `id_mask`.
    fn extended_bytes<'a>(
        base: Option<(&'a [u8], u32)>, base_fns: usize, base_hashes: &[u8], new_hashes: &[u64], new_hash_bytes: &[u8],
    ) -> (std::borrow::Cow<'a, [u8]>, u32) {
        if let Some((slots, id_mask)) = base
            && let Some(extended) = Self::extend_mapped_bytes(slots, id_mask, base_fns, new_hashes)
        {
            return extended;
        }
        let names = Self::from_hash_byte_parts(&[base_hashes, new_hash_bytes]);
        (std::borrow::Cow::Owned(names.as_le_bytes()), names.id_mask)
    }

    fn as_le_bytes(&self) -> Vec<u8> {
        match &self.slots {
            FunctionSlots::Empty => Vec::new(),
            FunctionSlots::Bytes(b) => b.to_vec(),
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

#[derive(Serialize, Deserialize, Clone, Copy)]
pub(crate) struct Location {
    pub(crate) region: u32,
    offset: u64,
}

impl Location {
    /// The module whose IR holds the object here, if it is no scalar.
    pub(crate) fn module(self) -> Option<u32> {
        (self.region != u32::MAX).then_some(self.region / 2)
    }
}

pub(crate) struct Regions {
    ordered: Vec<Region>,
    by_address: Vec<usize>,
}

impl Regions {
    pub(crate) fn new(images: &Images) -> Self {
        let ordered: Vec<_> = images.modules().iter().flat_map(|m| [m.ir_sig.unwrap_or(m.ir), m.ir]).collect();
        let mut by_address: Vec<_> = (0..ordered.len()).collect();
        by_address.sort_unstable_by_key(|&i| (ordered[i].begin, i));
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

    /// The object (or scalar) at `loc`, which [`Regions::locate`] gave.
    pub(crate) fn object(&self, loc: Location) -> Option<Ref<'static>> {
        resolve_location(&self.ordered, loc.region, loc.offset)
    }
}

fn resolve_location(regions: &[Region], region: u32, offset: u64) -> Option<Ref<'static>> {
    if region == u32::MAX {
        return (offset == 1).then_some(Ref::scalar(0));
    }
    let r = regions.get(region as usize)?;
    let off = usize::try_from(offset).ok()?;
    r.object_at(off, 16)
}

pub(super) const FLAT_ROW_BYTES: usize = 32;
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
    rows: Bytes,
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

    /// Release the clean pages of the signatures sidecar, a whole, permanent, read-only file mapping, and of the rows
    /// when they are one too ([`Bytes::release_pages`]): rows of this process's own stay.
    pub(crate) fn release_pages(&self) {
        self.rows.release_pages();
        crate::region::release_arena_slice(self.signatures);
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    #[inline]
    fn resolve_raw(&self, region: u32, offset: u64) -> Option<Ref<'static>> {
        resolve_location(&self.regions, region, offset)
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

    #[inline(always)]
    pub(crate) fn is_expand_to_at(&self, id: usize, target: u32) -> bool {
        let base = id * FLAT_ROW_BYTES;
        let chunk = &self.rows[base..base + FLAT_ROW_BYTES];
        let decl_region = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        if !self.is_allowed_region(decl_region) {
            return false;
        }
        let binding_word = u32::from_le_bytes([chunk[28], chunk[29], chunk[30], chunk[31]]);
        binding_word == (BINDING_EXPAND | target)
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

    /// Packed signature slice for row `id` without decoding `Fun<H>` or touching IR image pages.
    #[inline(always)]
    pub(crate) fn quick_sig_bytes(&self, id: usize) -> Option<&[u8]> {
        let base = id * FLAT_ROW_BYTES;
        let chunk = &self.rows[base..base + FLAT_ROW_BYTES];
        let decl_region = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        if !self.is_allowed_region(decl_region) {
            return None;
        }
        let signature = u32::from_le_bytes([chunk[24], chunk[25], chunk[26], chunk[27]]) as usize;
        Some(&self.signatures[signature..])
    }

    /// Return type code for row `id` without decoding `Fun<H>` or touching IR image pages.
    #[inline(always)]
    pub(crate) fn quick_ret_code(&self, id: usize) -> Option<u8> {
        let base = id * FLAT_ROW_BYTES;
        let chunk = &self.rows[base..base + FLAT_ROW_BYTES];
        let decl_region = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        if !self.is_allowed_region(decl_region) {
            return None;
        }
        let signature = u32::from_le_bytes([chunk[24], chunk[25], chunk[26], chunk[27]]) as usize;
        Some(self.signatures[signature + 1])
    }

    /// Parameter count for row `id` without decoding `Fun<H>` or touching IR image pages.
    #[inline(always)]
    pub(crate) fn quick_arity(&self, id: usize) -> Option<usize> {
        let base = id * FLAT_ROW_BYTES;
        let chunk = &self.rows[base..base + FLAT_ROW_BYTES];
        let decl_region = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        if !self.is_allowed_region(decl_region) {
            return None;
        }
        let signature = u32::from_le_bytes([chunk[24], chunk[25], chunk[26], chunk[27]]) as usize;
        let sig = &self.signatures[signature..];
        Some(u16::from_le_bytes([sig[2], sig[3]]) as usize)
    }

    /// `fdecl.info.sorryDep?` for row `id` without decoding `Fun<H>` or validating `IrFnBody`.
    #[inline]
    pub(crate) fn quick_sorry_dep(&self, id: usize) -> Option<String> {
        let base = id * FLAT_ROW_BYTES;
        let chunk = &self.rows[base..base + FLAT_ROW_BYTES];
        let decl_region = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        if !self.is_allowed_region(decl_region) {
            return None;
        }
        let decl_offset = u64::from_le_bytes([chunk[16], chunk[17], chunk[18], chunk[19], chunk[20], chunk[21], chunk[22], chunk[23]]);
        let decl = self.resolve_raw(decl_region, decl_offset)?;
        crate::ir::sorry_dep_raw(decl)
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

pub(super) fn encode_binding<H: Host>(kind: &Kind<H>) -> (u32, bool) {
    match kind {
        Kind::Ir => (BINDING_IR, false),
        Kind::PrimBorrow(_) | Kind::PrimDecl(_) | Kind::PrimTyped(_) => (BINDING_REGISTERED, true),
        // A C function's address is this process's: the next one finds it again.
        Kind::Missing | Kind::Foreign(_) => (BINDING_MISSING, false),
        Kind::Alias(g) => {
            assert!(*g <= BINDING_PAYLOAD_MASK, "IR function id exceeds flat binding limit");
            (BINDING_ALIAS | *g, false)
        }
        Kind::Expand(g) => {
            assert!(*g <= BINDING_PAYLOAD_MASK, "IR function id exceeds flat binding limit");
            (BINDING_EXPAND | *g, false)
        }
    }
}

pub(super) fn encode_flat_row(out: &mut Vec<u8>, name: Location, decl: Location, binding: u32, signature: u32) {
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
    rows_bytes: &'static [u8],
    hashes_bytes: &'static [u8],
    slots_bytes: &'static [u8],
    slots_id_mask: u32,
    signatures: &'static [u8],
    registered_ids: Vec<u32>,
    pub(super) exports: Vec<(String, u32)>,
    pub(super) ir_dup_collisions: Vec<(u32, u32)>,
    pub(super) extern_links: Vec<(u32, u32)>,
}

/// The directory a save extends: its functions are the first `fns` of the saved one.
#[derive(Clone, Copy)]
struct Base<'a> {
    fns: usize,
    rows: &'a [u8],
    hashes: &'a [u8],
    slots: &'a [u8],
    slots_id_mask: u32,
    signatures: &'a [u8],
    registered_ids: &'a [u32],
}

impl PrefixRestore {
    fn base(&self) -> Base<'_> {
        Base {
            fns: self.fns,
            rows: self.rows_bytes,
            hashes: self.hashes_bytes,
            slots: self.slots_bytes,
            slots_id_mask: self.slots_id_mask,
            signatures: self.signatures,
            registered_ids: &self.registered_ids,
        }
    }

    pub(super) fn signatures_len(&self) -> usize {
        self.signatures.len()
    }

    fn release_hashes(&self) {
        crate::region::release_arena_slice(self.hashes_bytes);
    }

    fn release_all_pages(&self) {
        crate::region::release_arena_slice(self.rows_bytes);
        crate::region::release_arena_slice(self.hashes_bytes);
        crate::region::release_arena_slice(self.slots_bytes);
        crate::region::release_arena_slice(self.signatures);
    }
}

/// The parts of a directory [`Cache::install`] installs.
struct Parts<'a> {
    rows: Bytes,
    slots: Bytes,
    slots_id_mask: u32,
    signatures: &'static [u8],
    registered_ids: &'a [u32],
}

/// A directory this process links and has not published: the restored prefix's functions and those the imports add,
/// which [`Cache::install_private`] installs so that linking records its changes of them as a change of any imported
/// function. Its signatures are the published sidecar's, mapped once: a published directory takes their table.
pub(super) struct Private {
    fns: usize,
    rows: std::sync::Arc<[u8]>,
    hashes: Vec<u8>,
    slots: std::sync::Arc<[u8]>,
    slots_id_mask: u32,
    signatures: &'static [u8],
    registered_ids: Vec<u32>,
}

impl Private {
    fn base(&self) -> Base<'_> {
        Base {
            fns: self.fns,
            rows: &self.rows,
            hashes: &self.hashes,
            slots: &self.slots,
            slots_id_mask: self.slots_id_mask,
            signatures: self.signatures,
            registered_ids: &self.registered_ids,
        }
    }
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
        let Some(signatures) = map_readonly_file(&sig_path, dir.signatures.1, !need_prefix)? else { return Ok(None) };
        let rows_path = sidecar_path_beside(dir_path, "ir-rows", &dir.rows_file.0);
        let Some(rows_bytes) = map_readonly_file(&rows_path, dir.rows_file.1, !need_prefix)? else { return Ok(None) };
        let slots_path = sidecar_path_beside(dir_path, "ir-slots", &dir.slots_file.0);
        let Some(slots_bytes) = map_readonly_file(&slots_path, dir.slots_file.1, !need_prefix)? else { return Ok(None) };
        let hashes_bytes = if need_prefix {
            let hashes_path = sidecar_path_beside(dir_path, "ir-hashes", &dir.hashes_file.0);
            let Some(bytes) = map_readonly_file(&hashes_path, dir.hashes_file.1, false)? else { return Ok(None) };
            bytes
        } else {
            &[]
        };
        let parts = Parts {
            rows: Bytes::Mapped(rows_bytes),
            slots: Bytes::Mapped(slots_bytes),
            slots_id_mask: dir.slots_file.2,
            signatures,
            registered_ids: &dir.registered_ids,
        };
        if !Self::install(rt, im, parts) {
            return Ok(None);
        }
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
            rows_bytes,
            hashes_bytes,
            slots_bytes,
            slots_id_mask: dir.slots_file.2,
            signatures,
            registered_ids: if need_prefix { dir.registered_ids } else { Vec::new() },
            exports: if need_prefix { dir.exports } else { Vec::new() },
            ir_dup_collisions: if need_prefix { dir.ir_dup_collisions } else { Vec::new() },
            extern_links: if need_prefix { dir.extern_links } else { Vec::new() },
        }))
    }

    /// Install the directory of `parts` over `rt`, validating its registered functions' names first: false, with `rt`
    /// untouched, when one is not a name.
    fn install<H: Host>(rt: &mut Rt<H>, im: &Images, parts: Parts<'_>) -> bool {
        let n = parts.rows.len() / FLAT_ROW_BYTES;
        let regions = Regions::new(im).ordered.into_boxed_slice();
        let mut registered = FxHashMap::with_capacity_and_hasher(parts.registered_ids.len(), Default::default());
        for &id in parts.registered_ids {
            let base = (id as usize) * FLAT_ROW_BYTES;
            let chunk = &parts.rows[base..base + FLAT_ROW_BYTES];
            let name_region = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            let name_offset = u64::from_le_bytes([chunk[8], chunk[9], chunk[10], chunk[11], chunk[12], chunk[13], chunk[14], chunk[15]]);
            let Some(raw_name) = resolve_location(&regions, name_region, name_offset) else { return false };
            let Ok(name) = raw_name.downcast::<crate::views::Name>() else { return false };
            registered.insert(id, rt.registered_kind(name));
        }
        // The process registers a signatures mapping once: another install of the same mapping reuses its table.
        let sig_table = crate::ir::register_packed_signatures(parts.signatures);
        let mapped = MappedRows {
            rows: parts.rows,
            regions,
            sig_table,
            signatures: parts.signatures,
            len: n,
            allowed_modules: None,
        };
        rt.install_mapped_imports(mapped, registered);
        rt.imported_names = FunctionIndex::from_bytes(parts.slots, parts.slots_id_mask);
        true
    }

    /// Once the sidecars are published, the linking process can use the same
    /// lazy directory as readers. Keep the linked functions until every mapping
    /// is ready since cache pruning can race publication.
    pub(super) fn save_and_map<H: Host>(
        &self, rt: &mut Rt<H>, im: &Images, prefix: Option<&PrefixRestore>, exports: Vec<(String, u32)>,
    ) -> Result<bool, Error> {
        let dir = self.save(rt, im, prefix.map(PrefixRestore::base), exports)?;
        if let Some(p) = prefix {
            p.release_hashes();
        }
        let Some(dir) = dir else { return Ok(false) };
        let mapped = Self::apply_directory(rt, im, dir, &self.path, false)?.is_some();
        if mapped && let Some(p) = prefix {
            p.release_all_pages();
        }
        Ok(mapped)
    }

    /// Install over `rt` the directory of its functions (a restored prefix's, or none) and those `scanned` adds,
    /// with `scanned`'s `@[export]` links. `None`, with `rt` untouched, when the signatures sidecar cannot be published
    /// beside the directory (a pruning process removed it).
    pub(super) fn install_private<H: Host>(
        &self, rt: &mut Rt<H>, im: &Images, prefix: Option<&PrefixRestore>, scanned: super::scan::Scanned<H>,
    ) -> Result<Option<Private>, Error> {
        let base = prefix.map(PrefixRestore::base);
        let prefix_fns = base.map_or(0, |b| b.fns);
        debug_assert_eq!(rt.fns.len(), prefix_fns);
        let Some((sig_hash, sig_len)) =
            write_sidecar_parts(&self.path, "ir-signatures", &[base.map_or(&[][..], |b| b.signatures), &scanned.signatures])?
        else {
            return Ok(None);
        };
        let sig_path = sidecar_path_beside(&self.path, "ir-signatures", &sig_hash);
        let Some(signatures) = map_readonly_file(&sig_path, sig_len, true)? else { return Ok(None) };
        drop(scanned.signatures);
        let n = prefix_fns + scanned.hashes.len();
        let mut rows = Vec::with_capacity(n * FLAT_ROW_BYTES);
        rows.extend_from_slice(base.map_or(&[][..], |b| b.rows));
        rows.extend_from_slice(&scanned.rows);
        drop(scanned.rows);
        let new_hash_bytes: Vec<u8> = scanned.hashes.iter().flat_map(|h| h.to_le_bytes()).collect();
        let prefix_hashes = base.map_or(&[][..], |b| b.hashes);
        let (slots, slots_id_mask) = FunctionIndex::extended_bytes(
            base.map(|b| (b.slots, b.slots_id_mask)), prefix_fns, prefix_hashes, &scanned.hashes, &new_hash_bytes,
        );
        let slots: std::sync::Arc<[u8]> = slots.into();
        let mut hashes = Vec::with_capacity(n * 8);
        hashes.extend_from_slice(prefix_hashes);
        hashes.extend_from_slice(&new_hash_bytes);
        drop(new_hash_bytes);
        let mut registered_ids = base.map_or_else(Vec::new, |b| b.registered_ids.to_vec());
        let mut registered = FxHashMap::with_capacity_and_hasher(registered_ids.len() + scanned.registered.len(), Default::default());
        for &id in &registered_ids {
            let name = rt.fns.imported_name(id as usize);
            registered.insert(id, rt.registered_kind(name));
        }
        for (id, kind, host) in scanned.registered {
            registered_ids.push(id);
            registered.insert(id, (kind, host));
        }
        let rows: std::sync::Arc<[u8]> = rows.into();
        let sig_table = crate::ir::register_packed_signatures(signatures);
        let mapped = MappedRows {
            rows: Bytes::Own(rows.clone()),
            regions: Regions::new(im).ordered.into_boxed_slice(),
            sig_table,
            signatures,
            len: n,
            allowed_modules: None,
        };
        rt.extend_mapped_imports(mapped, registered);
        rt.imported_names = FunctionIndex::from_bytes(Bytes::Own(slots.clone()), slots_id_mask);
        for (id, imp) in scanned.exports {
            rt.export(id, imp);
        }
        Ok(Some(Private { fns: n, rows, hashes, slots, slots_id_mask, signatures, registered_ids }))
    }

    /// Publish the directory `private` linked, with the changes `rt` made to its functions, and install it over `rt`:
    /// the published one, or `private` with the changes when a pruning process removed the directory meanwhile.
    pub(super) fn publish_private<H: Host>(
        &self, rt: &mut Rt<H>, im: &Images, prefix: Option<&PrefixRestore>, private: Private, exports: Vec<(String, u32)>,
    ) -> Result<(), Error> {
        debug_assert!(rt.fns.added_slice().is_empty());
        let dir = self.save(rt, im, Some(private.base()), exports)?;
        // The private directory holds the prefix's parts: its mappings are unused.
        if let Some(p) = prefix {
            p.release_all_pages();
        }
        if let Some(dir) = dir {
            debug_assert_eq!(dir.signatures.1, private.signatures.len() as u64);
            let rows = map_readonly_file(&sidecar_path_beside(&self.path, "ir-rows", &dir.rows_file.0), dir.rows_file.1, true)?;
            let slots = map_readonly_file(&sidecar_path_beside(&self.path, "ir-slots", &dir.slots_file.0), dir.slots_file.1, true)?;
            if let (Some(rows), Some(slots)) = (rows, slots) {
                let parts = Parts {
                    rows: Bytes::Mapped(rows),
                    slots: Bytes::Mapped(slots),
                    slots_id_mask: dir.slots_file.2,
                    signatures: private.signatures,
                    registered_ids: &dir.registered_ids,
                };
                if Self::install(rt, im, parts) {
                    return Ok(());
                }
            }
        }
        let (rows, registered_ids) = patch_rows(rt, &private.rows, private.registered_ids)?;
        let parts = Parts {
            rows: Bytes::Own(rows.into()),
            slots: Bytes::Own(private.slots),
            slots_id_mask: private.slots_id_mask,
            signatures: private.signatures,
            registered_ids: &registered_ids,
        };
        if !Self::install(rt, im, parts) {
            return Err(Error::Format("linked IR function name is not a name".into()));
        }
        Ok(())
    }

    fn save<H: Host>(
        &self, rt: &Rt<H>, im: &Images, base: Option<Base<'_>>, exports: Vec<(String, u32)>,
    ) -> Result<Option<Directory>, Error> {
        let prefix_fns = base.map_or(0, |b| b.fns);
        debug_assert_eq!(rt.fns.imported_len(), prefix_fns);
        let added = rt.fns.added_slice();
        let n = prefix_fns + added.len();
        debug_assert_eq!(n, rt.fns.len());
        let prefix_sig = base.map_or(&[][..], |b| b.signatures);
        let prefix_rows = base.map_or(&[][..], |b| b.rows);
        let prefix_hashes = base.map_or(&[][..], |b| b.hashes);
        let mut new_packed = Vec::new();
        let mut new_rows_bytes = Vec::with_capacity(added.len() * FLAT_ROW_BYTES);
        let mut new_hashes = Vec::with_capacity(added.len());
        let mut new_hashes_bytes = Vec::with_capacity(added.len() * 8);
        let mut added_registered_ids = Vec::new();
        if !added.is_empty() {
            let sig_base = prefix_sig.len();
            let regions = Regions::new(im);
            for (offset, f) in added.iter().enumerate() {
                let id = prefix_fns + offset;
                let (binding, is_registered) = encode_binding(&f.kind);
                if is_registered {
                    added_registered_ids.push(id as u32);
                }
                let Some(head) = f.head.as_ref() else {
                    return Err(Error::Format("imported IR function missing head".into()));
                };
                let sig = u32::try_from(sig_base + new_packed.len()).expect("packed signatures below 4 GiB");
                head.pack_uncached(&mut new_packed);
                let name_hash = FxBuildHasher.hash_one(crate::name::hash(f.name()));
                let (Some(name), Some(declaration)) = (regions.locate(f.name_addr()), regions.locate(head.source_addr())) else {
                    return Err(Error::Format("imported IR function outside its compacted images".into()));
                };
                new_hashes.push(name_hash);
                new_hashes_bytes.extend_from_slice(&name_hash.to_le_bytes());
                encode_flat_row(&mut new_rows_bytes, name, declaration, binding, sig);
            }
        }
        let Some(signatures) = write_sidecar_parts(&self.path, "ir-signatures", &[prefix_sig, &new_packed])? else {
            return Ok(None);
        };
        drop(new_packed);
        let mut registered_ids = base.map_or_else(Vec::new, |b| b.registered_ids.to_vec());
        let rows_file = if rt.fns.changed_is_empty() {
            let Some(file) = write_sidecar_parts(&self.path, "ir-rows", &[prefix_rows, &new_rows_bytes])? else {
                return Ok(None);
            };
            file
        } else {
            let patched_prefix;
            (patched_prefix, registered_ids) = patch_rows(rt, prefix_rows, registered_ids)?;
            let Some(file) = write_sidecar_parts(&self.path, "ir-rows", &[&patched_prefix, &new_rows_bytes])? else {
                return Ok(None);
            };
            file
        };
        drop(new_rows_bytes);
        registered_ids.extend(added_registered_ids);
        let Some(hashes_file) = write_sidecar_parts(&self.path, "ir-hashes", &[prefix_hashes, &new_hashes_bytes])? else {
            return Ok(None);
        };
        let slots_file = {
            let (slots_bytes, slots_id_mask) = FunctionIndex::extended_bytes(
                base.map(|b| (b.slots, b.slots_id_mask)), prefix_fns, prefix_hashes, &new_hashes, &new_hashes_bytes,
            );
            let Some((hash, len)) = write_sidecar_parts(&self.path, "ir-slots", &[&slots_bytes])? else {
                return Ok(None);
            };
            (hash, len, slots_id_mask)
        };
        drop(new_hashes_bytes);
        drop(new_hashes);
        let modules: Vec<[u8; 32]> = im.modules().iter().map(|m| m.ir.fingerprint).collect();
        let dir = Directory {
            version: DIRECTORY_FORMAT_VERSION,
            modules,
            registrations_hash: self.registrations_hash,
            row_count: u32::try_from(n).expect("IR function count"),
            rows_file,
            hashes_file,
            slots_file,
            signatures,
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

/// `rows` with the bindings of the functions `rt` changed patched in, and `registered_ids`, sorted, with those whose
/// binding turned registered or not.
fn patch_rows<H: Host>(rt: &Rt<H>, rows: &[u8], mut registered_ids: Vec<u32>) -> Result<(Vec<u8>, Vec<u32>), Error> {
    let mut patched = rows.to_vec();
    let mut registered_dirty = false;
    for (id, f) in rt.fns.changed_iter() {
        if f.head.is_none() {
            return Err(Error::Format("imported IR function missing head".into()));
        }
        let (binding, is_registered) = encode_binding(&f.kind);
        let off = (id as usize) * FLAT_ROW_BYTES + 28;
        let old_binding = u32::from_le_bytes([patched[off], patched[off + 1], patched[off + 2], patched[off + 3]]);
        let was_registered = (old_binding & !BINDING_PAYLOAD_MASK) == BINDING_REGISTERED;
        patched[off..off + 4].copy_from_slice(&binding.to_le_bytes());
        if was_registered && !is_registered {
            if let Some(pos) = registered_ids.iter().position(|&r| r == id) {
                registered_ids.swap_remove(pos);
                registered_dirty = true;
            }
        } else if !was_registered && is_registered {
            registered_ids.push(id);
            registered_dirty = true;
        }
    }
    if registered_dirty {
        registered_ids.sort_unstable();
        registered_ids.dedup();
    }
    Ok((patched, registered_ids))
}

/// A content-addressed sidecar file `<prefix>-<hash>.bin` beside `dir_path`.
fn sidecar_path_beside(dir_path: &std::path::Path, prefix: &str, hash: &[u8; 32]) -> PathBuf {
    let name = hash.iter().map(|b| format!("{b:02x}")).collect::<String>();
    dir_path.with_file_name(format!("{prefix}-{name}.bin"))
}

fn write_sidecar_parts(dir_path: &std::path::Path, prefix: &str, parts: &[&[u8]]) -> Result<Option<([u8; 32], u64)>, Error> {
    let mut hasher = blake3::Hasher::new();
    let mut len = 0u64;
    for part in parts {
        hasher.update(part);
        len += part.len() as u64;
    }
    let hash = *hasher.finalize().as_bytes();
    let path = sidecar_path_beside(dir_path, prefix, &hash);
    if !path.exists() {
        let tmp = path.with_extension(format!("{}.tmp", std::process::id()));
        let write = || -> io::Result<()> {
            let mut file = std::fs::File::create(&tmp)?;
            for part in parts {
                if !part.is_empty() {
                    file.write_all(part)?;
                }
            }
            std::fs::rename(&tmp, &path)
        };
        match write() {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => {
                let _ = std::fs::remove_file(tmp);
                return Err(e.into());
            }
            Ok(()) => {}
        }
    }
    Ok(Some((hash, len)))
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

    #[test]
    fn extend_mapped_bytes_matches_from_hashes() {
        let hashes: Vec<u64> = (0u64..40).map(|i| FxBuildHasher.hash_one(i.wrapping_mul(0x9e37_79b9_7f4a_7c15))).collect();
        // Same capacity and id_mask: prefix 8 -> 8 (exact), 9, 10 (cap 16, id_mask 15).
        let base = FunctionIndex::from_hashes(&hashes[..8]);
        let base_bytes: &'static [u8] = Box::leak(base.as_le_bytes().into_boxed_slice());

        let (exact_bytes, exact_mask) = FunctionIndex::extend_mapped_bytes(base_bytes, base.id_mask, 8, &[]).unwrap();
        assert!(matches!(exact_bytes, std::borrow::Cow::Borrowed(_)));
        assert_eq!(&*exact_bytes, base_bytes);
        assert_eq!(exact_mask, base.id_mask);

        for total in [9usize, 10] {
            let expected = FunctionIndex::from_hashes(&hashes[..total]);
            let (got_bytes, got_mask) =
                FunctionIndex::extend_mapped_bytes(base_bytes, base.id_mask, 8, &hashes[8..total]).unwrap();
            assert_eq!(got_mask, expected.id_mask);
            assert_eq!(&*got_bytes, expected.as_le_bytes().as_slice());
        }

        // Crossing capacity boundary (11 -> cap 32) returns None; `from_hash_byte_parts` matches `from_hashes`.
        assert!(FunctionIndex::extend_mapped_bytes(base_bytes, base.id_mask, 8, &hashes[8..11]).is_none());
        let mut raw_hashes = Vec::with_capacity(hashes.len() * 8);
        for &h in &hashes {
            raw_hashes.extend_from_slice(&h.to_le_bytes());
        }
        let expected_full = FunctionIndex::from_hashes(&hashes);
        let (part_a, part_b) = raw_hashes.split_at(8 * 8);
        let got_full = FunctionIndex::from_hash_byte_parts(&[part_a, part_b]);
        assert_eq!(got_full.id_mask, expected_full.id_mask);
        assert_eq!(got_full.as_le_bytes(), expected_full.as_le_bytes());

        // A full (corrupt) prefix table returns None rather than looping forever.
        let full_bytes: &'static [u8] = Box::leak(vec![0xffu8; base_bytes.len()].into_boxed_slice());
        assert!(FunctionIndex::extend_mapped_bytes(full_bytes, base.id_mask, 8, &hashes[8..9]).is_none());
    }

    fn mk_test_fdecl(name: &str) -> Obj<crate::views::IrDecl> {
        use crate::view::{Array, Nat, Opt};
        use crate::views::{IrArg, IrDecl, IrDeclInfo, IrFnBody, IrParam, IrType, Name};
        let p = Obj::<IrParam>::new(Obj::<Nat>::small(0), true, Obj::<IrType>::object());
        let xs: Obj<Array<IrParam>> = Obj::array([p.erase()].into_iter()).downcast().unwrap();
        let body = Obj::<IrFnBody>::ret(Obj::<IrArg>::var(Obj::<Nat>::small(0)));
        let none: Obj<Opt<Name>> = Obj::scalar(0).downcast().unwrap();
        let info = Obj::<IrDeclInfo>::new(none, Obj::<Nat>::small(0), Obj::<Nat>::small(1));
        Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), xs, Obj::<IrType>::object(), body, info)
    }

    fn mk_test_extern(name: &str) -> Obj<crate::views::IrDecl> {
        mk_test_extern_sym(name, "c_bar")
    }

    fn mk_test_extern_sym(name: &str, sym: &str) -> Obj<crate::views::IrDecl> {
        use crate::view::{Array, List, Nat, Str};
        use crate::views::{IrDecl, IrParam, IrType, Name};
        let p = Obj::<IrParam>::new(Obj::<Nat>::small(0), true, Obj::<IrType>::object());
        let xs: Obj<Array<IrParam>> = Obj::array([p.erase()].into_iter()).downcast().unwrap();
        let entry = Obj::ctor(2, [Obj::<Name>::of_str("all").erase(), Obj::<Str>::string_of(sym).erase()], 0);
        let nil: Obj<List<Any>> = Obj::scalar(0).downcast().unwrap();
        let entries = Obj::<List<Any>>::cons(entry, nil);
        Obj::<IrDecl>::extern_(Obj::<Name>::of_str(name), xs, Obj::<IrType>::object(), entries)
    }

    fn compact_decls_to_region(path: &std::path::Path, base: usize, decls: Vec<Obj<crate::views::IrDecl>>) -> Region {
        let arr = Obj::array(decls.into_iter().map(Obj::erase));
        let mut compactor = crate::region::Compactor::new(base, Vec::new());
        let mut no_ext = |_: Ref<'_>| -> Result<Obj, String> { Err("unexpected external".into()) };
        compactor.save(path, arr.borrow(), &mut no_ext, None).unwrap();
        crate::region::read(path, &[]).unwrap()
    }

    fn add_region_decls<H: Host>(rt: &mut Rt<H>, r: Region) {
        let arr = r.root();
        for i in 0..arr.array_size() {
            let d = arr.array_get(i).downcast::<crate::views::IrDecl>().unwrap();
            let _ = rt.add_ir_decl_checked(d);
        }
    }

    fn read_dir_record(path: &std::path::Path) -> Directory {
        let data = std::fs::read(path).unwrap();
        let (_, payload) = data.split_at(64);
        bincode::deserialize(payload).unwrap()
    }

    #[test]
    fn prefix_extension_patches_bindings_and_matches_fresh_save() {
        fn dummy_over(_: &mut Rt<NoHost>, _: &[u64]) -> crate::interp::R<u64> { Ok(1) }

        let dir = std::env::temp_dir().join(format!("leap-rt-prefix-parity-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();

        let reg_a = compact_decls_to_region(
            &dir.join("mod_a.ir"),
            0x2000_0000,
            vec![
                mk_test_fdecl("Test.Foo"),
                mk_test_extern("Test.Bar"),
                mk_test_fdecl("Test.Baz._redArg"),
            ],
        );
        let reg_b = compact_decls_to_region(
            &dir.join("mod_b.ir"),
            0x2100_0000,
            vec![
                mk_test_fdecl("Test.BarImpl"),
                mk_test_fdecl("Test.Baz"),
            ],
        );
        let olean_a = *blake3::hash(b"olean-a").as_bytes();
        let olean_b = *blake3::hash(b"olean-b").as_bytes();

        // 1. Save prefix `[ModA]` into `root/prefix/`.
        let root = dir.join("startup");
        let prefix_dir = root.join("prefix");
        std::fs::create_dir_all(&prefix_dir).unwrap();
        let mut im_a = Images::from_test_ir_regions(&[("ModA", reg_a, olean_a)]);
        im_a.registration_cache = Some((prefix_dir.join("ir-functions.bin"), blake3::hash(b"id-a")));
        im_a.startup_search_dirs = vec![root.clone()];
        let mut rt_a = Rt::new(NoHost);
        rt_a.over("Test.Baz", dummy_over, crate::interp::Own::Borrow);
        let cache_a = Cache::new(&rt_a, &im_a, &[false]).unwrap();
        add_region_decls(&mut rt_a, reg_a);
        rt_a.link_reduced();
        assert!(cache_a.save_and_map(&mut rt_a, &im_a, None, Vec::new()).unwrap());

        // 2. Extend prefix `[ModA]` -> `[ModA, ModB]`, mutating prefix `Test.Bar` (export -> Alias)
        //    and prefix `Test.Baz._redArg` (link_reduced -> Expand).
        let ext_dir = dir.join("ext");
        std::fs::create_dir_all(&ext_dir).unwrap();
        let mut im_ext = Images::from_test_ir_regions(&[("ModA", reg_a, olean_a), ("ModB", reg_b, olean_b)]);
        im_ext.registration_cache = Some((ext_dir.join("ir-functions.bin"), blake3::hash(b"id-ab")));
        im_ext.startup_search_dirs = vec![root.clone()];
        let mut rt_ext = Rt::new(NoHost);
        rt_ext.over("Test.Baz", dummy_over, crate::interp::Own::Borrow);
        let cache_ext = Cache::new(&rt_ext, &im_ext, &[false, false]).unwrap();
        let prefix = cache_ext.restore_prefix(&mut rt_ext, &im_ext).unwrap().expect("prefix restored");
        assert_eq!(prefix.modules, 1);
        assert_eq!(prefix.fns, 3);
        add_region_decls(&mut rt_ext, reg_b);
        rt_ext.link_reduced();
        let bar_id = rt_ext.find_str("Test.Bar").unwrap();
        let bar_impl_id = rt_ext.find_str("Test.BarImpl").unwrap();
        rt_ext.export(bar_id, bar_impl_id);
        let exports = vec![("c_bar".to_string(), bar_impl_id)];
        assert!(cache_ext.save_and_map(&mut rt_ext, &im_ext, Some(&prefix), exports.clone()).unwrap());
        rt_ext.fns.finish_imports();

        // 3. Build `[ModA, ModB]` fresh with NO prefix.
        let fresh_dir = dir.join("fresh");
        std::fs::create_dir_all(&fresh_dir).unwrap();
        let mut im_fresh = Images::from_test_ir_regions(&[("ModA", reg_a, olean_a), ("ModB", reg_b, olean_b)]);
        im_fresh.registration_cache = Some((fresh_dir.join("ir-functions.bin"), blake3::hash(b"id-ab")));
        let mut rt_fresh = Rt::new(NoHost);
        rt_fresh.over("Test.Baz", dummy_over, crate::interp::Own::Borrow);
        let cache_fresh = Cache::new(&rt_fresh, &im_fresh, &[false, false]).unwrap();
        add_region_decls(&mut rt_fresh, reg_a);
        add_region_decls(&mut rt_fresh, reg_b);
        rt_fresh.link_reduced();
        rt_fresh.export(bar_id, bar_impl_id);
        assert!(cache_fresh.save_and_map(&mut rt_fresh, &im_fresh, None, exports).unwrap());
        rt_fresh.fns.finish_imports();

        // 4. Verify sidecar content hashes, bytes, and directory metadata match identically.
        let d_ext = read_dir_record(&ext_dir.join("ir-functions.bin"));
        let d_fresh = read_dir_record(&fresh_dir.join("ir-functions.bin"));
        assert_eq!(d_ext.row_count, d_fresh.row_count);
        assert_eq!(d_ext.rows_file, d_fresh.rows_file);
        assert_eq!(d_ext.hashes_file, d_fresh.hashes_file);
        assert_eq!(d_ext.slots_file, d_fresh.slots_file);
        assert_eq!(d_ext.signatures, d_fresh.signatures);
        assert_eq!(d_ext.registered_ids, d_fresh.registered_ids);
        assert_eq!(d_ext.reduced, d_fresh.reduced);
        assert_eq!(d_ext.exported, d_fresh.exported);

        // 5. Verify restored bindings from the prefix-extended directory.
        let mut rt_check = Rt::new(NoHost);
        rt_check.over("Test.Baz", dummy_over, crate::interp::Own::Borrow);
        let cache_check = Cache::new(&rt_check, &im_ext, &[false, false]).unwrap();
        assert!(cache_check.restore(&mut rt_check, &im_ext).unwrap());
        let baz_id = rt_check.find_str("Test.Baz").unwrap();
        let baz_red_id = rt_check.find_str("Test.Baz._redArg").unwrap();
        assert!(matches!(rt_check.fns[rt_check.find_str("Test.Foo").unwrap() as usize].kind, Kind::Ir));
        assert!(matches!(rt_check.fns[bar_id as usize].kind, Kind::Alias(id) if id == bar_impl_id));
        assert!(matches!(rt_check.fns[baz_red_id as usize].kind, Kind::Expand(id) if id == baz_id));
        assert!(rt_check.fns[baz_id as usize].kind.is_prim());

        // 6. Verify unchanged fast path (`Cow::Borrowed` sidecars and borrowed slots) when extending
        //    by a module that adds no functions and changes no bindings.
        let reg_empty = compact_decls_to_region(&dir.join("mod_empty.ir"), 0x2200_0000, Vec::new());
        let olean_empty = *blake3::hash(b"olean-empty").as_bytes();
        let borrowed_dir = dir.join("borrowed");
        std::fs::create_dir_all(&borrowed_dir).unwrap();
        let mut im_borrowed = Images::from_test_ir_regions(&[("ModA", reg_a, olean_a), ("ModEmpty", reg_empty, olean_empty)]);
        im_borrowed.registration_cache = Some((borrowed_dir.join("ir-functions.bin"), blake3::hash(b"id-a-empty")));
        im_borrowed.startup_search_dirs = vec![root.clone()];
        let mut rt_borrowed = Rt::new(NoHost);
        rt_borrowed.over("Test.Baz", dummy_over, crate::interp::Own::Borrow);
        let cache_borrowed = Cache::new(&rt_borrowed, &im_borrowed, &[false, false]).unwrap();
        let prefix_borrowed = cache_borrowed.restore_prefix(&mut rt_borrowed, &im_borrowed).unwrap().expect("prefix restored");
        add_region_decls(&mut rt_borrowed, reg_empty);
        rt_borrowed.link_reduced();
        assert!(rt_borrowed.fns.changed_is_empty());
        assert!(rt_borrowed.fns.added_slice().is_empty());
        assert!(cache_borrowed.save_and_map(&mut rt_borrowed, &im_borrowed, Some(&prefix_borrowed), Vec::new()).unwrap());
        let d_prefix = read_dir_record(&prefix_dir.join("ir-functions.bin"));
        let d_borrowed = read_dir_record(&borrowed_dir.join("ir-functions.bin"));
        assert_eq!(d_borrowed.row_count, d_prefix.row_count);
        assert_eq!(d_borrowed.rows_file, d_prefix.rows_file);
        assert_eq!(d_borrowed.hashes_file, d_prefix.hashes_file);
        assert_eq!(d_borrowed.slots_file, d_prefix.slots_file);
        assert_eq!(d_borrowed.signatures, d_prefix.signatures);
        assert_eq!(d_borrowed.registered_ids, d_prefix.registered_ids);

        // 7. Verify `!mapped` fallback when target directory is missing during `save_and_map`.
        let vanished_dir = dir.join("vanished");
        let mut im_fallback = Images::from_test_ir_regions(&[("ModA", reg_a, olean_a), ("ModB", reg_b, olean_b)]);
        im_fallback.registration_cache = Some((vanished_dir.join("ir-functions.bin"), blake3::hash(b"id-ab")));
        im_fallback.startup_search_dirs = vec![root.clone()];
        let mut rt_fb = Rt::new(NoHost);
        rt_fb.over("Test.Baz", dummy_over, crate::interp::Own::Borrow);
        let cache_fb = Cache::new(&rt_fb, &im_fallback, &[false, false]).unwrap();
        let prefix_fb = cache_fb.restore_prefix(&mut rt_fb, &im_fallback).unwrap().expect("prefix restored");
        add_region_decls(&mut rt_fb, reg_b);
        rt_fb.link_reduced();
        rt_fb.export(bar_id, bar_impl_id);
        assert!(!cache_fb.save_and_map(&mut rt_fb, &im_fallback, Some(&prefix_fb), Vec::new()).unwrap());
        rt_fb.fns.finish_imports();
        rt_fb.compact_imported_index();
        assert_eq!(rt_fb.fns.imported_len(), 5);
        assert!(matches!(rt_fb.fns[bar_id as usize].kind, Kind::Alias(id) if id == bar_impl_id));
        assert!(matches!(rt_fb.fns[baz_red_id as usize].kind, Kind::Expand(id) if id == baz_id));
        assert_eq!(rt_fb.find_str("Test.BarImpl"), Some(bar_impl_id));

        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A module's image whose `ModuleData` holds the IR declarations `decls` and the `exportAttr`, `builtinInitAttr`
    /// and `regularInitAttr` entries `(declaration, value)` (an initializer `None` is the anonymous name).
    struct Fixture<'a> {
        decls: Vec<Obj<crate::views::IrDecl>>,
        exports: &'a [(&'a str, &'a str)],
        builtin_inits: &'a [(&'a str, Option<&'a str>)],
        regular_inits: &'a [(&'a str, Option<&'a str>)],
    }

    fn module_image(path: &std::path::Path, base: usize, f: Fixture<'_>) -> Region {
        use crate::views::Name;
        let pair = |a: Obj, b: Obj| Obj::ctor(0, [a, b], 0);
        let name = |n: &str| Obj::<Name>::of_str(n).erase();
        let inits = |es: &[(&str, Option<&str>)]| {
            Obj::array(es.iter().map(|&(d, i)| pair(name(d), i.map_or_else(|| Obj::scalar(0), name))).collect::<Vec<_>>().into_iter())
        };
        let entries = [
            ("Lean.IR.declMapExt", Obj::array(f.decls.into_iter().map(Obj::erase))),
            ("Lean.exportAttr", Obj::array(f.exports.iter().map(|&(d, sym)| pair(name(d), name(sym))).collect::<Vec<_>>().into_iter())),
            ("Lean.builtinInitAttr", inits(f.builtin_inits)),
            ("Lean.regularInitAttr", inits(f.regular_inits)),
        ];
        let entries = Obj::array(entries.into_iter().map(|(ext, es)| pair(name(ext), es)));
        let empty = || Obj::array(std::iter::empty());
        let root = Obj::ctor(0, [empty(), empty(), empty(), empty(), entries], 0);
        let mut compactor = crate::region::Compactor::new(base, Vec::new());
        let mut no_ext = |_: Ref<'_>| -> Result<Obj, String> { Err("unexpected external".into()) };
        compactor.save(path, root.borrow(), &mut no_ext, None).unwrap();
        crate::region::read(path, &[]).unwrap()
    }

    fn dummy_prim(_: &mut Rt<NoHost>, _: &[u64]) -> crate::interp::R<u64> { Ok(1) }

    static TYPED_OK: crate::typed::Sig = crate::typed::Sig { params: &[crate::typed::Pass::Borrowed], result: crate::typed::Pass::Owned };
    static TYPED_BAD: crate::typed::Sig = crate::typed::Sig { params: &[crate::typed::Pass::Owned], result: crate::typed::Pass::Owned };

    fn fixture_setup(rt: &mut Rt<NoHost>) {
        rt.over("Test.Baz", dummy_prim, crate::interp::Own::Borrow);
        rt.over("Test.Qux", dummy_prim, crate::interp::Own::Borrow);
        rt.over("Test.HostExt", dummy_prim, crate::interp::Own::Borrow);
        // A runtime primitive on an `fdecl` leaves it IR; on an `extern` it is the function.
        rt.prim("Test.PrimFdecl", dummy_prim, crate::interp::Own::Borrow);
        rt.prim("Test.PrimExt", dummy_prim, crate::interp::Own::Decl);
        rt.prim("Test.Typed", dummy_prim, crate::interp::Own::Typed(&TYPED_OK));
    }

    /// Three modules: `ModA` (a prefix), `ModB` and `ModC`, covering duplicates, `_redArg` variants of replaced
    /// functions, old and new `@[export]` symbols and initializers of both kinds.
    fn fixture_regions(dir: &std::path::Path, base: usize, conflicting_export: bool) -> [Region; 3] {
        let a = module_image(&dir.join("a.ir"), base, Fixture {
            decls: vec![
                mk_test_fdecl("Test.Foo"),
                mk_test_extern_sym("Test.Bar", "c_bar"),
                mk_test_fdecl("Test.Baz._redArg"),
                mk_test_fdecl("Test.OldImpl"),
                mk_test_extern_sym("Test.UsesOld", "c_old"),
                mk_test_fdecl("Test.PrimFdecl"),
                mk_test_extern_sym("Test.PrimExt", "c_prim"),
                mk_test_extern_sym("Test.Typed", "c_typed"),
                mk_test_fdecl("Test.initA"),
                mk_test_fdecl("Test.initA.init"),
                mk_test_fdecl("Test.regA"),
                mk_test_fdecl("Test.regA.init"),
            ],
            exports: &[("Test.OldImpl", "c_old")],
            builtin_inits: &[("Test.initA", Some("Test.initA.init"))],
            regular_inits: &[("Test.regA", Some("Test.regA.init"))],
        });
        let b_exports: &[(&str, &str)] = if conflicting_export {
            &[("Test.BarImpl", "c_bar"), ("Test.NewImpl", "c_old")]
        } else {
            &[("Test.BarImpl", "c_bar"), ("Test.NewImpl", "c_new")]
        };
        let b = module_image(&dir.join("b.ir"), base + 0x100_0000, Fixture {
            decls: vec![
                mk_test_fdecl("Test.BarImpl"),
                mk_test_fdecl("Test.Baz"),
                mk_test_fdecl("Test.Foo"),
                mk_test_fdecl("Test.NewImpl"),
                mk_test_extern_sym("Test.NewExt", "c_old"),
                mk_test_extern_sym("Test.UsesNew", "c_new"),
                mk_test_extern_sym("Test.HostExt", "c_new"),
                mk_test_fdecl("Test.Qux"),
                mk_test_fdecl("Test.Qux._redArg"),
                mk_test_fdecl("Test.initB"),
                mk_test_fdecl("Test.regB"),
                mk_test_fdecl("Test.regB.init"),
            ],
            exports: b_exports,
            builtin_inits: &[("Test.initB", None)],
            regular_inits: &[("Test.regB", Some("Test.regB.init"))],
        });
        let c = module_image(&dir.join("c.ir"), base + 0x200_0000, Fixture {
            decls: vec![mk_test_fdecl("Test.Foo"), mk_test_fdecl("Test.Marked"), mk_test_extern_sym("Test.Bar", "c_bar"), mk_test_fdecl("Test.initC")],
            exports: &[],
            builtin_inits: &[("Test.initC", None)],
            regular_inits: &[],
        });
        [a, b, c]
    }

    fn fixture_images(regions: &[Region], cache: &std::path::Path, search: &[PathBuf]) -> Images {
        let specs: Vec<(String, Region, [u8; 32])> = regions.iter().enumerate()
            .map(|(i, &r)| (format!("Mod{i}"), r, *blake3::hash(format!("olean-{i}").as_bytes()).as_bytes())).collect();
        let specs: Vec<(&str, Region, [u8; 32])> = specs.iter().map(|(n, r, f)| (n.as_str(), *r, *f)).collect();
        let mut im = Images::from_test_ir_regions(&specs);
        std::fs::create_dir_all(cache).unwrap();
        im.registration_cache = Some((cache.join("ir-functions.bin"), blake3::hash(format!("id-{}", regions.len()).as_bytes())));
        im.startup_search_dirs = search.to_vec();
        im
    }

    /// Link `im`'s imports as `load` does, through the private directory (`fast`) or a function each.
    fn link_as(im: &Images, first: &[bool], fast: bool) -> (Rt<NoHost>, Cache, Option<PrefixRestore>, super::super::Linked) {
        let mut rt = Rt::new(NoHost);
        crate::prims::register(&mut rt);
        fixture_setup(&mut rt);
        let cache = Cache::new(&rt, im, first).unwrap();
        assert!(!cache.restore(&mut rt, im).unwrap());
        let prefix = cache.restore_prefix(&mut rt, im).unwrap();
        assert!(rt.links_directory_privately());
        let linked = super::super::link(&mut rt, im, first, fast.then_some(&cache), prefix.as_ref()).unwrap();
        assert_eq!(linked.private.is_some(), fast);
        (rt, cache, prefix, linked)
    }

    fn load_as(im: &Images, first: &[bool], fast: bool) -> Rt<NoHost> {
        let (mut rt, cache, prefix, linked) = link_as(im, first, fast);
        super::super::publish(&mut rt, im, Some(&cache), prefix.as_ref(), linked).unwrap();
        rt
    }

    /// Each function's name, binding, whether the host replaces it and whether it has a declaration.
    fn functions(rt: &Rt<NoHost>) -> Vec<(String, u32, bool, bool)> {
        (0..rt.fns.len()).map(|id| {
            let f = &rt.fns[id];
            (f.name().to_string(), encode_binding(&f.kind).0, f.host, f.head.is_some())
        }).collect()
    }

    fn startup_state(rt: &Rt<NoHost>) -> impl PartialEq + std::fmt::Debug + use<> {
        let sorted = |m: &FxHashMap<u32, u32>| { let mut v: Vec<_> = m.iter().map(|(&a, &b)| (a, b)).collect(); v.sort_unstable(); v };
        let mut exports: Vec<_> = rt.export_symbols.iter().map(|(s, &id)| (s.clone(), id)).collect();
        exports.sort_unstable();
        (functions(rt), sorted(&rt.inits), rt.init_order.clone(), rt.init_origins.clone(), sorted(&rt.reduced_original),
            sorted(&rt.exported_original), exports, rt.ir_dup_collisions.clone(), rt.extern_links.clone())
    }

    fn directory_files(cache: &std::path::Path) -> Vec<(String, Vec<u8>)> {
        let d = read_dir_record(&cache.join("ir-functions.bin"));
        let mut files = vec![("ir-functions.bin".to_string(), std::fs::read(cache.join("ir-functions.bin")).unwrap())];
        for (prefix, hash) in [("ir-rows", d.rows_file.0), ("ir-hashes", d.hashes_file.0), ("ir-slots", d.slots_file.0), ("ir-signatures", d.signatures.0)] {
            let path = sidecar_path_beside(&cache.join("ir-functions.bin"), prefix, &hash);
            files.push((path.file_name().unwrap().to_string_lossy().into_owned(), std::fs::read(path).unwrap()));
        }
        files
    }

    /// From the same starting point (none, a restored prefix, marked modules), the private directory publishes the
    /// same bytes as linking a function per declaration, and leaves the same runtime.
    #[test]
    fn private_directory_matches_eager_link() {
        let dir = std::env::temp_dir().join(format!("leap-rt-private-oracle-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for conflicting in [false, true] {
            let sub = dir.join(format!("c{}", conflicting as u8));
            std::fs::create_dir_all(&sub).unwrap();
            let base = if conflicting { 0x3800_0000 } else { 0x3000_0000 };
            let regions = fixture_regions(&sub, base, conflicting);
            let root = sub.join("startup");
            // The prefix `[ModA]`, through the private directory.
            let im_a = fixture_images(&regions[..1], &root.join("a"), &[]);
            let rt_a = load_as(&im_a, &[false], true);
            drop(rt_a);
            let cases: [(&str, &[bool], &[PathBuf]); 3] = [
                ("cold", &[false, false, false], &[]),
                ("prefix", &[false, false, false], std::slice::from_ref(&root)),
                ("marked", &[false, false, true], std::slice::from_ref(&root)),
            ];
            for (case, first, search) in cases {
                let mut published = Vec::new();
                let mut states = Vec::new();
                for fast in [false, true] {
                    let cache = sub.join(format!("{case}-{}", if fast { "fast" } else { "eager" }));
                    let im = fixture_images(&regions, &cache, search);
                    let (mut rt, c, prefix, linked) = link_as(&im, first, fast);
                    assert_eq!(prefix.is_some(), case == "prefix", "{case}");
                    super::super::publish(&mut rt, &im, Some(&c), prefix.as_ref(), linked).unwrap();
                    published.push(directory_files(&cache));
                    states.push(startup_state(&rt));
                    // Restoring the published directory gives the same runtime.
                    let mut restored = Rt::new(NoHost);
                    crate::prims::register(&mut restored);
                    fixture_setup(&mut restored);
                    let c = Cache::new(&restored, &im, first).unwrap();
                    assert!(c.restore(&mut restored, &im).unwrap());
                    restored.fns.finish_imports();
                    assert_eq!(startup_state(&restored), startup_state(&rt), "{case}");
                }
                assert_eq!(published[0], published[1], "{case}: published directories differ");
                assert_eq!(states[0], states[1], "{case}: runtimes differ");
            }
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// The private directory links the same functions whether a prefix directory is restored or not.
    #[test]
    fn private_directory_cold_matches_prefix_extension() {
        let dir = std::env::temp_dir().join(format!("leap-rt-private-cold-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let regions = fixture_regions(&dir, 0x4000_0000, false);
        let root = dir.join("startup");
        drop(load_as(&fixture_images(&regions[..1], &root.join("a"), &[]), &[false], true));
        let im_cold = fixture_images(&regions, &dir.join("cold"), &[]);
        let im_ext = fixture_images(&regions, &dir.join("ext"), std::slice::from_ref(&root));
        let (mut rt_ext, c, prefix, linked) = link_as(&im_ext, &[false; 3], true);
        assert!(prefix.as_ref().is_some_and(|p| p.modules == 1));
        super::super::publish(&mut rt_ext, &im_ext, Some(&c), prefix.as_ref(), linked).unwrap();
        let rt_cold = load_as(&im_cold, &[false; 3], true);
        assert_eq!(startup_state(&rt_cold), startup_state(&rt_ext));
        let (d_cold, d_ext) = (read_dir_record(&dir.join("cold/ir-functions.bin")), read_dir_record(&dir.join("ext/ir-functions.bin")));
        assert_eq!((d_cold.rows_file, d_cold.hashes_file, d_cold.slots_file, d_cold.signatures),
            (d_ext.rows_file, d_ext.hashes_file, d_ext.slots_file, d_ext.signatures));
        assert_eq!(d_cold.registered_ids, d_ext.registered_ids);

        // What the fixture links: duplicates go to their first declaration, `_redArg` variants of replaced functions
        // expand to them, externs alias their `@[export]` implementations (an earlier module's too), and the
        // initializers keep the builtin ones first.
        let rt = rt_cold;
        let id = |n: &str| rt.find_str(n).unwrap_or_else(|| panic!("{n}"));
        let kind = |n: &str| &rt.fns[id(n) as usize].kind;
        assert!(matches!(kind("Test.Bar"), Kind::Alias(i) if *i == id("Test.BarImpl")));
        assert!(matches!(kind("Test.UsesOld"), Kind::Alias(i) if *i == id("Test.OldImpl")));
        assert!(matches!(kind("Test.UsesNew"), Kind::Alias(i) if *i == id("Test.NewImpl")));
        assert!(matches!(kind("Test.Baz._redArg"), Kind::Expand(i) if *i == id("Test.Baz")));
        assert!(matches!(kind("Test.Qux._redArg"), Kind::Expand(i) if *i == id("Test.Qux")));
        assert!(matches!(kind("Test.PrimFdecl"), Kind::Ir));
        assert!(kind("Test.PrimExt").is_prim() && kind("Test.Typed").is_prim() && kind("Test.HostExt").is_prim());
        assert!(rt.fns[id("Test.HostExt") as usize].host);
        assert_eq!(rt.exported_original.get(&id("Test.HostExt")), Some(&id("Test.NewImpl")));
        assert_eq!(rt.reduced_original.get(&id("Test.Baz")), Some(&id("Test.Baz._redArg")));
        assert_eq!(rt.init_order, vec![id("Test.initA"), id("Test.initB"), id("Test.initC"), id("Test.regA"), id("Test.regB")]);
        assert_eq!(rt.ir_dup_collisions, vec![(0, 1), (0, 2)]);
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// When a pruning process removes the cache directory before the private directory is published, the runtime
    /// keeps the private one with every binding linking made, and so does a runtime sharing its imports.
    #[test]
    fn private_directory_survives_pruning() {
        let dir = std::env::temp_dir().join(format!("leap-rt-private-pruned-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let regions = fixture_regions(&dir, 0x4800_0000, false);
        let cache = dir.join("pruned");
        let im = fixture_images(&regions, &cache, &[]);
        let expected = startup_state(&load_as(&fixture_images(&regions, &dir.join("kept"), &[]), &[false; 3], false));
        let (mut rt, c, prefix, linked) = link_as(&im, &[false; 3], true);
        assert!(!cache.join("ir-functions.bin").exists(), "linking publishes no function table");
        std::fs::remove_dir_all(&cache).unwrap();
        super::super::publish(&mut rt, &im, Some(&c), prefix.as_ref(), linked).unwrap();
        assert!(!cache.join("ir-functions.bin").exists());
        rt.release_directory_pages();
        assert_eq!(startup_state(&rt), expected);
        let (shared, _) = super::super::load_shared(NoHost, im.clone(), rt.shared_imports(), fixture_setup);
        let id = |n: &str| shared.find_str(n).unwrap();
        assert!(matches!(shared.fns[id("Test.Bar") as usize].kind, Kind::Alias(i) if i == id("Test.BarImpl")));
        assert!(matches!(shared.fns[id("Test.Qux._redArg") as usize].kind, Kind::Expand(i) if i == id("Test.Qux")));
        assert_eq!(functions(&shared), functions(&rt));
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// A typed primitive whose signature disagrees with its declaration fails the load before anything is published.
    #[test]
    fn private_directory_refuses_typed_signature_mismatch() {
        let dir = std::env::temp_dir().join(format!("leap-rt-private-typed-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let regions = fixture_regions(&dir, 0x5000_0000, false);
        let cache = dir.join("typed");
        let im = fixture_images(&regions, &cache, &[]);
        let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            super::super::load(NoHost, im.clone(), &[], fixture_setup_typed_bad)
        }));
        let message = failed.err().and_then(|e| e.downcast::<String>().ok()).expect("a refused load");
        assert!(message.contains("primitive Test.Typed:"), "{message}");
        assert!(std::fs::read_dir(&cache).unwrap().next().is_none(), "published before refusing");
        let _ = std::fs::remove_dir_all(&dir);
    }

    fn fixture_setup_typed_bad(rt: &mut Rt<NoHost>) {
        rt.prim("Test.Typed", dummy_prim, crate::interp::Own::Typed(&TYPED_BAD));
    }

    /// `load` links a miss privately and restores what it published.
    #[test]
    fn load_publishes_private_directory_and_restores_it() {
        let dir = std::env::temp_dir().join(format!("leap-rt-private-load-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let regions = fixture_regions(&dir, 0x5800_0000, false);
        let im = fixture_images(&regions, &dir.join("load"), &[]);
        let (miss, _) = super::super::load(NoHost, im.clone(), &[], fixture_setup).unwrap();
        assert!(dir.join("load/ir-functions.bin").exists());
        let (hit, _) = super::super::load(NoHost, im.clone(), &[], fixture_setup).unwrap();
        assert_eq!(startup_state(&miss), startup_state(&hit));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
