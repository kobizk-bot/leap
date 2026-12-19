use crate::declaration::{MutualDefinition, Safety, Signature};
use crate::ingest::{Exact, ExprRecord, Index, LevelRecord, NamePart, Record, exactly, index};
use crate::json::Value;
use crate::nbe::Store;
use crate::node_memo::NodeMemo;
use crate::{check::Result, env::*, term::*};
use num_bigint::BigUint;
use rustc_hash::{FxHashMap, FxHashSet};
use std::io::Read;
use std::num::NonZeroUsize;

/// Exporters normally number records consecutively from zero, and almost every
/// export index maps to the identical internal handle. Keep that identity
/// prefix implicitly, any non-identity dense suffix in `dense`, and arbitrary
/// sparse/unbounded keys in `sparse`. No input index controls an allocation.
#[derive(Default)]
struct IndexMap {
    identity: usize,
    dense: Vec<u32>,
    sparse: FxHashMap<Index, u32>,
    undo: Option<IndexUndo>,
}
#[derive(Default)]
struct IndexUndo {
    dense: usize,
    replacements: Vec<(usize, u32)>,
    sparse: Vec<(Index, Option<u32>)>,
    checkpoints: Vec<(usize, usize, usize)>,
}
impl IndexMap {
    #[inline(always)]
    fn len(&self) -> usize {
        self.identity + self.dense.len()
    }
    #[cold]
    fn materialize_identity(&mut self) {
        if self.identity == 0 {
            return;
        }
        let mut dense = Vec::with_capacity(self.identity + self.dense.len());
        let mut i = 0usize;
        while i < self.identity {
            dense.push(i as u32);
            i += 1;
        }
        dense.extend_from_slice(&self.dense);
        self.dense = dense;
        self.identity = 0;
    }
    fn get(&self, index: &Index) -> Option<u32> {
        if let Index::Small(n) = index
            && let Ok(n) = usize::try_from(*n)
        {
            if n < self.identity {
                return Some(n as u32);
            }
            if let Some(&value) = self.dense.get(n - self.identity) {
                return Some(value);
            }
        }
        self.sparse.get(index).copied()
    }
    fn contains_key(&self, index: &Index) -> bool {
        self.get(index).is_some()
    }
    #[inline(always)]
    fn push_fresh(&mut self, value: u32) {
        if self.dense.is_empty() && value as usize == self.identity {
            self.identity += 1;
        } else {
            self.dense.push(value);
        }
    }
    fn insert(&mut self, index: Index, value: u32) {
        if let Index::Small(n) = &index
            && let Ok(n) = usize::try_from(*n)
        {
            let len = self.len();
            if n < len {
                if n < self.identity {
                    if value as usize == n {
                        return;
                    }
                    self.materialize_identity();
                }
                let off = n - self.identity;
                if let Some(undo) = &mut self.undo {
                    if n < undo.dense { undo.replacements.push((n, self.dense[off])); }
                }
                self.dense[off] = value;
                return;
            }
            if n == len {
                let old = self.sparse.remove(&index);
                if let Some(undo) = &mut self.undo {
                    if old.is_some() { undo.sparse.push((index, old)); }
                }
                self.push_fresh(value);
                return;
            }
        }
        let undo_key = self.undo.as_ref().map(|_| index.clone());
        let old = self.sparse.insert(index, value);
        if let Some(key) = undo_key {
            self.undo.as_mut().unwrap().sparse.push((key, old));
        }
    }
    fn begin(&mut self) {
        let len = self.len();
        if let Some(undo) = &mut self.undo {
            undo.checkpoints.push((undo.dense, undo.replacements.len(), undo.sparse.len()));
            undo.dense = len;
        } else {
            self.undo = Some(IndexUndo { dense: len, ..IndexUndo::default() });
        }
    }
    fn commit(&mut self) {
        let undo = self.undo.as_mut().expect("missing index checkpoint");
        if let Some((dense, _, _)) = undo.checkpoints.pop() {
            undo.dense = dense;
        } else {
            self.undo = None;
        }
    }
    fn rollback(&mut self) {
        let undo = self.undo.as_mut().expect("missing index checkpoint");
        let dense = undo.dense;
        let checkpoint = undo.checkpoints.pop();
        let (parent_dense, replacements, sparse) = checkpoint.unwrap_or((0, 0, 0));
        while undo.replacements.len() > replacements {
            let (n, value) = undo.replacements.pop().unwrap();
            self.dense[n - self.identity] = value;
        }
        if dense <= self.identity {
            self.dense.clear();
            self.identity = dense;
        } else {
            self.dense.truncate(dense - self.identity);
        }
        while undo.sparse.len() > sparse {
            let (key, old) = undo.sparse.pop().unwrap();
            match old {
                Some(value) => { self.sparse.insert(key, value); }
                None => { self.sparse.remove(&key); }
            }
        }
        if checkpoint.is_some() {
            undo.dense = parent_dense;
        } else {
            self.undo = None;
        }
    }
}
impl IndexMap {
    /// The value of an index numbered in the dense prefix.
    #[inline(always)]
    fn next(&self, n: u64) -> Option<u32> {
        let n = usize::try_from(n).ok()?;
        if n < self.identity {
            Some(n as u32)
        } else {
            self.dense.get(n - self.identity).copied()
        }
    }
    /// Whether `n` is the next index of the dense prefix and no other index
    /// is mapped.
    #[inline(always)]
    fn fresh(&self, n: u64) -> Option<()> {
        (self.sparse.is_empty() && usize::try_from(n).ok()? == self.len()).then_some(())
    }
}
impl FromIterator<(Index, u32)> for IndexMap {
    fn from_iter<T: IntoIterator<Item = (Index, u32)>>(values: T) -> Self {
        let mut result = Self::default();
        for (index, value) in values {
            result.insert(index, value);
        }
        result
    }
}
pub(crate) fn has_duplicates(names: &[Name]) -> bool {
    if names.len() <= 1 {
        return false;
    }
    if names.len() <= 16 {
        let mut i = 0;
        while i + 1 < names.len() {
            let n = names[i];
            let mut j = i + 1;
            while j < names.len() {
                if names[j] == n {
                    return true;
                }
                j += 1;
            }
            i += 1;
        }
        return false;
    }
    let mut seen = FxHashSet::default();
    for &n in names {
        if !seen.insert(n) {
            return true;
        }
    }
    false
}

/// Check the initial record: format metadata and nothing else.
fn metadata(record: Record) -> Result<()> {
    let Record::Other(v) = record else {
        return Err("initial record must contain only metadata".into());
    };
    if !v.is_object() || v.len() != 1 {
        return Err("initial record must contain only metadata".into());
    }
    let version = v
        .field("meta")?
        .field("format")?
        .field("version")?
        .as_str()?;
    let version = version.as_bytes();
    if !(version.len() > 4
        && version.starts_with(b"3.1.")
        && version[4..].iter().all(u8::is_ascii_digit))
    {
        return Err("unsupported export format".into());
    }
    Ok(())
}

/// The kinds of declaration records besides inductives and quotients.
/// The module registry and ownership of a frozen base: its sealed module sequences, shared with every input thawed
/// from it, and its maps.
pub(crate) struct FrozenViews(views::ModuleViews);

#[derive(Clone, Copy, PartialEq)]
enum Constant {
    Axiom,
    Definition,
    Opaque,
    Theorem,
}

/// The module namespace of a declaration identity.
#[derive(Clone, Copy, Eq, PartialEq)]
#[cfg_attr(test, derive(Debug))]
pub(crate) enum ModuleIdentity<'a> {
    Native(&'a str),
    Local(u32),
}

/// A declaration's position in its original module, independent of replay handles.
#[derive(Clone, Copy, Eq, PartialEq)]
#[cfg_attr(test, derive(Debug))]
pub(crate) struct DeclarationIdentity<'a> {
    pub module: ModuleIdentity<'a>,
    pub row: u32,
}

/// Marker in `reorder_jobs` for an upper bound on job indices.
const CHECKED_UNOWNED: u32 = u32::MAX - 2;

/// Transient per-expression scratch tables used during monotonic one-shot import
/// and dropped before checking workers spawn.
#[derive(Default)]
struct StreamMemo {
    /// Flat per-expression universe-parameter mask id during monotonic whole-stream import.
    param_ok: Vec<u16>,
    /// Packed 1-bit-per-node dependency-checked bitset. Bit `e` is set only when every
    /// `Const` and `Proj` typeName under node `e` is installed in the environment and every
    /// `Nat` or `Str` literal under `e` has passed its literal-support check. Because
    /// declarations are only removed on rollback (which rewinds nodes and clears this table)
    /// or temporarily inside one nested-inductive block (during which nothing is imported and
    /// `check_dependencies` is not called), a set bit remains valid until `clear_dependencies`,
    /// `Input::rollback`, or exit from `read_inner`. Bits are set only by the fast import of
    /// an expression line or by `check_dependencies_monotonic` (whose roots are record or
    /// environment expressions below every rewind point, as enforced by `check_kept_handles`),
    /// and every rewind during a read removes only scratch nodes made since the start of one
    /// declaration record, so no index with a set bit is reused.
    deps_ok: Vec<u64>,
}

impl StreamMemo {
    #[inline(always)]
    fn deps_ok(&self, e: Expr) -> bool {
        let idx = e as usize;
        self.deps_ok
            .get(idx >> 6)
            .is_some_and(|&w| (w & (1u64 << (idx & 63))) != 0)
    }
    #[cold]
    #[inline(never)]
    fn grow_deps_ok(&mut self, word: usize) {
        self.deps_ok.resize((word + 1).max(self.deps_ok.len() * 2).max(64), 0);
    }
    #[inline(always)]
    fn set_deps_ok(&mut self, e: Expr) {
        let idx = e as usize;
        let word = idx >> 6;
        if word >= self.deps_ok.len() {
            self.grow_deps_ok(word);
        }
        self.deps_ok[word] |= 1u64 << (idx & 63);
    }
    #[inline(always)]
    fn test_and_set_deps_ok(&mut self, e: Expr) -> bool {
        let idx = e as usize;
        let word = idx >> 6;
        if word >= self.deps_ok.len() {
            self.grow_deps_ok(word);
        }
        let mask = 1u64 << (idx & 63);
        let slot = &mut self.deps_ok[word];
        let was = (*slot & mask) != 0;
        *slot |= mask;
        was
    }
    #[inline(always)]
    fn propagate_pair(&mut self, e: Expr, a: Expr, b: Expr) {
        let ie = e as usize;
        let we = ie >> 6;
        if we >= self.deps_ok.len() {
            self.grow_deps_ok(we);
        }
        let ia = a as usize;
        let ib = b as usize;
        let wa = ia >> 6;
        let wb = ib >> 6;
        let slice = self.deps_ok.as_mut_slice();
        if wa <= we && wb <= we {
            let bit = ((slice[wa] >> (ia & 63)) & (slice[wb] >> (ib & 63)) & 1) << (ie & 63);
            slice[we] |= bit;
        }
    }
}

pub struct Input {
    pub(crate) t: Terms,
    pub(crate) env: Environment,
    names: IndexMap,
    levels: IndexMap,
    exprs: IndexMap,
    pub(crate) count: usize,
    threads: NonZeroUsize,
    /// The checking threads this input's batches run on (`Input::bind_checkers`): the process's unless bound.
    checkers: checkers::Checkers,
    jobs: Vec<Job>,
    /// True only during monotonic one-shot whole-stream import (`read_inner` with `drop_ingest`,
    /// no transaction, no views, no root, and local-only declarations). Requires a monotonic
    /// environment (no declaration removals while set): cleared in `clear_dependencies`,
    /// `Input::rollback`, and on exit from `read_inner`.
    pub(super) recording_deps: bool,
    import_hints: bool,
    stream_memo: StreamMemo,
    large_checking_release: bool,
    /// Value stores kept from batch to batch, one per worker.
    stores: Vec<Store>,
    /// The native verdicts kept across inductive packages, and the engine-known names they were checked with;
    /// each package allocates and drops its own transient [`Store`] locally.
    pub(crate) package_verdicts: (crate::nbe::Known, rustc_hash::FxHashMap<Name, bool>),
    /// The native verdicts of the operations of the frozen base this input was thawed from (`snapshot::thaw`), and
    /// the engine-known names they were checked with: no rollback reaches below the base, so they hold for the
    /// input's life wherever it resolves those names alike, and every store it makes starts with them.
    pub(crate) base_verdicts: (crate::nbe::Known, rustc_hash::FxHashMap<Name, bool>),
    /// The spelling context of what is declared now (`synthetic`), kept current eagerly on every spelling, view,
    /// mask or rollback change.
    context: std::sync::Arc<crate::synthetic::Context>,
    /// The last context generation given.
    generations: u64,
    /// Whether a node's constants were found declared in the current view.
    dependencies: NodeMemo<bool>,
    dep_todo: Vec<Expr>,
    /// Memoized universe-parameter bitmasks for `check_universe_scope`.
    level_param_ids: FxHashMap<Name, u8>,
    level_masks: NodeMemo<Option<u128>>,
    param_mask_table: Vec<u128>,
    param_mask_ids: FxHashMap<u128, u16>,
    expr_param_ok: NodeMemo<u16>,
    param_todo: Vec<Expr>,
    /// The identity of the innermost open checkpoint.
    transaction: Option<u64>,
    dependency_undo: Vec<usize>,
    transaction_failed: bool,
    /// Whether the environment holds the canonical String package. Accepted
    /// declarations are never replaced, so the verdict is kept once it holds,
    /// until a rollback to a prefix before it.
    string_package: bool,
    /// The unsafe or partial definition records read so far of a mutual
    /// block whose members are still to come.
    clique: Option<Clique>,
    /// The module views of a file build.
    views: views::ModuleViews,
    /// Value fingerprints computed so far (`declaration::fingerprint_of`).
    pub(crate) fingerprints: crate::declaration::Fingerprints,
    /// Whether this input checks the declarations a running Lean program adds to an environment of its own imports
    /// (an import root, [`Input::new_root`]), fixed when it is made: it publishes nothing, and it
    /// declares a name the kernel recognizes by its spelling under a copy of its own.
    root: bool,
    /// The module index of an import root's own view, once entered ([`Input::enter_root_view`]).
    root_view: Option<u32>,
}
/// Definition records sharing an `all` list of several names, which Lean
/// adds as one unsafe or partial mutual block. Members follow each other
/// among the declaration records, in `all` order; name, universe and
/// expression records may come between them.
struct Clique {
    all: Vec<Name>,
    safety: Safety,
    defs: Vec<MutualDefinition>,
}
/// A count from the input. Counts are at most `u32::MAX`, so sums of a few
/// of them cannot overflow.
pub(crate) fn uint(v: Value<'_>, k: &str) -> Result<usize> {
    let n = v
        .field(k)?
        .as_u64()
        .map_err(|_| "expected nonnegative integer")?;
    u32::try_from(n)
        .map(|n| n as usize)
        .map_err(|_| "integer too large".into())
}
pub(crate) fn flag(v: Value<'_>, k: &str) -> Result<bool> {
    v.field(k)?
        .as_bool()
        .map_err(|_| format!("expected boolean {k}").into())
}
/// Outcome of trying the inline hot compound-expression path on one line.
enum FastStep {
    /// Line committed; `bool` is true when more lines follow in the block.
    Committed(bool),
    /// Not one of the inline compound tags; try `fast_line_other`.
    TryOther,
    /// Matched a compound tag but failed exact parsing; hand to `general_line`.
    Reject,
}

/// Incremental canonical decimal ASCII matcher for the next expected dense
/// expression index (`self.exprs.len()`). For up to 14 digits (`n < 10^14`,
/// where `<digits>}\n` fits in 16 bytes), the expected bytes, byte masks, and
/// increment steps live in explicit `u64` pairs (avoiding 8-byte-store to
/// 16-byte-XMM-load store-to-load forwarding stalls) with one branchless path
/// across every digit width. Larger indices and < 16-byte block tails use cold
/// helpers.
#[derive(Clone, Copy)]
struct DecimalCounter {
    /// Canonical `<digits>}\n` bytes packed little-endian across `(lo, hi)`.
    expected_lo: u64,
    expected_hi: u64,
    /// Low `len` bytes set to `0xff` (`len = digits + 2`, in `3..=16`).
    mask_lo: u64,
    mask_hi: u64,
    /// `1` in the last ASCII digit's byte lane (in `step_lo` for 1..=8 digits, `step_hi` for 9..=14).
    step_lo: u64,
    step_hi: u64,
    value: usize,
    /// Byte length of `<digits>}\n` (`3..=16` when `value < 10^14`, else `0`).
    len: u8,
    /// Last decimal digit (`0..=9`).
    last_digit: u8,
}

impl DecimalCounter {
    #[inline(always)]
    fn new(n: usize) -> Self {
        Self::encode(n)
    }
    #[cold]
    #[inline(never)]
    fn encode(n: usize) -> Self {
        let mut tmp = [0u8; 20];
        let mut v = n;
        let mut pos = 20;
        if v == 0 {
            pos = 19;
            tmp[19] = b'0';
        } else {
            while v > 0 {
                pos -= 1;
                tmp[pos] = b'0' + (v % 10) as u8;
                v /= 10;
            }
        }
        let digits = 20 - pos;
        let last_digit = (n % 10) as u8;
        if digits <= 14 {
            let mut buf = [0u8; 16];
            buf[..digits].copy_from_slice(&tmp[pos..20]);
            buf[digits] = b'}';
            buf[digits + 1] = b'\n';
            let len = (digits + 2) as u8;
            let expected_lo = u64::from_le_bytes(buf[..8].try_into().unwrap());
            let expected_hi = u64::from_le_bytes(buf[8..16].try_into().unwrap());
            let mask = !0u128 >> (128 - 8 * usize::from(len));
            let mask_lo = mask as u64;
            let mask_hi = (mask >> 64) as u64;
            let step = 1u128 << (8 * (digits - 1));
            let step_lo = step as u64;
            let step_hi = (step >> 64) as u64;
            Self {
                expected_lo,
                expected_hi,
                mask_lo,
                mask_hi,
                step_lo,
                step_hi,
                value: n,
                len,
                last_digit,
            }
        } else {
            Self {
                expected_lo: 0,
                expected_hi: 0,
                mask_lo: 0,
                mask_hi: 0,
                step_lo: 0,
                step_hi: 0,
                value: n,
                len: 0,
                last_digit,
            }
        }
    }
    /// Match `<digits>}\n` (`Some(true)`) or `<digits>}` at end-of-block (`Some(false)`).
    #[inline(always)]
    fn match_with_brace_eol(&self, c: &mut Exact<'_>) -> Option<bool> {
        let rest = c.remaining();
        if rest.len() >= 16 && self.len != 0 {
            let lo = u64::from_le_bytes(rest[..8].try_into().unwrap());
            let hi = u64::from_le_bytes(rest[8..16].try_into().unwrap());
            if (((lo ^ self.expected_lo) & self.mask_lo) | ((hi ^ self.expected_hi) & self.mask_hi)) == 0 {
                c.advance(usize::from(self.len));
                return Some(true);
            }
            return None;
        }
        let (next, more) = match_with_brace_eol_cold(self.value, rest)?;
        *c = Exact::new(next);
        Some(more)
    }
    /// Match `<digits>` (without trailing brace or newline, as in `lam`).
    #[inline(always)]
    fn match_digits(&self, c: &mut Exact<'_>) -> Option<()> {
        let rest = c.remaining();
        if rest.len() >= 16 && self.len != 0 {
            let lo = u64::from_le_bytes(rest[..8].try_into().unwrap());
            let hi = u64::from_le_bytes(rest[8..16].try_into().unwrap());
            let dmask_lo = (self.mask_lo >> 16) | (self.mask_hi << 48);
            let dmask_hi = self.mask_hi >> 16;
            if (((lo ^ self.expected_lo) & dmask_lo) | ((hi ^ self.expected_hi) & dmask_hi)) == 0 {
                c.advance(usize::from(self.len) - 2);
                return Some(());
            }
            return None;
        }
        let next = match_digits_cold(self.value, rest)?;
        *c = Exact::new(next);
        Some(())
    }
    #[inline(always)]
    fn bump(&mut self) {
        self.value += 1;
        if self.last_digit < 9 && self.len != 0 {
            self.last_digit += 1;
            self.expected_lo = self.expected_lo.wrapping_add(self.step_lo);
            self.expected_hi = self.expected_hi.wrapping_add(self.step_hi);
        } else if self.len != 0 {
            let (lo, hi) = carry_ascii_pair(self.expected_lo, self.expected_hi, self.len);
            if lo != 0 {
                self.expected_lo = lo;
                self.expected_hi = hi;
                self.last_digit = 0;
            } else {
                *self = Self::encode(self.value);
            }
        } else {
            *self = Self::encode(self.value);
        }
    }
}

/// Carry-propagate a `<digits>}\n` ASCII pair `(lo, hi)` in registers; returns
/// `(0, 0)` only when all digits wrap (e.g. `99 -> 100`) so the caller re-encodes.
#[cold]
#[inline(never)]
fn carry_ascii_pair(lo: u64, hi: u64, len: u8) -> (u64, u64) {
    let digits = usize::from(len) - 2;
    let mut buf = [0u8; 16];
    buf[..8].copy_from_slice(&lo.to_le_bytes());
    buf[8..16].copy_from_slice(&hi.to_le_bytes());
    let mut i = digits - 1;
    loop {
        if buf[i] < b'9' {
            buf[i] += 1;
            return (
                u64::from_le_bytes(buf[..8].try_into().unwrap()),
                u64::from_le_bytes(buf[8..16].try_into().unwrap()),
            );
        }
        buf[i] = b'0';
        if i == 0 {
            return (0, 0);
        }
        i -= 1;
    }
}

#[cold]
#[inline(never)]
fn match_digits_cold(value: usize, rest: &[u8]) -> Option<&[u8]> {
    let mut buf = [0u8; 20];
    let mut v = value;
    let mut pos = 20;
    if v == 0 {
        pos = 19;
        buf[19] = b'0';
    } else {
        while v > 0 {
            pos -= 1;
            buf[pos] = b'0' + (v % 10) as u8;
            v /= 10;
        }
    }
    rest.strip_prefix(&buf[pos..20])
}

#[cold]
#[inline(never)]
fn match_with_brace_eol_cold(value: usize, rest: &[u8]) -> Option<(&[u8], bool)> {
    let rest = match_digits_cold(value, rest)?;
    let rest = rest.strip_prefix(b"}")?;
    match rest.first() {
        Some(b'\n') => Some((&rest[1..], true)),
        None => Some((rest, false)),
        Some(_) => None,
    }
}

impl Input {
    /// An import root's input without declarations (`root`), for a root of no imports.
    pub fn new_root(threads: NonZeroUsize) -> Self {
        Self::new(threads).into_root()
    }
    /// Whether this is an import root's input (`root`).
    pub(crate) fn is_root(&self) -> bool {
        self.root
    }
    /// Whether the current view is an import root's own (not a section's being replayed).
    pub(crate) fn in_root_view(&self) -> bool {
        self.root_view.is_some_and(|m| self.current_module_is(m))
    }
    /// Seal this quiescent input's module views and give what a frozen base keeps of them (`snapshot::freeze`).
    pub(crate) fn freeze_views(&mut self) -> FrozenViews {
        self.views.seal();
        FrozenViews(self.views.share())
    }
    /// Take the module views of a frozen base, as a loaded image's registry gives them (`snapshot::thaw`).
    pub(crate) fn thaw_views(&mut self, frozen: &FrozenViews) {
        self.views = frozen.0.share();
    }
    /// This input as an import root's (`root`): only [`Input::new_root`] and
    /// [`crate::snapshot::load_bootstrap_mapped_root`] make one.
    pub(crate) fn into_root(mut self) -> Self {
        self.root = true;
        self
    }
    /// Refuse reading an export into an import root's input: the readers install declarations as a module's, outside the
    /// root's view and its naming.
    pub(crate) fn ensure_reads(&self) -> Result<()> {
        if self.root {
            return Err("an import root's kernel input reads no export".into());
        }
        Ok(())
    }
    /// Refuse publication from an import root's input: its declarations belong to no module's section or snapshot.
    pub(crate) fn ensure_publishes(&self) -> Result<()> {
        if self.root {
            return Err("an import root's kernel input publishes nothing".into());
        }
        Ok(())
    }
    /// A reader a snapshot may be taken of: no check pending, no transaction or mutual block open, and no failed check
    /// outside a transaction, whose rejected declarations the reader still holds.
    pub(crate) fn ensure_quiescent(&self) -> std::io::Result<()> {
        if let Err(e) = self.ensure_publishes() {
            return Err(crate::snapshot::refused(&e.to_string()));
        }
        if self.jobs.is_empty() && self.transaction.is_none() && self.clique.is_none()
            && !self.transaction_failed
        {
            Ok(())
        } else {
            Err(crate::snapshot::refused("snapshot requires a reader without pending or failed checks"))
        }
    }
    /// Run this input's checking batches on `pool` from now on.
    pub fn bind_checkers(&mut self, checkers: checkers::Checkers) {
        self.checkers = checkers;
    }
    pub fn new(threads: NonZeroUsize) -> Self {
        Self {
            t: Terms::new(),
            env: Environment::new(),
            names: IndexMap::from_iter([(Index::Small(0), 0)]),
            levels: IndexMap::from_iter([(Index::Small(0), 0)]),
            exprs: IndexMap::default(),
            count: 0,
            threads,
            checkers: checkers::Checkers::Process,
            jobs: Vec::new(),
            recording_deps: false,
            import_hints: true,
            stream_memo: StreamMemo::default(),
            large_checking_release: false,
            stores: Vec::new(),
            package_verdicts: (crate::nbe::Known::NONE, rustc_hash::FxHashMap::default()),
            base_verdicts: (crate::nbe::Known::NONE, rustc_hash::FxHashMap::default()),
            context: std::sync::Arc::new(crate::synthetic::Context::new(1, [None; crate::synthetic::SPELLINGS.len()])),
            generations: 1,
            dependencies: NodeMemo::default(),
            dep_todo: Vec::new(),
            level_param_ids: FxHashMap::default(),
            level_masks: NodeMemo::default(),
            param_mask_table: vec![0],
            param_mask_ids: FxHashMap::default(),
            expr_param_ok: NodeMemo::default(),
            param_todo: Vec::new(),
            transaction: None,
            dependency_undo: Vec::new(),
            transaction_failed: false,
            string_package: false,
            clique: None,
            views: views::ModuleViews::default(),
            fingerprints: Default::default(),
            root: false,
            root_view: None,
        }
    }
    #[inline]
    pub fn get_decl(&self, name: Name) -> Result<&Decl> {
        self.env.get(name)
    }
    #[inline]
    pub fn name_key(&self, name: Name) -> &NameKey {
        self.env.name_key(name)
    }
    #[inline]
    pub fn name_text(&self, name: Name) -> &str {
        &self.env.names()[name as usize]
    }
    #[inline]
    pub fn name_count(&self) -> usize {
        self.env.names().len()
    }
    #[inline]
    pub fn get_level(&self, level: Level) -> Univ {
        self.t.u.levels[level as usize]
    }
    #[inline]
    pub fn get_node(&self, expr: Expr) -> Node {
        self.t.unpack(expr)
    }
    /// The number of interned expressions and universe levels.
    #[inline]
    pub fn term_counts(&self) -> (usize, usize) {
        (self.t.node_len(), self.t.u.levels.len())
    }
    /// The number of declaration groups submitted.
    #[inline]
    pub fn count(&self) -> usize {
        self.count
    }
    #[inline]
    pub fn str_name(&mut self, prefix: Name, part: &str) -> Name {
        self.env.str_name(prefix, part)
    }
    #[inline]
    pub fn num_name(&mut self, prefix: Name, part: BigUint) -> Name {
        self.env.num_name(prefix, part)
    }
    #[inline]
    pub fn level(&mut self, level: Univ) -> Level {
        if let Univ::Param(name) = level {
            assert!((name as usize) < self.name_count(), "unknown name handle");
        }
        self.t.level(level)
    }
    #[inline]
    pub fn node(&mut self, node: Node) -> Expr {
        if let Node::Const(name, _) | Node::Proj(name, _, _) = node {
            assert!((name as usize) < self.name_count(), "unknown name handle");
        }
        self.t.node(node)
    }
    pub(crate) fn name(&self, v: Value<'_>) -> Result<Name> {
        self.names
            .get(&index(v)?)
            .ok_or_else(|| "unknown name index".into())
    }
    pub(crate) fn constant_name(&self, v: Value<'_>) -> Result<Name> {
        Ok(self.visible_constant(self.name(v)?))
    }
    pub(crate) fn constant_names(&self, v: Value<'_>) -> Result<Vec<Name>> {
        let mut names = self.names(v)?;
        let mut i = 0;
        while i < names.len() {
            names[i] = self.visible_constant(names[i]);
            i += 1;
        }
        Ok(names)
    }
    pub(crate) fn expr(&self, v: Value<'_>) -> Result<Expr> {
        self.exprs
            .get(&index(v)?)
            .ok_or_else(|| "unknown expression index".into())
    }
    pub(crate) fn names(&self, v: Value<'_>) -> Result<Vec<Name>> {
        let mut names = Vec::new();
        for v in v.elements()? {
            names.push(self.name(v)?);
        }
        Ok(names)
    }
    pub(crate) fn base_decl(&self, v: Value<'_>, kind: Kind) -> Result<Decl> {
        let ps = self.names(v.field("levelParams")?)?;
        if has_duplicates(&ps) {
            return Err(crate::error::duplicate_universe(&self.env, &ps));
        }
        let name = self.constant_name(v.field("name")?)?;
        let ty = self.expr(v.field("type")?)?;
        let unsafe_ = match v.get("isUnsafe") {
            Some(u) => u.as_bool().map_err(|_| "invalid isUnsafe")?,
            None => false,
        };
        Ok(Decl {
            name,
            params: ps,
            ty,
            kind,
            unsafe_,
            partial: false,
            identity: None,
        })
    }
    /// Read and check an export. `size` is its length in bytes, if known: the
    /// term tables are allocated for it at once, as growing them by copying
    /// would briefly hold them twice.
    pub(crate) fn read(&mut self, input: impl Read + Send, size: Option<u64>) -> Result<()> {
        self.transaction_ready()?;
        let result = self.read_inner(input, size, false);
        self.transaction_result(result)
    }
    /// Read and check an export in one-shot CLI mode, consuming `self` so no
    /// caller can observe the ingest-only index and interning tables dropped
    /// before spawning checking workers.
    #[allow(dead_code)]
    pub(crate) fn read_and_check(mut self, input: impl Read + Send, size: Option<u64>) -> (Result<()>, usize) {
        assert!(self.transaction.is_none(), "read_and_check requires no active transaction");
        let result = self.read_inner(input, size, true);
        (result, self.count)
    }
    fn release_ingest_tables(&mut self) {
        self.names = IndexMap::default();
        self.levels = IndexMap::default();
        self.exprs = IndexMap::default();
        self.dependencies = NodeMemo::default();
        self.level_param_ids = FxHashMap::default();
        self.level_masks = NodeMemo::default();
        self.param_mask_table = Vec::new();
        self.param_mask_ids = FxHashMap::default();
        self.expr_param_ok = NodeMemo::default();
        self.stream_memo.param_ok = Vec::new();
        self.t.clear_hints();
        self.env.drop_intern_for_checking();
    }
    fn read_inner(&mut self, input: impl Read + Send, size: Option<u64>, drop_ingest: bool) -> Result<()> {
        self.ensure_reads()?;
        if let Some(size) = size {
            // Real exports spend ~54–56 bytes per expression record (Init 54.1, Mathlib 55.3).
            let nodes = usize::try_from(size / 54).unwrap_or(usize::MAX);
            self.t.reserve(nodes);
            self.env.reserve_for_export(nodes, !drop_ingest);
        } else if drop_ingest && self.transaction.is_none() {
            self.env.enable_compact_name_intern(256);
        }
        let mut lines = 0u64;
        let mut doc = crate::json::Document::default();
        let mut name_buf = String::with_capacity(128);
        // In one-shot CLI mode (`drop_ingest`), `release_ingest_tables` drops all term
        // hints before checking workers start, so skipping leaf hint hashing/insertion
        // during fast-path import saves the table's build and rehash work. Checks that
        // run on the commit thread while reading (inductive blocks, quotients, flagged
        // declarations) also see imported leaves unhinted and construct their own nodes
        // as needed, matching how compound nodes are already imported unshared.
        // Likewise, `name_map` only tracks strings the kernel resolves by spelling
        // (`synthetic::is_tracked_display`), avoiding a ~256 MiB display-string map.
        // When `monotonic_deps` holds (consuming one-shot stream with no views or
        // transactions), `stream_memo.deps_ok` propagates constant-dependency verification
        // bottom-up during fast-path node creation so `check_dependencies` returns in O(1)
        // for verified expressions, and `ns_lex_order` schedules large batches by
        // `(generation, ns_key, original_index)`.
        let use_hints = !drop_ingest;
        let track_all_displays = !drop_ingest;
        let prev_import_hints = std::mem::replace(&mut self.import_hints, use_hints);
        let monotonic_deps = drop_ingest
            && self.transaction.is_none()
            && self.jobs.is_empty()
            && self.dependencies.is_empty()
            && self.env.decls().is_local_only()
            && !self.root
            && self.views.is_empty();
        self.recording_deps = monotonic_deps;
        if monotonic_deps && let Some(size) = size {
            let nodes = usize::try_from(size / 54).unwrap_or(0);
            self.stream_memo.deps_ok.reserve(nodes / 64 + 1);
            self.stream_memo.param_ok.reserve(nodes);
        }
        let read_result = crate::ingest::blocks(input, |bytes| {
            let mut rest = bytes;
            if lines == 0 {
                lines = 1;
                let len = memchr::memchr(b'\n', rest).unwrap_or(rest.len());
                self.general_line(&mut doc, true, &rest[..len])
                    .map_err(|e| e.context("line 1"))?;
                if len >= rest.len() {
                    return Ok(());
                }
                rest = &rest[len + 1..];
            }
            loop {
                if self.fast_lines_block(&mut rest, &mut lines, use_hints, track_all_displays, &mut name_buf) {
                    return Ok(());
                }
                lines += 1;
                let line_no = lines;
                // Within a mutual block, the general reader checks the next member.
                if self.clique.is_none() {
                    if let Some((d, value, theorem, len)) = self.fast_declaration(rest) {
                        self.declaration(d, Some(value), theorem)
                            .map_err(|e| e.context(&format!("line {line_no}")))?;
                        if len >= rest.len() {
                            return Ok(());
                        }
                        rest = &rest[len + 1..];
                        continue;
                    }
                }
                let len = memchr::memchr(b'\n', rest).unwrap_or(rest.len());
                self.general_line(&mut doc, false, &rest[..len])
                    .map_err(|e| e.context(&format!("line {line_no}")))?;
                if len >= rest.len() {
                    return Ok(());
                }
                rest = &rest[len + 1..];
            }
        });
        self.recording_deps = false;
        self.import_hints = prev_import_hints;
        if let Err(late_err) = read_result {
            self.stream_memo = StreamMemo::default();
            if !self.jobs.is_empty() {
                if drop_ingest {
                    self.release_ingest_tables();
                }
                self.check_queued_with_order((STORE_BASE_BYTES, STORE_BYTES), monotonic_deps)?;
            }
            return Err(late_err);
        }
        if lines == 0 {
            return Err("missing metadata".into());
        }
        if std::env::var_os("KERNEL_INDEX_STATS").is_some() {
            eprintln!(
                "export index counts (dense / sparse): names {} / {}, levels {} / {}, expressions {} / {}",
                self.names.len(),
                self.names.sparse.len(),
                self.levels.len(),
                self.levels.sparse.len(),
                self.exprs.len(),
                self.exprs.sparse.len()
            );
            let (packed_alloc, side_alloc) = self.t.allocation_counts();
            eprintln!(
                "interned objects: nodes {}, levels {}, names {}, declarations {}; packed bytes {}",
                self.t.node_len(),
                self.t.u.levels.len(),
                self.env.names().len(),
                self.env.decls().len(),
                std::mem::size_of::<crate::term::PackedNode>()
            );
            eprintln!(
                "arena capacities (base / private): packed {:?}, side {:?}; mutable hint heads / collision links (base len/cap, private len/cap) {:?} / {:?}",
                packed_alloc,
                side_alloc,
                self.t.hints.heads.allocation_counts(),
                self.t.hints.previous.allocation_counts()
            );
        }
        // Release ingest-only scratch tables before spawning checking workers.
        self.expr_param_ok = NodeMemo::default();
        self.param_todo = Vec::new();
        self.dep_todo = Vec::new();
        self.stream_memo.param_ok = Vec::new();
        self.stream_memo.deps_ok = Vec::new();
        if drop_ingest {
            self.release_ingest_tables();
        }
        self.flush_with_order(monotonic_deps)
    }
    /// Read a line with the general reader and commit it; the first line is
    /// the metadata.
    fn general_line(
        &mut self,
        doc: &mut crate::json::Document,
        first: bool,
        line: &[u8],
    ) -> Result<()> {
        let line = std::str::from_utf8(line).map_err(|_| "input is not valid UTF-8")?;
        let record = crate::ingest::decode(doc, line)?;
        if first {
            metadata(record)
        } else {
            self.commit(record)
        }
    }
    #[inline(never)]
    pub(crate) fn commit(&mut self, record: Record<'_>) -> Result<()> {
        self.transaction_ready()?;
        let result = self.commit_inner(record);
        self.transaction_result(result)
    }
    fn commit_inner(&mut self, record: Record<'_>) -> Result<()> {
        if let Some(v) = self.commit_term(record)? {
            // The record's scratch expressions go and its levels stay: the rows it installs keep levels it interned
            // (an inductive's result and index levels), and terms of the export's own records.
            let cp = self.t.checkpoint();
            self.env.log_writes();
            let r = self.record(v);
            let written = self.env.take_writes();
            r?;
            self.t.rewind_nodes(cp.storage);
            self.check_kept_handles(&written, cp.storage.packed);
        }
        Ok(())
    }
    /// Commit a name, universe or expression record. Any other record is
    /// handed back uncommitted.
    pub(crate) fn commit_term<'a>(&mut self, record: Record<'a>) -> Result<Option<Value<'a>>> {
        match record {
            Record::Name(id, prefix, part) => self.name_record(id, prefix, part)?,
            Record::Level(id, level) => self.level_record(id, level)?,
            Record::Expr(id, expr) => self.expr_record(id, expr)?,
            Record::Other(v) => return Ok(Some(v)),
        }
        Ok(None)
    }
    /// Consume consecutive fast lines (`app`, `forallE`, `lam` inline; rare
    /// fast records via `fast_line_other`) from `rest`, advancing `rest` and
    /// `line_no` past each committed line. Returns `true` when the block is
    /// exhausted, or `false` with `rest` at the first line left to
    /// `fast_declaration` or `general_line`.
    #[inline(never)]
    fn fast_lines_block(
        &mut self,
        rest: &mut &[u8],
        line_no: &mut u64,
        use_hints: bool,
        track_all_displays: bool,
        name_buf: &mut String,
    ) -> bool {
        let mut bytes = *rest;
        let mut lines = *line_no;
        let exprs_dense = self.exprs.sparse.is_empty();
        let recording_deps = self.recording_deps;
        let mut next_ie = DecimalCounter::new(self.exprs.len());
        if recording_deps {
            let max_new = bytes.len() / 16 + 1;
            let need_word = (self.t.node_len() + max_new) >> 6;
            if need_word >= self.stream_memo.deps_ok.len() {
                self.stream_memo.grow_deps_ok(need_word);
            }
        }
        loop {
            let mut c = Exact::new(bytes);
            match if exprs_dense {
                self.fast_compound(&mut c, &next_ie, recording_deps)
            } else {
                FastStep::TryOther
            } {
                FastStep::Committed(more) => {
                    lines += 1;
                    next_ie.bump();
                    bytes = c.remaining();
                    if !more {
                        *line_no = lines;
                        *rest = bytes;
                        return true;
                    }
                }
                FastStep::TryOther => {
                    let prev_len = self.exprs.len();
                    if let Some((next, more)) = self.fast_line_other(bytes, use_hints, track_all_displays, name_buf) {
                        lines += 1;
                        if self.exprs.len() != prev_len {
                            next_ie.bump();
                        }
                        bytes = next;
                        if !more {
                            *line_no = lines;
                            *rest = bytes;
                            return true;
                        }
                    } else {
                        *line_no = lines;
                        *rest = bytes;
                        return false;
                    }
                }
                FastStep::Reject => {
                    *line_no = lines;
                    *rest = bytes;
                    return false;
                }
            }
        }
    }
    /// Hot-path compound expression records (`app`, `forallE`, `lam`), which
    /// make up ~94% of an export. Caller ensures `self.exprs.sparse.is_empty()`
    /// and `next_ie` encodes `self.exprs.len()`.
    #[inline(always)]
    fn fast_compound(
        &mut self,
        c: &mut Exact<'_>,
        next_ie: &DecimalCounter,
        recording_deps: bool,
    ) -> FastStep {
        match c.peek(2) {
            Some(b'a') => {
                if c.literal(b"{\"app\":{\"arg\":").is_none() {
                    return FastStep::Reject;
                }
                let Some(raw_a) = c.natural() else { return FastStep::Reject; };
                if c.literal(b",\"fn\":").is_none() {
                    return FastStep::Reject;
                }
                let Some(raw_f) = c.natural() else { return FastStep::Reject; };
                if c.literal(b"},\"ie\":").is_none() {
                    return FastStep::Reject;
                }
                let Some(more) = next_ie.match_with_brace_eol(c) else { return FastStep::Reject; };
                let Some(a) = self.exprs.next(raw_a) else { return FastStep::Reject; };
                let Some(f) = self.exprs.next(raw_f) else { return FastStep::Reject; };
                let e = self.t.import_app(f, a);
                if recording_deps {
                    self.stream_memo.propagate_pair(e, f, a);
                }
                self.exprs.push_fresh(e);
                FastStep::Committed(more)
            }
            Some(b'f') => {
                if c.literal(b"{\"forallE\":{\"binderInfo\":").is_none()
                    || c.binder_info().is_none()
                {
                    return FastStep::Reject;
                }
                let Some((d, b)) = self.binder_fields(c) else { return FastStep::Reject; };
                if c.literal(b",\"ie\":").is_none() {
                    return FastStep::Reject;
                }
                let Some(more) = next_ie.match_with_brace_eol(c) else { return FastStep::Reject; };
                let e = self.t.import_pi(d, b);
                if recording_deps {
                    self.stream_memo.propagate_pair(e, d, b);
                }
                self.exprs.push_fresh(e);
                FastStep::Committed(more)
            }
            Some(b'i') if c.peek(3) == Some(b'e') => {
                if c.literal(b"{\"ie\":").is_none() {
                    return FastStep::TryOther;
                }
                if next_ie.match_digits(c).is_none() {
                    return FastStep::Reject;
                }
                if c.peek(2) != Some(b'l') || c.peek(3) != Some(b'a') {
                    return FastStep::TryOther;
                }
                if c.literal(b",\"lam\":{\"binderInfo\":").is_none() || c.binder_info().is_none() {
                    return FastStep::Reject;
                }
                let Some((d, b)) = self.binder_fields(c) else { return FastStep::Reject; };
                if c.literal(b"}").is_none() {
                    return FastStep::Reject;
                }
                let Some(more) = c.end_of_line() else { return FastStep::Reject; };
                let e = self.t.import_lam(d, b);
                if recording_deps {
                    self.stream_memo.propagate_pair(e, d, b);
                }
                self.exprs.push_fresh(e);
                FastStep::Committed(more)
            }
            _ => FastStep::TryOther,
        }
    }
    /// Outlined fast path for the remaining ~5.5% of export lines (`in`,
    /// `const`, `letE`, `il`, `proj`, `sort`, `bvar`), returning the remaining
    /// block slice and whether more lines follow.
    #[inline(never)]
    fn fast_line_other<'a>(
        &mut self,
        rest: &'a [u8],
        use_hints: bool,
        track_all_displays: bool,
        name_buf: &mut String,
    ) -> Option<(&'a [u8], bool)> {
        let mut c = Exact::new(rest);
        let more = match rest.get(2)? {
            b'i' if rest.get(3) == Some(&b'e') => {
                c.literal(b"{\"ie\":")?;
                let id = c.natural()?;
                match c.peek(2)? {
                    b'l' => {
                        c.literal(b",\"letE\":{\"body\":")?;
                        let b = self.exprs.next(c.natural()?)?;
                        c.literal(b",\"name\":")?;
                        self.names.next(c.natural()?)?;
                        c.literal(b",\"nondep\":")?;
                        if c.literal(b"false").is_none() {
                            c.literal(b"true")?;
                        }
                        c.literal(b",\"type\":")?;
                        let ty = self.exprs.next(c.natural()?)?;
                        c.literal(b",\"value\":")?;
                        let val = self.exprs.next(c.natural()?)?;
                        c.literal(b"}}")?;
                        let more = c.end_of_line()?;
                        self.exprs.fresh(id)?;
                        let e = self.t.import_node_with_hints(Node::Let(ty, val, b), use_hints);
                        if self.recording_deps
                            && self.stream_memo.deps_ok(ty)
                            && self.stream_memo.deps_ok(val)
                            && self.stream_memo.deps_ok(b)
                        {
                            self.stream_memo.set_deps_ok(e);
                        }
                        self.exprs.push_fresh(e);
                        more
                    }
                    b'p' => {
                        c.literal(b",\"proj\":{\"idx\":")?;
                        let idx = u32::try_from(c.natural()?).ok()?;
                        c.literal(b",\"struct\":")?;
                        let s = self.exprs.next(c.natural()?)?;
                        c.literal(b",\"typeName\":")?;
                        let n = self.names.next(c.natural()?)?;
                        c.literal(b"}}")?;
                        let more = c.end_of_line()?;
                        self.exprs.fresh(id)?;
                        let n = self.visible_constant(n);
                        let e = self.t.import_node_with_hints(Node::Proj(n, idx, s), use_hints);
                        if self.recording_deps && self.env.contains_decl(n) && self.stream_memo.deps_ok(s) {
                            self.stream_memo.set_deps_ok(e);
                        }
                        self.exprs.push_fresh(e);
                        more
                    }
                    b's' if c.peek(3) == Some(b'o') => {
                        c.literal(b",\"sort\":")?;
                        let l = self.levels.next(c.natural()?)?;
                        c.literal(b"}")?;
                        let more = c.end_of_line()?;
                        self.exprs.fresh(id)?;
                        let e = self.t.import_node_with_hints(Node::Sort(l), use_hints);
                        if self.recording_deps {
                            self.stream_memo.set_deps_ok(e);
                        }
                        self.exprs.push_fresh(e);
                        more
                    }
                    _ => return None,
                }
            }
            b'b' => {
                c.literal(b"{\"bvar\":")?;
                let i = u32::try_from(c.natural()?).ok()?;
                c.literal(b",\"ie\":")?;
                let id = c.natural()?;
                c.literal(b"}")?;
                let more = c.end_of_line()?;
                self.exprs.fresh(id)?;
                let e = self.t.import_node_with_hints(Node::Bound(i), use_hints);
                if self.recording_deps {
                    self.stream_memo.set_deps_ok(e);
                }
                self.exprs.push_fresh(e);
                more
            }
            b'c' => {
                c.literal(b"{\"const\":{\"name\":")?;
                let n = self.names.next(c.natural()?)?;
                c.literal(b",\"us\":[")?;
                let mut stack = [0u32; 8];
                let mut count = 0usize;
                let mut heap: Option<Vec<Level>> = None;
                if c.literal(b"]").is_none() {
                    loop {
                        let lvl = self.levels.next(c.natural()?)?;
                        if let Some(v) = &mut heap {
                            v.push(lvl);
                        } else if count < stack.len() {
                            stack[count] = lvl;
                            count += 1;
                        } else {
                            let mut v = Vec::with_capacity(16);
                            v.extend_from_slice(&stack);
                            v.push(lvl);
                            heap = Some(v);
                        }
                        if c.literal(b"]").is_some() {
                            break;
                        }
                        c.literal(b",")?;
                    }
                }
                c.literal(b"},\"ie\":")?;
                let id = c.natural()?;
                c.literal(b"}")?;
                let more = c.end_of_line()?;
                self.exprs.fresh(id)?;
                let n = self.visible_constant(n);
                let us_slice: &[Level] = match &heap {
                    Some(v) => v.as_slice(),
                    None => &stack[..count],
                };
                let e = self.t.import_const_with_hints(n, us_slice, use_hints);
                if self.recording_deps && self.env.contains_decl(n) {
                    self.stream_memo.set_deps_ok(e);
                }
                self.exprs.push_fresh(e);
                more
            }
            b'i' if rest.get(3) == Some(&b'l') => {
                c.literal(b"{\"il\":")?;
                let id = c.natural()?;
                let (l, more) = match c.peek(2)? {
                    b's' => {
                        c.literal(b",\"succ\":")?;
                        let a = self.levels.next(c.natural()?)?;
                        c.literal(b"}")?;
                        let more = c.end_of_line()?;
                        self.levels.fresh(id)?;
                        (self.t.succ(a), more)
                    }
                    b'p' => {
                        c.literal(b",\"param\":")?;
                        let a = self.names.next(c.natural()?)?;
                        c.literal(b"}")?;
                        let more = c.end_of_line()?;
                        self.levels.fresh(id)?;
                        (self.t.level(Univ::Param(a)), more)
                    }
                    b'm' => {
                        c.literal(b",\"max\":[")?;
                        let x = self.levels.next(c.natural()?)?;
                        c.literal(b",")?;
                        let y = self.levels.next(c.natural()?)?;
                        c.literal(b"]}")?;
                        let more = c.end_of_line()?;
                        self.levels.fresh(id)?;
                        (self.t.level(Univ::Max(x, y)), more)
                    }
                    b'i' => {
                        c.literal(b",\"imax\":[")?;
                        let x = self.levels.next(c.natural()?)?;
                        c.literal(b",")?;
                        let y = self.levels.next(c.natural()?)?;
                        c.literal(b"]}")?;
                        let more = c.end_of_line()?;
                        self.levels.fresh(id)?;
                        (self.t.level(Univ::IMax(x, y)), more)
                    }
                    _ => return None,
                };
                self.levels.push_fresh(l);
                more
            }
            b'i' if rest.get(3) == Some(&b'n') => {
                c.literal(b"{\"in\":")?;
                let id = c.natural()?;
                let (n, more) = if c.literal(b",\"str\":{\"pre\":").is_some() {
                    let pre = self.names.next(c.natural()?)?;
                    c.literal(b",\"str\":")?;
                    let part = c.plain_string()?;
                    c.literal(b"}}")?;
                    let more = c.end_of_line()?;
                    self.names.fresh(id)?;
                    self.read_name_part(part);
                    (self.env.str_name_in(pre, part, name_buf, track_all_displays), more)
                } else {
                    c.literal(b",\"num\":{\"i\":")?;
                    let i = c.natural()?;
                    c.literal(b",\"pre\":")?;
                    let pre = self.names.next(c.natural()?)?;
                    c.literal(b"}}")?;
                    let more = c.end_of_line()?;
                    self.names.fresh(id)?;
                    (self.env.num_name_in(pre, BigUint::from(i), name_buf, track_all_displays), more)
                };
                self.names.push_fresh(n);
                more
            }
            _ => return None,
        };
        Some((c.remaining(), more))
    }
    /// The `,"body":…,"name":…,"type":…}` tail of a binder: its domain and
    /// body.
    #[inline(always)]
    fn binder_fields(&self, c: &mut Exact<'_>) -> Option<(Expr, Expr)> {
        c.literal(b",\"body\":")?;
        let b = self.exprs.next(c.natural()?)?;
        c.literal(b",\"name\":")?;
        self.names.next(c.natural()?)?;
        c.literal(b",\"type\":")?;
        let d = self.exprs.next(c.natural()?)?;
        c.literal(b"}")?;
        Some((d, b))
    }
    fn name_index(&self, i: &Index) -> Result<Name> {
        self.names
            .get(i)
            .ok_or_else(|| "unknown name index".into())
    }
    fn level_index(&self, i: &Index) -> Result<Level> {
        self.levels
            .get(i)
            .ok_or_else(|| "unknown universe index".into())
    }
    fn expr_index(&self, i: &Index) -> Result<Expr> {
        self.exprs
            .get(i)
            .ok_or_else(|| "unknown expression index".into())
    }
    fn name_record(&mut self, id: Index, prefix: Index, part: NamePart) -> Result<()> {
        if self.names.contains_key(&id) {
            return Err("duplicate name index".into());
        }
        let p = self.name_index(&prefix)?;
        let n = match part {
            NamePart::Str(part) => {
                self.read_name_part(&part);
                self.env.str_name(p, &part)
            }
            NamePart::Num(i) => self.env.num_name(p, i),
        };
        self.names.insert(id, n);
        Ok(())
    }
    fn level_record(&mut self, id: Index, level: LevelRecord) -> Result<()> {
        if self.levels.contains_key(&id) {
            return Err("duplicate universe index".into());
        }
        let l = match level {
            LevelRecord::Succ(a) => {
                let a = self.level_index(&a)?;
                self.t.succ(a)
            }
            LevelRecord::Param(a) => {
                let a = self.name_index(&a)?;
                self.t.level(Univ::Param(a))
            }
            // As written: the generated terms compare with the supplied ones on positional level trees, and nested
            // auxiliaries are keyed on the levels as written.
            LevelRecord::Max(a, b) => {
                let (x, y) = (self.level_index(&a)?, self.level_index(&b)?);
                self.t.level(Univ::Max(x, y))
            }
            LevelRecord::IMax(a, b) => {
                let (x, y) = (self.level_index(&a)?, self.level_index(&b)?);
                self.t.level(Univ::IMax(x, y))
            }
        };
        self.levels.insert(id, l);
        Ok(())
    }
    fn expr_record(&mut self, id: Index, expr: ExprRecord) -> Result<()> {
        if self.exprs.contains_key(&id) {
            return Err("duplicate expression index".into());
        }
        let n = match expr {
            ExprRecord::BVar(i) => Node::Bound(i),
            ExprRecord::Sort(l) => Node::Sort(self.level_index(&l)?),
            ExprRecord::Const(n, us) => {
                let n = self.visible_constant(self.name_index(&n)?);
                let mut levels = Vec::with_capacity(us.len());
                for l in &us {
                    levels.push(self.level_index(l)?);
                }
                Node::Const(n, levels.into())
            }
            ExprRecord::App(f, a) => Node::App(self.expr_index(&f)?, self.expr_index(&a)?),
            ExprRecord::Binder(name, lambda, d, b) => {
                self.name_index(&name)?;
                let (d, b) = (self.expr_index(&d)?, self.expr_index(&b)?);
                if lambda {
                    Node::Lam(d, b)
                } else {
                    Node::Pi(d, b)
                }
            }
            ExprRecord::Let(name, t, v, b) => {
                self.name_index(&name)?;
                Node::Let(
                    self.expr_index(&t)?,
                    self.expr_index(&v)?,
                    self.expr_index(&b)?,
                )
            }
            ExprRecord::Proj(n, i, e) => {
                let n = self.visible_constant(self.name_index(&n)?);
                Node::Proj(n, i, self.expr_index(&e)?)
            }
            ExprRecord::Nat(n) => Node::Nat(std::sync::Arc::new(n)),
            ExprRecord::Str(s) => Node::Str(std::sync::Arc::new(s.into())),
            ExprRecord::MData(e) => {
                let e = self.expr_index(&e)?;
                self.exprs.insert(id, e);
                return Ok(());
            }
        };
        let e = self.t.import_node_with_hints(n, self.import_hints);
        self.exprs.insert(id, e);
        Ok(())
    }
    /// Add a declaration record (anything but a name, universe or
    /// expression record).
    #[inline(never)]
    pub(crate) fn record(&mut self, v: Value<'_>) -> Result<()> {
        self.ensure_reads()?;
        if !v.is_object() {
            return Err("export record must be an object".into());
        }
        if v.len() != 1 {
            return Err("record must contain exactly one constructor".into());
        }
        if let Some(clique) = &self.clique {
            if v.get("def").is_none() {
                let next = clique.all[clique.defs.len()];
                return Err(format!("mutual definition block interrupted before '{}'", self.env.names()[next as usize]).into());
            }
        }
        if let Some(v) = v.get("inductive") {
            let result = crate::inductive::add(self, v);
            return self.finish_package(result);
        }
        if let Some(v) = v.get("quot") {
            let result = crate::quotient::add(self, v);
            return self.finish_package(result);
        }
        for (key, c) in [
            ("axiom", Constant::Axiom),
            ("def", Constant::Definition),
            ("opaque", Constant::Opaque),
            ("thm", Constant::Theorem),
        ] {
            if let Some(v) = v.get(key) {
                return self.constant(v, c);
            }
        }
        Err("unknown record".into())
    }
    /// A package's intermediate NbE values may refer to its temporary terms
    /// and auxiliary declarations. Only declarations and syntax escape the
    /// check, so a subsequent package must start with a fresh store.
    /// Assert that the rows named `written`, which a record wrote, hold no expression at or above `nodes`, where its
    /// rewind cut the expressions, and no level beyond the level store: everything an installed row names outlives
    /// the record. A term's children precede it, so its root handle bounds them. A name the record wrote and then
    /// removed (an omitted recursor) has no row.
    fn check_kept_handles(&self, written: &[Name], nodes: usize) {
        let levels = self.t.u.levels.len();
        for &n in written {
            let Ok(d) = self.env.get(n) else { continue };
            let mut exprs = vec![d.ty];
            let mut kept_levels = Vec::new();
            match &d.kind {
                Kind::Definition { value, .. } => exprs.push(*value),
                Kind::Recursor { rules, .. } => exprs.extend(rules.iter().map(|r| r.rhs)),
                Kind::Inductive { result, index, .. } => kept_levels.extend([*result, *index]),
                Kind::Axiom | Kind::Opaque | Kind::Constructor { .. } | Kind::Quot(_) => {}
            }
            if let Some(Identity::Body { value, .. }) = d.identity.as_deref() {
                exprs.push(*value);
            }
            assert!(
                exprs.iter().all(|&e| (e as usize) < nodes) && kept_levels.iter().all(|&l| (l as usize) < levels),
                "the row of {} holds a term or level its record's rewind discards",
                self.env.names()[n as usize]
            );
        }
    }
    pub(crate) fn finish_package(&mut self, result: Result<()>) -> Result<()> {
        result?;
        self.count += 1;
        Ok(())
    }
    /// Add the record `v` of an axiom, definition, opaque constant or
    /// theorem.
    fn constant(&mut self, v: Value<'_>, c: Constant) -> Result<()> {
        match c {
            Constant::Axiom => exactly(v, &["name", "levelParams", "type", "isUnsafe"])?,
            Constant::Definition => exactly(
                v,
                &[
                    "name",
                    "levelParams",
                    "type",
                    "value",
                    "hints",
                    "safety",
                    "all",
                ],
            )?,
            Constant::Opaque => exactly(
                v,
                &["name", "levelParams", "type", "value", "isUnsafe", "all"],
            )?,
            Constant::Theorem => exactly(v, &["name", "levelParams", "type", "value", "all"])?,
        };
        let kind = match c {
            Constant::Definition => {
                let value = self.expr(v.field("value")?)?;
                let h = v.field("hints")?;
                let hint = h.as_str().ok();
                let hints = if hint.as_deref() == Some("abbrev") {
                    Hints::Abbrev
                } else if hint.as_deref() == Some("opaque") {
                    Hints::Opaque
                } else {
                    exactly(h, &["regular"])?;
                    Hints::Regular(
                        u32::try_from(uint(h, "regular")?)
                            .map_err(|_| "definition height too big")?,
                    )
                };
                Kind::Definition { value, hints }
            }
            Constant::Axiom => Kind::Axiom,
            Constant::Opaque | Constant::Theorem => Kind::Opaque,
        };
        if matches!(c, Constant::Axiom | Constant::Opaque) {
            flag(v, "isUnsafe")?;
        }
        let all = if c == Constant::Axiom { Vec::new() } else { self.constant_names(v.field("all")?)? };
        let mut d = self.base_decl(v, kind)?;
        if c == Constant::Definition {
            let safety = match &*v.field("safety")?.as_str()? {
                "safe" => Safety::Safe,
                "unsafe" => Safety::Unsafe,
                "partial" => Safety::Partial,
                _ => return Err("unknown definition safety".into()),
            };
            if self.clique.is_some() || (!matches!(safety, Safety::Safe) && all.len() > 1) {
                return self.clique_member(d, all, safety);
            }
            d.unsafe_ = matches!(safety, Safety::Unsafe);
            d.partial = matches!(safety, Safety::Partial);
        }
        let value = if c == Constant::Axiom {
            None
        } else {
            Some(self.expr(v.field("value")?)?)
        };
        self.declaration(d, value, c == Constant::Theorem)
    }
    /// Add the definition record `d` to the mutual block it belongs to, and
    /// declare the block once its last member is read. Lean rejects mixed
    /// safety in a mutual block; safe records sharing an `all` list are
    /// separate declarations.
    fn clique_member(&mut self, d: Decl, all: Vec<Name>, safety: Safety) -> Result<()> {
        let mut clique = self.clique.take().unwrap_or_else(|| Clique {
            defs: Vec::with_capacity(all.len()),
            all: all.clone(),
            safety,
        });
        let next = clique.all[clique.defs.len()];
        if all != clique.all {
            return Err(format!(
                "inconsistent mutual definition block: '{}' has a different 'all' list than its block",
                self.env.names()[d.name as usize],
            ).into());
        }
        if d.name != next {
            return Err(format!(
                "mutual definition record '{}' out of order: expected '{}'",
                self.env.names()[d.name as usize], self.env.names()[next as usize],
            ).into());
        }
        let same = matches!(
            (safety, clique.safety),
            (Safety::Unsafe, Safety::Unsafe) | (Safety::Partial, Safety::Partial)
        );
        if !same {
            return Err("invalid mutual definition, declarations must have the same safety annotation".into());
        }
        let Kind::Definition { value, hints } = d.kind else {
            unreachable!("definition records have definition kinds")
        };
        clique.defs.push(MutualDefinition {
            signature: Signature { name: d.name, params: d.params, ty: d.ty },
            value,
            hints,
        });
        if clique.defs.len() < clique.all.len() {
            self.clique = Some(clique);
            return Ok(());
        }
        self.mutual_definition_block(clique.defs, clique.safety)
    }
    /// Install a plain declaration. Safe entries are queued for typing;
    /// unsafe and partial entries, which reserved names reject, receive structural checks and remain
    /// uninterpreted, with their flags retained for the evaluator's use guard.
    pub(crate) fn declaration(&mut self, d: Decl, value: Option<Expr>, theorem: bool) -> Result<()> {
        self.install(d, value, theorem, false)
    }
    /// Install a theorem declared through the typed interface: its value's
    /// fingerprint stands for the value in redeclaration checks.
    pub(crate) fn typed_theorem(&mut self, d: Decl, value: Expr) -> Result<()> {
        self.install(d, Some(value), true, true)
    }
    fn install(
        &mut self,
        mut d: Decl,
        value: Option<Expr>,
        theorem: bool,
        fingerprinted: bool,
    ) -> Result<()> {
        self.reject_copy_name(d.name)?;
        // A nested block's auxiliaries are declared under the root `_nested` only
        // while it is admitted, so no other declaration has it, and no term names
        // one: its dependencies are declared constants.
        if self.env.has_root(d.name, "_nested") {
            return Err(format!("invalid declaration '{}', it uses the reserved prefix '_nested'", self.env.names()[d.name as usize]).into());
        }
        if self.env.taken(d.name) {
            return Err(
                crate::error::Error::structured(crate::error::KernelException::AlreadyDeclared { name: d.name }, format!("duplicate declaration {}", self.env.names()[d.name as usize])),
            );
        }
        self.check_closed(d.name, d.ty)?;
        if let Some(value) = value {
            self.check_closed(d.name, value)?;
        }
        let uninterpreted = d.unsafe_ || d.partial;
        if uninterpreted {
            let rejects_unsafe = !d.unsafe_;
            self.check_uninterpreted_expr(d.ty, &d.params, &[], rejects_unsafe).map_err(|error| self.declaration_scope_error(error, d.name, d.ty))?;
            if let Some(value) = value {
                let recursive = [(d.name, d.params.len())];
                let scope: &[(Name, usize)] = if matches!(d.kind, Kind::Definition { .. }) {
                    &recursive
                } else {
                    &[]
                };
                self.check_uninterpreted_expr(value, &d.params, scope, rejects_unsafe).map_err(|error| self.declaration_scope_error(error, d.name, value))?;
            }
        } else {
            self.check_dependencies(d.ty)?;
            self.check_universe_scope(d.ty, &d.params, d.name)?;
            if let Some(value) = value {
                self.check_dependencies(value)?;
                if matches!(d.kind, Kind::Definition { .. }) {
                    self.check_universe_scope(value, &d.params, d.name)?;
                }
            }
        }
        if matches!(d.kind, Kind::Opaque) && d.identity.is_none() {
            let value = value.expect("opaque body");
            d.identity = Some(std::sync::Arc::new(if fingerprinted {
                crate::env::Identity::Theorem { fingerprint: crate::declaration::fingerprint_of(self, value)? }
            } else {
                crate::env::Identity::Body { value, theorem }
            }));
        }
        // The reference checks a declaration before adding it, so its check resolves spellings without it.
        let context = self.context();
        validate_signature(&mut self.t, &self.env, &context, &d)?;
        if uninterpreted {
            self.insert_decl(d)?;
            self.count += 1;
            return Ok(());
        }
        let d = std::sync::Arc::new(d);
        self.insert_decl_arc(std::sync::Arc::clone(&d))?;
        self.jobs.push(Job { decl: d, value, theorem, limits: crate::limits::Limits::declaring(), context });
        self.count += 1;
        Ok(())
    }
    /// Install an unsafe or partial mutual definition block, all or none.
    /// Members are validated like single uninterpreted definitions, except
    /// that every member's value has the whole block in scope.
    pub(crate) fn mutual_definitions(&mut self, decls: Vec<(Decl, Expr)>) -> Result<()> {
        let names: Vec<Name> = decls.iter().map(|(d, _)| d.name).collect();
        if has_duplicates(&names) {
            return Err(crate::error::duplicate_mutual(&self.env, &names));
        }
        let scope: Vec<(Name, usize)> =
            decls.iter().map(|(d, _)| (d.name, d.params.len())).collect();
        for (d, value) in &decls {
            self.reject_copy_name(d.name)?;
            if self.env.taken(d.name) {
                return Err(
                    crate::error::Error::structured(crate::error::KernelException::AlreadyDeclared { name: d.name }, format!("duplicate declaration {}", self.env.names()[d.name as usize])),
                );
            }
            self.check_closed(d.name, d.ty)?;
            self.check_closed(d.name, *value)?;
            self.check_uninterpreted_expr(d.ty, &d.params, &[], !d.unsafe_).map_err(|error| self.declaration_scope_error(error, d.name, d.ty))?;
            self.check_uninterpreted_expr(*value, &d.params, &scope, !d.unsafe_).map_err(|error| self.declaration_scope_error(error, d.name, *value))?;
            let context = self.context();
            crate::builtins::validate(&mut self.t, &self.env, &context, d)?;
        }
        for (d, _) in decls {
            self.insert_decl(d)?;
            self.count += 1;
        }
        Ok(())
    }
    /// A safe declaration's type or definition body uses only the
    /// declaration's own universe parameters. The structural scanner, run only
    /// on rejection, supplies the error.
    fn check_universe_scope(&mut self, root: Expr, params: &[Name], name: Name) -> Result<()> {
        if !self.t.polymorphic_at(root) || self.params_within_fast(root, params) {
            return Ok(());
        }
        match self.check_uninterpreted_expr(root, params, &[], false) {
            Err(error) => Err(self.declaration_scope_error(error, name, root)),
            Ok(()) => unreachable!("params_within rejects only disallowed universes"),
        }
    }

    fn level_param_bit(&mut self, name: Name) -> Option<u128> {
        level_param_bit_in(&mut self.level_param_ids, name)
    }

    fn params_within_fast(&mut self, root: Expr, params: &[Name]) -> bool {
        if !self.t.polymorphic_at(root) {
            return true;
        }
        let mut decl_mask = 0u128;
        for &p in params {
            let Some(bit) = self.level_param_bit(p) else {
                return crate::inductive::params_within(&self.t, root, params);
            };
            decl_mask |= bit;
        }
        if self.param_mask_table.is_empty() {
            self.param_mask_table.push(0);
        }
        let mask_id = if let Some(&id) = self.param_mask_ids.get(&decl_mask) {
            id
        } else if self.param_mask_table.len() < 65_536 {
            let id = self.param_mask_table.len() as u16;
            self.param_mask_table.push(decl_mask);
            self.param_mask_ids.insert(decl_mask, id);
            id
        } else {
            return crate::inductive::params_within(&self.t, root, params);
        };
        debug_assert!(mask_id != 0);
        let flat = self.recording_deps;
        let nodes_len = self.t.node_len();
        if flat {
            if self.stream_memo.param_ok.len() < nodes_len {
                self.stream_memo.param_ok.resize(nodes_len, 0);
            }
            let root_id = self.stream_memo.param_ok[root as usize];
            if root_id != 0
                && (root_id == mask_id || (self.param_mask_table[root_id as usize] & !decl_mask) == 0)
            {
                return true;
            }
        } else {
            self.expr_param_ok.cover(nodes_len);
            let root_id = self.expr_param_ok.get(root as usize);
            if root_id != 0
                && (root_id == mask_id || (self.param_mask_table[root_id as usize] & !decl_mask) == 0)
            {
                return true;
            }
        }
        self.param_todo.clear();
        self.param_todo.push(root);
        let mut ok = true;
        let mut overflow = false;
        let view = self.t.unfrozen_view();
        let mut last_prev: u16 = 0;
        let mut last_inter_id: u16 = mask_id;
        let mut last_leaf_mask: u128 = decl_mask;
        let mut last_leaf_id: u16 = mask_id;
        if flat {
            let param_ok = &mut self.stream_memo.param_ok;
            'walk: while let Some(mut e) = self.param_todo.pop() {
                loop {
                    let idx = e as usize;
                    let prev = param_ok[idx];
                    if prev != 0
                        && (prev == mask_id || (self.param_mask_table[prev as usize] & !decl_mask) == 0)
                    {
                        break;
                    }
                    // When `e` already passed under `prev`, passing under `decl_mask`
                    // proves `used(e) ⊆ prev ∩ decl_mask`, shrinking the cached bound
                    // monotonically so shared subtrees stop ping-ponging across decls.
                    let store_id = if prev == 0 {
                        mask_id
                    } else if prev == last_prev {
                        last_inter_id
                    } else {
                        let inter = self.param_mask_table[prev as usize] & decl_mask;
                        let id = if inter != 0 {
                            intern_param_mask(&mut self.param_mask_table, &mut self.param_mask_ids, inter, mask_id)
                        } else {
                            mask_id
                        };
                        last_prev = prev;
                        last_inter_id = id;
                        id
                    };
                    param_ok[idx] = store_id;
                    match view.view_node(e) {
                        crate::term::NodeView::Sort(l) => {
                            let lm = level_mask_of(&self.t.u.levels, &mut self.level_masks, &mut self.level_param_ids, l);
                            if lm & LEVEL_MASK_OVERFLOW != 0 {
                                overflow = true;
                                break 'walk;
                            }
                            if lm & !decl_mask != 0 {
                                ok = false;
                                break 'walk;
                            }
                            if lm != 0 && lm != self.param_mask_table[store_id as usize] {
                                let leaf_id = if lm == last_leaf_mask {
                                    last_leaf_id
                                } else {
                                    let id = intern_param_mask(&mut self.param_mask_table, &mut self.param_mask_ids, lm, store_id);
                                    last_leaf_mask = lm;
                                    last_leaf_id = id;
                                    id
                                };
                                param_ok[idx] = leaf_id;
                            }
                            break;
                        }
                        crate::term::NodeView::Const(_, empty) => {
                            if !empty {
                                let (levels_ok, levels_overflow, const_mask) = view.with_const_universe_args(e, |us| {
                                    check_level_masks(us, &self.t.u.levels, &mut self.level_masks, &mut self.level_param_ids, decl_mask)
                                });
                                if levels_overflow {
                                    overflow = true;
                                    break 'walk;
                                }
                                if !levels_ok {
                                    ok = false;
                                    break 'walk;
                                }
                                if const_mask != 0 && const_mask != self.param_mask_table[store_id as usize] {
                                    let leaf_id = if const_mask == last_leaf_mask {
                                        last_leaf_id
                                    } else {
                                        let id = intern_param_mask(&mut self.param_mask_table, &mut self.param_mask_ids, const_mask, store_id);
                                        last_leaf_mask = const_mask;
                                        last_leaf_id = id;
                                        id
                                    };
                                    param_ok[idx] = leaf_id;
                                }
                            }
                            break;
                        }
                        crate::term::NodeView::App(a, b)
                        | crate::term::NodeView::Pi(a, b)
                        | crate::term::NodeView::Lam(a, b) => {
                            let pa = view.polymorphic_at(a);
                            let pb = view.polymorphic_at(b);
                            if pa && pb {
                                self.param_todo.push(a);
                                e = b;
                            } else if pb {
                                e = b;
                            } else if pa {
                                e = a;
                            } else {
                                break;
                            }
                        }
                        crate::term::NodeView::Let(a, b, c) => {
                            if view.polymorphic_at(a) { self.param_todo.push(a); }
                            if view.polymorphic_at(b) { self.param_todo.push(b); }
                            if view.polymorphic_at(c) {
                                e = c;
                            } else {
                                break;
                            }
                        }
                        crate::term::NodeView::Proj(_, _, a) => {
                            if view.polymorphic_at(a) {
                                e = a;
                            } else {
                                break;
                            }
                        }
                        _ => break,
                    }
                }
            }
            if !ok || overflow {
                self.stream_memo.param_ok.clear();
                if overflow {
                    return crate::inductive::params_within(&self.t, root, params);
                }
                return false;
            }
            return true;
        }
        while let Some(e) = self.param_todo.pop() {
            let idx = e as usize;
            let prev = self.expr_param_ok.get(idx);
            if prev != 0
                && (prev == mask_id || (self.param_mask_table[prev as usize] & !decl_mask) == 0)
            {
                continue;
            }
            let store_id = if prev == 0 {
                mask_id
            } else if prev == last_prev {
                last_inter_id
            } else {
                let inter = self.param_mask_table[prev as usize] & decl_mask;
                let id = if inter != 0 {
                    intern_param_mask(&mut self.param_mask_table, &mut self.param_mask_ids, inter, mask_id)
                } else {
                    mask_id
                };
                last_prev = prev;
                last_inter_id = id;
                id
            };
            self.expr_param_ok.replace(idx, store_id);
            match view.view_node(e) {
                crate::term::NodeView::Sort(l) => {
                    let lm = level_mask_of(&self.t.u.levels, &mut self.level_masks, &mut self.level_param_ids, l);
                    if lm & LEVEL_MASK_OVERFLOW != 0 {
                        overflow = true;
                        break;
                    }
                    if lm & !decl_mask != 0 {
                        ok = false;
                        break;
                    }
                    if lm != 0 && lm != self.param_mask_table[store_id as usize] {
                        let leaf_id = if lm == last_leaf_mask {
                            last_leaf_id
                        } else {
                            let id = intern_param_mask(&mut self.param_mask_table, &mut self.param_mask_ids, lm, store_id);
                            last_leaf_mask = lm;
                            last_leaf_id = id;
                            id
                        };
                        self.expr_param_ok.replace(idx, leaf_id);
                    }
                }
                crate::term::NodeView::Const(_, empty) => {
                    if !empty {
                        let (levels_ok, levels_overflow, const_mask) = view.with_const_universe_args(e, |us| {
                            check_level_masks(us, &self.t.u.levels, &mut self.level_masks, &mut self.level_param_ids, decl_mask)
                        });
                        if levels_overflow {
                            overflow = true;
                            break;
                        }
                        if !levels_ok {
                            ok = false;
                            break;
                        }
                        if const_mask != 0 && const_mask != self.param_mask_table[store_id as usize] {
                            let leaf_id = if const_mask == last_leaf_mask {
                                last_leaf_id
                            } else {
                                let id = intern_param_mask(&mut self.param_mask_table, &mut self.param_mask_ids, const_mask, store_id);
                                last_leaf_mask = const_mask;
                                last_leaf_id = id;
                                id
                            };
                            self.expr_param_ok.replace(idx, leaf_id);
                        }
                    }
                }
                crate::term::NodeView::App(a, b)
                | crate::term::NodeView::Pi(a, b)
                | crate::term::NodeView::Lam(a, b) => {
                    if view.polymorphic_at(a) { self.param_todo.push(a); }
                    if view.polymorphic_at(b) { self.param_todo.push(b); }
                }
                crate::term::NodeView::Let(a, b, c) => {
                    if view.polymorphic_at(a) { self.param_todo.push(a); }
                    if view.polymorphic_at(b) { self.param_todo.push(b); }
                    if view.polymorphic_at(c) { self.param_todo.push(c); }
                }
                crate::term::NodeView::Proj(_, _, a) => {
                    if view.polymorphic_at(a) { self.param_todo.push(a); }
                }
                _ => {}
            }
        }
        if !ok || overflow {
            self.expr_param_ok.clear();
            if overflow {
                return crate::inductive::params_within(&self.t, root, params);
            }
            return false;
        }
        true
    }

    /// Reject open roots before installing a declaration. A later check can
    /// unfold a queued definition before its value has been type-checked.
    pub(crate) fn check_closed(&self, name: Name, root: Expr) -> Result<()> {
        if self.t.has_free_at(root) {
            return Err(crate::error::Error::structured(
                crate::error::KernelException::DeclHasFVars { name, expr: root },
                format!("declaration has free variables '{}'", self.env.names()[name as usize]),
            ));
        }
        if self.t.short_bound_at(root) != 0 {
            return Err("type checker does not support loose bound variables, replace them with free variables before invoking it".into());
        }
        Ok(())
    }

    fn declaration_scope_error(&self, error: crate::error::Error, name: Name, expr: Expr) -> crate::error::Error {
        if self.t.has_free_at(expr) {
            error.replace_exception(crate::error::KernelException::DeclHasFVars { name, expr })
        } else { error }
    }

    /// Validate closed syntax, universe arguments and declared dependencies
    /// without inferring types or evaluating terms. The names in `scope`, a
    /// recursive definition's own name or its mutual block's, are in scope only
    /// in bodies, each at its declared universe arity. With `rejects_unsafe`,
    /// the root belongs to a partial declaration, which, as in Lean, must not
    /// use an unsafe declaration.
    fn check_uninterpreted_expr(
        &mut self,
        root: Expr,
        params: &[Name],
        scope: &[(Name, usize)],
        rejects_unsafe: bool,
    ) -> Result<()> {
        let meta = self.t.meta_at(root);
        if meta.free != 0 {
            return Err("declaration contains free locals".into());
        }
        let mut seen = FxHashSet::default();
        let mut todo = vec![root];
        while let Some(expr) = todo.pop() {
            if !seen.insert(expr) {
                continue;
            }
            match self.t.view_node(expr) {
                crate::term::NodeView::Sort(level) => {
                    if !self.t.u.level_allowed(level, params) {
                        return Err(crate::error::undefined_universe(&self.env, &self.t.u.levels, level, params));
                    }
                }
                crate::term::NodeView::Const(name, empty) => {
                    if self.env.names().try_get(name as usize).is_none() {
                        return Err("unknown name handle".into());
                    }
                    let arity = match scope.iter().find(|(n, _)| *n == name) {
                        Some(&(_, arity)) => arity,
                        None => {
                            let declaration = self.get_dependency(name)?;
                            if rejects_unsafe && declaration.unsafe_ {
                                return Err(format!(
                                    "invalid declaration, it uses unsafe declaration '{}'",
                                    self.env.names()[name as usize]
                                )
                                .into());
                            }
                            declaration.params.len()
                        }
                    };
                    let levels = if empty {
                        smallvec::SmallVec::new()
                    } else {
                        self.t.const_universe_args(expr)
                    };
                    if arity != levels.len() {
                        return Err(crate::error::universe_arity(&self.env, name, arity, levels.len()));
                    }
                    for level in levels.iter() {
                        if !self.t.u.level_allowed(*level, params) {
                            return Err(crate::error::undefined_universe(&self.env, &self.t.u.levels, *level, params));
                        }
                    }
                }
                crate::term::NodeView::Pi(a, b)
                | crate::term::NodeView::Lam(a, b)
                | crate::term::NodeView::App(a, b) => {
                    todo.push(a);
                    todo.push(b);
                }
                crate::term::NodeView::Let(a, b, c) => {
                    todo.push(a);
                    todo.push(b);
                    todo.push(c);
                }
                crate::term::NodeView::Proj(name, _, argument) => {
                    if self.env.names().try_get(name as usize).is_none() {
                        return Err("unknown name handle".into());
                    }
                    let owner = self.get_dependency(name)?;
                    if rejects_unsafe && owner.unsafe_ {
                        return Err(format!(
                            "invalid declaration, it uses unsafe declaration '{}'",
                            self.env.names()[name as usize]
                        )
                        .into());
                    }
                    todo.push(argument);
                }
                crate::term::NodeView::Nat => self.literal_dependencies(&NAT_LITERAL_NAMES)?,
                crate::term::NodeView::Str => self.string_literal_support()?,
                crate::term::NodeView::Bound(_) | crate::term::NodeView::Free(_) => {}
            }
        }
        Ok(())
    }
    /// Read the theorem or safe definition at the start of `rest`, if its
    /// line has the layout of nearly all of them: the declaration and the
    /// length of the line. Any other line is left to the general reader.
    #[inline(never)]
    fn fast_declaration(&self, rest: &[u8]) -> Option<(Decl, Expr, bool, usize)> {
        let mut c = Exact::new(rest);
        let theorem = c.literal(b"{\"thm\":{\"all\":[").is_some();
        if !theorem {
            c.literal(b"{\"def\":{\"all\":[")?;
        }
        self.skip_name_list(&mut c)?;
        let hints = if theorem {
            None
        } else {
            c.literal(b",\"hints\":")?;
            Some(if c.literal(b"\"abbrev\"").is_some() {
                Hints::Abbrev
            } else if c.literal(b"\"opaque\"").is_some() {
                Hints::Opaque
            } else {
                c.literal(b"{\"regular\":")?;
                let height = u32::try_from(c.natural()?).ok()?;
                c.literal(b"}")?;
                Hints::Regular(height)
            })
        };
        c.literal(b",\"levelParams\":[")?;
        let params = self.name_list(&mut c)?;
        if has_duplicates(&params) {
            return None;
        }
        c.literal(b",\"name\":")?;
        let name = self.visible_constant(self.names.next(c.natural()?)?);
        if !theorem {
            c.literal(b",\"safety\":\"safe\"")?;
        }
        c.literal(b",\"type\":")?;
        let ty = self.exprs.next(c.natural()?)?;
        c.literal(b",\"value\":")?;
        let value = self.exprs.next(c.natural()?)?;
        c.literal(b"}}")?;
        let len = c.line_end(rest.len())?;
        let kind = match hints {
            None => Kind::Opaque,
            Some(hints) => Kind::Definition { value, hints },
        };
        let d = Decl {
            name,
            params,
            ty,
            kind,
            unsafe_: false,
            partial: false,
            identity: if theorem { Some(std::sync::Arc::new(crate::env::Identity::Body { value, theorem })) } else { None },
        };
        Some((d, value, theorem, len))
    }
    /// Validate a list of dense name indices up to its closing `]` without allocating.
    fn skip_name_list(&self, c: &mut Exact<'_>) -> Option<()> {
        if c.literal(b"]").is_some() {
            return Some(());
        }
        loop {
            self.names.next(c.natural()?)?;
            if c.literal(b"]").is_some() {
                return Some(());
            }
            c.literal(b",")?;
        }
    }
    /// The names of a list of dense name indices, up to its closing `]`.
    fn name_list(&self, c: &mut Exact<'_>) -> Option<Vec<Name>> {
        let mut names = Vec::new();
        if c.literal(b"]").is_some() {
            return Some(names);
        }
        loop {
            names.push(self.names.next(c.natural()?)?);
            if c.literal(b"]").is_some() {
                return Some(names);
            }
            c.literal(b",")?;
        }
    }
    /// Check that every constant `e` mentions is declared in the current view.
    pub(crate) fn check_dependencies(&mut self, e: Expr) -> Result<()> {
        if self.recording_deps {
            if self.stream_memo.deps_ok(e) {
                return Ok(());
            }
            return self.check_dependencies_monotonic(e);
        }
        self.dependencies.cover(self.t.node_len());
        // An expression is marked when it is first reached: a missing
        // constant rejects the export or the enclosing module transaction.
        if self.mark_dependency(e) {
            return Ok(());
        }
        let mut todo = std::mem::take(&mut self.dep_todo);
        todo.clear();
        todo.push(e);
        let result = self.check_dependencies_loop(&mut todo);
        self.dep_todo = todo;
        result
    }
    /// Monotonic-stream dependency walk backed by `stream_memo.deps_ok` rather than `NodeMemo`.
    /// Setting bits on validated subtrees lets later expressions built on forward-declared
    /// constants (such as inductive types) propagate `deps_ok` during fast import; on any error
    /// the bitset is cleared so no speculatively marked node survives.
    fn check_dependencies_monotonic(&mut self, root: Expr) -> Result<()> {
        let mut todo = std::mem::take(&mut self.dep_todo);
        todo.clear();
        self.stream_memo.set_deps_ok(root);
        todo.push(root);
        let res = self.check_dependencies_monotonic_loop(&mut todo);
        if res.is_err() {
            self.stream_memo.deps_ok.clear();
        }
        self.dep_todo = todo;
        res
    }
    /// `check_dependencies_monotonic` on its worklist `todo`.
    fn check_dependencies_monotonic_loop(&mut self, todo: &mut Vec<Expr>) -> Result<()> {
        while let Some(e) = todo.pop() {
            match self.t.view_node(e) {
                crate::term::NodeView::Pi(a, b)
                | crate::term::NodeView::Lam(a, b)
                | crate::term::NodeView::App(a, b) => {
                    if !self.stream_memo.test_and_set_deps_ok(a) {
                        todo.push(a);
                    }
                    if !self.stream_memo.test_and_set_deps_ok(b) {
                        todo.push(b);
                    }
                }
                crate::term::NodeView::Let(a, b, c) => {
                    if !self.stream_memo.test_and_set_deps_ok(a) {
                        todo.push(a);
                    }
                    if !self.stream_memo.test_and_set_deps_ok(b) {
                        todo.push(b);
                    }
                    if !self.stream_memo.test_and_set_deps_ok(c) {
                        todo.push(c);
                    }
                }
                crate::term::NodeView::Proj(n, _, a) => {
                    if !self.stream_memo.test_and_set_deps_ok(a) {
                        todo.push(a);
                    }
                    self.get_dependency(n)?;
                }
                crate::term::NodeView::Const(n, _) => {
                    self.get_dependency(n)?;
                }
                crate::term::NodeView::Nat => self.literal_dependencies(&NAT_LITERAL_NAMES)?,
                crate::term::NodeView::Str => self.string_literal_support()?,
                _ => {}
            }
        }
        Ok(())
    }
    /// `check_dependencies` on its worklist `todo`.
    fn check_dependencies_loop(&mut self, todo: &mut Vec<Expr>) -> Result<()> {
        while let Some(e) = todo.pop() {
            let transactional = self.transaction.is_some();
            match self.t.view_node(e) {
                crate::term::NodeView::Pi(a, b)
                | crate::term::NodeView::Lam(a, b)
                | crate::term::NodeView::App(a, b) => {
                    if !self.dependencies.replace(a as usize, true) {
                        if transactional { self.dependency_undo.push(a as usize); }
                        todo.push(a);
                    }
                    if !self.dependencies.replace(b as usize, true) {
                        if transactional { self.dependency_undo.push(b as usize); }
                        todo.push(b);
                    }
                }
                crate::term::NodeView::Let(a, b, c) => {
                    if !self.dependencies.replace(a as usize, true) {
                        if transactional { self.dependency_undo.push(a as usize); }
                        todo.push(a);
                    }
                    if !self.dependencies.replace(b as usize, true) {
                        if transactional { self.dependency_undo.push(b as usize); }
                        todo.push(b);
                    }
                    if !self.dependencies.replace(c as usize, true) {
                        if transactional { self.dependency_undo.push(c as usize); }
                        todo.push(c);
                    }
                }
                crate::term::NodeView::Proj(n, _, a) => {
                    if !self.dependencies.replace(a as usize, true) {
                        if transactional { self.dependency_undo.push(a as usize); }
                        todo.push(a);
                    }
                    self.get_dependency(n)?;
                }
                crate::term::NodeView::Const(n, _) => {
                    self.get_dependency(n)?;
                }
                crate::term::NodeView::Nat => self.literal_dependencies(&NAT_LITERAL_NAMES)?,
                crate::term::NodeView::Str => self.string_literal_support()?,
                _ => {}
            }
        }
        Ok(())
    }
    fn mark_dependency(&mut self, e: Expr) -> bool {
        let old = self.dependencies.replace(e as usize, true);
        if !old && self.transaction.is_some() { self.dependency_undo.push(e as usize); }
        old
    }
    /// Forget memoized dependency walks after the set of visible names changes.
    fn clear_dependencies(&mut self) {
        self.dependencies.clear();
        self.recording_deps = false;
        self.stream_memo.deps_ok.clear();
        self.string_package = false;
    }
    fn literal_dependencies(&self, names: &[&str]) -> Result<()> {
        for name in names {
            if self.spelling(name).is_none() {
                let &n = self.env.name_map().get(*name).ok_or_else(|| format!("missing literal support: {name}"))?;
                self.get_dependency(n)?;
                return Err(self.env.unknown_constant(n));
            }
        }
        Ok(())
    }
    /// A string literal requires the canonical String package: its support
    /// names are declared with Lean's signatures, as in every elaborated
    /// environment.
    pub(crate) fn string_literal_support(&mut self) -> Result<()> {
        if self.string_package {
            return Ok(());
        }
        self.literal_dependencies(&STRING_LITERAL_NAMES)?;
        let known = crate::nbe::Known::resolved(|text| self.spelling(text));
        if !crate::nbe::canonical_string_package(&self.t, &self.env, known) {
            return Err("string literal requires the canonical String package".into());
        }
        self.string_package = true;
        Ok(())
    }
    /// Check the string literals of `root` against [`Self::string_literal_support`].
    pub(crate) fn check_string_literals(&mut self, root: Expr) -> Result<()> {
        if self.string_package {
            return Ok(());
        }
        let mut seen = FxHashSet::default();
        let mut todo = vec![root];
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
                continue;
            }
            match self.t.view_node(e) {
                crate::term::NodeView::Pi(a, b)
                | crate::term::NodeView::Lam(a, b)
                | crate::term::NodeView::App(a, b) => {
                    todo.push(a);
                    todo.push(b);
                }
                crate::term::NodeView::Let(a, b, c) => {
                    todo.push(a);
                    todo.push(b);
                    todo.push(c);
                }
                crate::term::NodeView::Proj(_, _, a) => todo.push(a),
                crate::term::NodeView::Str => return self.string_literal_support(),
                _ => {}
            }
        }
        Ok(())
    }
    /// Join a batch's workers and decide it: `Ok` only when every worker returned normally without a
    /// failure and together covered every job exactly once. A panic or a dead worker is reported over
    /// any ordinary failure.
    fn settle_batch(&mut self, dispatched: Vec<Dispatched>, batch: Batch) -> Result<()> {
        let job_count = batch.jobs.len();
        // The original indices some worker returned as checked.
        let mut seen = vec![false; job_count];
        let mut covered_count = 0usize;
        let mut coverage_ok = true;
        let mut earliest: Option<(usize, crate::error::Error)> = None;
        let mut panic: Option<(usize, crate::error::Error)> = None;
        for Dispatched { handle, lease } in dispatched {
            let received = handle.wait().ok();
            // The worker's value or disconnect came: its fork is gone.
            self.t.retire(lease);
            let (failure, maybe_store, large_release, lost, covered) = settle_worker_outcome(received);
            self.large_checking_release |= large_release;
            if let Some(store) = maybe_store {
                self.stores.push(store);
            }
            if let Some(failure) = failure {
                keep_earliest(if lost { &mut panic } else { &mut earliest }, failure);
            }
            match covered_indices(&batch.order, &covered, &mut seen) {
                Some(n) => covered_count += n,
                None => coverage_ok = false,
            }
        }
        let verdict = match (panic, earliest) {
            (Some((_, err)), _) => Err(err),
            (None, None) => {
                if coverage_ok && covered_count == job_count && seen.iter().all(|&s| s) {
                    Ok(())
                } else {
                    Err(crate::error::Error::Internal(
                        "batch coverage mismatch: not every queued declaration was verified exactly once".into(),
                    ))
                }
            }
            (None, Some((err_idx, err))) => Err(if batch.reordered && err_idx > 0 {
                // Cold path: re-check any unverified job preceding `err_idx` in original submission order so the
                // reported error is independent of the reordered schedule and thread count.
                self.recheck(&batch, &seen, err_idx).unwrap_or(err)
            } else {
                err
            }),
        };
        // The one exit: the batch, with its checking environment, is gone on every verdict.
        self.release_batch(batch);
        verdict.map_err(|mut err| {
            err.import(&mut self.t);
            err
        })
    }
    /// The cold re-check of the jobs of `batch` before `before` that no worker covered, under [`catch_worker`]: the first
    /// failure it finds, a panic included.
    fn recheck(&mut self, batch: &Batch, seen: &[bool], before: usize) -> Option<crate::error::Error> {
        let (terms, lease) = self.t.fork_leased();
        let base = terms.checkpoint();
        let store = self.pooled_store();
        let mut progress = Progress {
            at: 0,
            budget: CheckingBudget::new(batch.store_base, batch.store_max),
        };
        let state = RecheckState { terms, store, batch, seen, before, base };
        let found = match catch_worker(state, &mut progress, recheck_run) {
            Ok((found, store)) => {
                self.stores.push(store);
                found.map(|(_, err)| err)
            }
            Err(()) => Some(crate::error::Error::Internal("worker panic".into())),
        };
        // `recheck_run` returned or its unwind was caught: its fork is gone.
        self.t.retire(lease);
        self.large_checking_release |= progress.budget.large_release;
        found
    }
    /// Return and clear the oversized-store release flag from joined checking
    /// threads, including those that reported an error.
    pub fn take_large_checking_release(&mut self) -> bool {
        std::mem::take(&mut self.large_checking_release)
    }
    /// Release the values of pooled workers' stores, keeping what they know of declarations by name (relevance
    /// signatures and native verdicts), and trim decoded snapshot pages at a quiescent module boundary. Declarations
    /// and handles survive.
    pub fn release_checking_memory(&mut self) -> Result<()> {
        self.transaction_ready()?;
        if !self.jobs.is_empty() {
            return Err("flush before releasing checking memory".into());
        }
        let mut i = 0;
        while i < self.stores.len() {
            self.stores[i].release_values();
            i += 1;
        }
        pages::trim_decoded_pages(self);
        Ok(())
    }
    /// A pooled checking store, or a new one with the base's native verdicts.
    fn pooled_store(&mut self) -> Store {
        match self.stores.pop() {
            Some(store) => store,
            None => Store::with_verdicts(self.base_verdicts.0, self.base_verdicts.1.clone()),
        }
    }
    /// The native verdicts the input knows for the engine-known names `known`: the base's and its pooled stores'.
    pub(crate) fn pooled_verdicts(&self, known: crate::nbe::Known) -> rustc_hash::FxHashMap<Name, bool> {
        let mut verdicts = rustc_hash::FxHashMap::default();
        if self.base_verdicts.0 == known {
            verdicts = self.base_verdicts.1.clone();
        }
        let mut i = 0;
        while i < self.stores.len() {
            if self.stores[i].verdict_known() == known {
                for (&n, &verdict) in self.stores[i].recorded_verdicts() {
                    verdicts.insert(n, verdict);
                }
            }
            i += 1;
        }
        verdicts
    }
    /// The engine-known names as the environment names them ([`crate::synthetic::Context::LIVE`]).
    pub(crate) fn live_known(&self) -> crate::nbe::Known {
        crate::nbe::Known::new(&self.env, &crate::synthetic::Context::LIVE)
    }
    /// The binary Nat operations the current view resolves a spelling to (`spelling`).
    pub(crate) fn visible_operations(&self) -> Vec<Name> {
        let mut operations = Vec::new();
        let mut i = 0;
        while i < crate::native::Op::ALL.len() {
            if let Some(n) = self.spelling(crate::native::Op::ALL[i].spelling()) {
                operations.push(n);
            }
            i += 1;
        }
        operations
    }
    /// Prepare a package-local store `checks` for a stage checked in `context`: its values of that context's
    /// generation only, and its own verdicts and the base's kept only when they were checked with the same
    /// engine-known names (`Store::for_context`). A stage checks no schemas: an operation without a kept verdict is
    /// not native in it.
    pub(crate) fn stage_store(&self, checks: &mut Store, context: &crate::synthetic::Context) -> Store {
        let mut store = std::mem::take(checks).for_context(context);
        if context.known() == self.base_verdicts.0 {
            for (&n, &verdict) in &self.base_verdicts.1 {
                store.verdicts().entry(n).or_insert(verdict);
            }
        }
        store
    }
    /// Build a fresh package-local store at the start of an inductive package, seeded with `package_verdicts` and
    /// `base_verdicts`, and record the native verdict of each visible operation that has none (`native::record`).
    pub(crate) fn take_package_store(&mut self) -> Store {
        let context = self.context();
        let (known, verdicts) = std::mem::replace(
            &mut self.package_verdicts,
            (crate::nbe::Known::NONE, rustc_hash::FxHashMap::default()),
        );
        let mut store = Store::with_verdicts(known, verdicts);
        store = self.stage_store(&mut store, &context);
        let operations = self.visible_operations();
        crate::native::record(&mut self.t, &self.env, &context, store.verdicts(), &operations);
        store
    }
    /// Keep the native verdicts recorded by a package-local store, dropping all values and caches.
    pub(crate) fn return_package_verdicts(&mut self, store: Store) {
        self.package_verdicts = store.into_verdicts();
    }
    /// Finish all queued declaration checks, reporting the first failing
    /// declaration in submission order, then require every mutual definition
    /// block begun by NDJSON records to be complete. After failure, roll back
    /// the active checkpoint or discard the input.
    pub fn flush(&mut self) -> Result<()> {
        self.flush_with_order(false)
    }
    fn flush_with_order(&mut self, use_ns_lex: bool) -> Result<()> {
        self.transaction_ready()?;
        let result = self.check_queued_with_order((STORE_BASE_BYTES, STORE_BYTES), use_ns_lex).and_then(|()| self.clique_complete());
        self.transaction_result(result)
    }
    /// Every mutual definition block that was begun has all its members.
    fn clique_complete(&self) -> Result<()> {
        match &self.clique {
            None => Ok(()),
            Some(clique) => {
                let next = clique.all[clique.defs.len()];
                Err(format!("incomplete mutual definition block: missing '{}'", self.env.names()[next as usize]).into())
            }
        }
    }
    fn check_queued_with_order(&mut self, store_budget: (usize, usize), use_ns_lex: bool) -> Result<()> {
        if self.jobs.is_empty() {
            return Ok(());
        }
        self.guarded(|input| {
            let (dispatched, batch) = input.dispatch_batch(store_budget, use_ns_lex)?;
            input.settle_batch(dispatched, batch)
        })
    }
    /// Dispatch the queued jobs as a stack-local batch (`check_queued`).
    fn dispatch_batch(&mut self, (store_base, store_max): (usize, usize), use_ns_lex: bool) -> Result<(Vec<Dispatched>, Batch)> {
        self.t.freeze();
        // Schedule declarations for worker Store cache locality: stable lexicographical
        // namespace order on the monotonic one-shot path (O(n log n) over job names, zero
        // expression-DAG walk), or LIFO topological dependency order otherwise.
        let jobs = std::sync::Arc::new(std::mem::take(&mut self.jobs));
        self.stream_memo = StreamMemo::default();
        let reordered = jobs.len() >= REORDER_MIN_JOBS;
        let order = std::sync::Arc::new(if reordered {
            if use_ns_lex {
                ns_lex_order(&jobs, &self.env)
            } else {
                let mut order = reorder_jobs(&jobs, &self.t);
                // Jobs of one context generation run together, as a store serves one generation. Generations grow in
                // submission order, so the order stays topological.
                order.sort_by_key(|&i| jobs[i].context.generation);
                order
            }
        } else {
            (0..jobs.len()).collect()
        });
        let (env, snapshot) = self.env.snapshot_for_checking();
        // The batch owns the one checking environment; the workers get clones of it, members of its family.
        let batch = Batch {
            jobs: jobs.clone(),
            env,
            order: order.clone(),
            reordered,
            store_base,
            store_max,
            snapshot,
        };
        let env = &batch.env;
        let workers = crate::verified_driver::workers(self.threads.get(), jobs.len());
        let total = order.len();
        let dispatched = if workers == 1 {
            // Nobody to share the schedule with: one pass over it.
            self.dispatch(1, |_, terms, store| Work {
                terms, env: env.clone(), store, jobs: jobs.clone(), order: order.clone(), share: Share::Whole,
                budget: (store_base, store_max),
            })
        } else {
            // Partition the reordered schedule into contiguous ranges, one per
            // worker, so each worker walks a single coherent dependency cluster
            // without jumping across other workers' ranges. Idle workers steal
            // from the back of the largest remaining range for load balance.
            let queues: std::sync::Arc<Vec<std::sync::Mutex<(usize, usize)>>> = std::sync::Arc::new(
                (0..workers)
                    .map(|w| {
                        let s = w * total / workers;
                        let e = (w + 1) * total / workers;
                        std::sync::Mutex::new((s, e))
                    })
                    .collect(),
            );
            self.dispatch(workers, |worker_id, terms, store| Work {
                terms, env: env.clone(), store, jobs: jobs.clone(), order: order.clone(),
                share: Share::Queues(queues.clone(), worker_id), budget: (store_base, store_max),
            })
        };
        let dispatched = match dispatched {
            Ok(dispatched) => dispatched,
            Err(e) => {
                self.release_batch(batch);
                return Err(crate::error::Error::Internal(format!("cannot create checker thread: {e}").into()));
            }
        };
        Ok((dispatched, batch))
    }
    /// Start `workers` checking threads, the `i`-th running `work(i, fork, store)` on a fork of the terms and a pooled
    /// store. When a thread cannot start, the pool has disposed of its work and the threads already started are joined
    /// (`join_abandoned`): the start's error.
    fn dispatch(
        &mut self,
        workers: usize,
        mut work: impl FnMut(usize, Terms, Store) -> Work,
    ) -> std::result::Result<Vec<Dispatched>, String> {
        let mut dispatched = Vec::with_capacity(workers);
        for worker_id in 0..workers {
            let (terms, lease) = self.t.fork_leased();
            // A store refers only to frozen terms and its own universe levels,
            // so it keeps its values and caches from one batch to the next.
            let store = self.pooled_store();
            match self.checkers.run(work(worker_id, terms, store)) {
                Ok(handle) => dispatched.push(Dispatched { handle, lease }),
                Err(e) => {
                    // The pool dropped the unstarted work, and its fork with it.
                    self.t.retire(lease);
                    self.join_abandoned(dispatched);
                    return Err(e.to_string());
                }
            }
        }
        Ok(dispatched)
    }
    /// The end of a batch: its checking environment is dropped, the workers' clones of it being gone, and the
    /// snapshot's leases are retired.
    fn release_batch(&mut self, batch: Batch) {
        let Batch { env, snapshot, .. } = batch;
        drop(env);
        self.env.retire_snapshot(snapshot);
    }
    /// Install `d` in the environment and refresh the spelling context if `d.name` is a spelling.
    pub(crate) fn insert_decl(&mut self, d: Decl) -> Result<()> {
        self.insert_decl_arc(std::sync::Arc::new(d))
    }
    /// Install `d` in the environment and refresh the spelling context if `d.name` is a spelling.
    pub(crate) fn insert_decl_arc(&mut self, d: std::sync::Arc<Decl>) -> Result<()> {
        let name = d.name;
        self.env.insert_arc(d)?;
        if crate::synthetic::is_spelling(&self.env, name) {
            self.refresh_context(false);
        }
        Ok(())
    }
    /// `f` on this input with its declarations saved: restored when `f` returns `Ok`, kept as `f` left them when it
    /// returns `Err`. The save is local to this call, out of `f`'s reach, and the input stands failed while `f` runs,
    /// so that only an unwind out of `f` leaves it failed.
    pub(crate) fn with_saved_decls<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let saved = self.env.save_decls();
        let r = self.guarded(f);
        match r {
            Ok(_) => {
                self.env.restore_decls(saved);
                self.refresh_context(false);
            }
            Err(_) => self.env.discard_decls(saved),
        }
        r
    }
    /// `f` with the input standing failed until it returns, `Ok` or `Err` alike, when the earlier state is back: an
    /// unwind out of `f` leaves the input failed, a return leaves the decision to the caller.
    fn guarded<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let failed = std::mem::replace(&mut self.transaction_failed, true);
        let r = f(self);
        self.transaction_failed = failed;
        r
    }
    /// Join the workers of a batch whose dispatch failed, once each, keeping their stores and large-release flags; their
    /// verdicts are moot, as the batch fails with the spawn error.
    fn join_abandoned(&mut self, dispatched: Vec<Dispatched>) {
        for Dispatched { handle, lease } in dispatched {
            let received = handle.wait().ok();
            // The worker's value or disconnect came: its fork is gone.
            self.t.retire(lease);
            let (_, store, large_release, _, _) = settle_worker_outcome(received);
            self.large_checking_release |= large_release;
            if let Some(store) = store {
                self.stores.push(store);
            }
        }
    }
}

/// Stack of every checking thread; the engine's recursion is bounded.
pub(crate) const STACK_BYTES: usize = 1 << 30;
/// Upper bound of a worker's adaptive live-entry store budget.
pub(crate) const STORE_BYTES: usize = 216 << 20;
/// Base live-entry store budget for typical declarations, sized to keep per-worker
/// hash tables and value arenas cache- and dTLB-resident.
const STORE_BASE_BYTES: usize = 4 << 20;
/// Consecutive small declarations before an elevated adaptive budget halves back toward `STORE_BASE_BYTES`.
const DECAY_STREAK: u32 = 4;
/// Minimum batch size to reorder for worker store locality.
const REORDER_MIN_JOBS: usize = 256;
/// Chunk sizes for contiguous per-worker ranges and tail work-stealing.
const LOCAL_CHUNK: usize = 64;
const STEAL_MAX: usize = 512;

/// A dispatched worker and the lease of its term fork, retired once its handle has delivered.
struct Dispatched {
    handle: checkers::Handle<Outcome>,
    lease: crate::term::TermsLease,
}

struct Batch {
    /// The leases of `env`'s name arenas.
    snapshot: crate::env::SnapshotLease,
    jobs: std::sync::Arc<Vec<Job>>,
    env: std::sync::Arc<Environment>,
    /// The schedule: the original index of each position.
    order: std::sync::Arc<Vec<usize>>,
    reordered: bool,
    store_base: usize,
    store_max: usize,
}

/// Overflow sentinel bit in a 128-bit universe-parameter mask (`0..127` are parameter bits).
const LEVEL_MASK_OVERFLOW: u128 = 1u128 << 127;

#[inline]
fn intern_param_mask(
    table: &mut Vec<u128>,
    ids: &mut FxHashMap<u128, u16>,
    mask: u128,
    fallback: u16,
) -> u16 {
    if let Some(&id) = ids.get(&mask) {
        id
    } else if table.len() < 65_536 {
        let id = table.len() as u16;
        table.push(mask);
        ids.insert(mask, id);
        id
    } else {
        fallback
    }
}

/// Whether the universe levels `us` use only the parameters in `decl_mask`, whether one of their masks overflowed
/// (then the first is `true`), and the union of their parameter masks when all pass.
fn check_level_masks(
    us: &[Level], levels: &crate::arena::Arena<Univ>, masks: &mut NodeMemo<Option<u128>>, ids: &mut FxHashMap<Name, u8>, decl_mask: u128,
) -> (bool, bool, u128) {
    let mut combined = 0u128;
    let mut i = 0;
    while i < us.len() {
        let lm = level_mask_of(levels, masks, ids, us[i]);
        if lm & LEVEL_MASK_OVERFLOW != 0 {
            return (true, true, 0);
        }
        if lm & !decl_mask != 0 {
            return (false, false, 0);
        }
        combined |= lm;
        i += 1;
    }
    (true, false, combined)
}

/// The bit of universe parameter `name` in a level mask, given in the order parameters are first asked for: `None`
/// once 127 are given.
fn level_param_bit_in(ids: &mut FxHashMap<Name, u8>, name: Name) -> Option<u128> {
    if let Some(&bit) = ids.get(&name) {
        return Some(1u128 << bit);
    }
    let next = ids.len();
    if next >= 127 {
        return None;
    }
    let bit = next as u8;
    ids.insert(name, bit);
    Some(1u128 << bit)
}

/// The universe parameters level `l` mentions, as bits of `level_param_bit_in` (bit 127: one without a bit), memoized
/// in `masks` for `l` and the levels it is made of, and for no other level.
fn level_mask_of(levels: &crate::arena::Arena<Univ>, masks: &mut NodeMemo<Option<u128>>, ids: &mut FxHashMap<Name, u8>, l: Level) -> u128 {
    masks.cover(levels.len());
    if let Some(mask) = masks.get(l as usize) {
        return mask;
    }
    let mut todo = vec![l];
    while let Some(&x) = todo.last() {
        if masks.get(x as usize).is_some() {
            todo.pop();
            continue;
        }
        let mask = match levels[x as usize] {
            Univ::Zero => Some(0),
            Univ::Param(p) => Some(level_param_bit_in(ids, p).unwrap_or(LEVEL_MASK_OVERFLOW)),
            Univ::Succ(a) => {
                let ma = masks.get(a as usize);
                if ma.is_none() {
                    todo.push(a);
                }
                ma
            }
            Univ::Max(a, b) | Univ::IMax(a, b) => match (masks.get(a as usize), masks.get(b as usize)) {
                (Some(ma), Some(mb)) => Some(ma | mb),
                (ma, mb) => {
                    if ma.is_none() {
                        todo.push(a);
                    }
                    if mb.is_none() {
                        todo.push(b);
                    }
                    None
                }
            },
        };
        if let Some(mask) = mask {
            masks.replace(x as usize, Some(mask));
            todo.pop();
        }
    }
    masks.get(l as usize).expect("a computed level mask")
}

#[inline]
fn bytes_start_with(bytes: &[u8], prefix: &[u8]) -> bool {
    if bytes.len() < prefix.len() {
        return false;
    }
    let mut i = 0;
    while i < prefix.len() {
        if bytes[i] != prefix[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Strip a leading `_private.<module>.0.` wrapper from `bytes`, returning the starting byte offset.
#[inline]
fn ns_key_start(bytes: &[u8]) -> usize {
    const PRIVATE: &[u8] = b"_private.";
    if !bytes_start_with(bytes, PRIVATE) {
        return 0;
    }
    let mut i = PRIVATE.len();
    while i + 2 < bytes.len() {
        if bytes[i] == b'.' && bytes[i + 1] == b'0' && bytes[i + 2] == b'.' {
            return i + 3;
        }
        i += 1;
    }
    PRIVATE.len()
}

/// Byte offset of the last `.` at or after `start`, or `bytes.len()` if none.
#[inline]
fn ns_key_end(bytes: &[u8], start: usize) -> usize {
    let mut j = bytes.len();
    while j > start {
        j -= 1;
        if bytes[j] == b'.' {
            return j;
        }
    }
    bytes.len()
}

/// Extract the namespace prefix of `s` (everything before its last `.`), stripping any
/// `_private.<module>.0.` wrapper so private helper lemmas sort beside the public
/// declarations in the same namespace. A root-level name without a `.` (e.g. `Nat`,
/// `String`) uses itself as its key so it sorts beside its `Nat.*` / `String.*` methods.
#[inline]
fn ns_key(s: &str) -> &str {
    let bytes = s.as_bytes();
    let start = ns_key_start(bytes);
    let end = ns_key_end(bytes, start);
    &s[start..end]
}

/// Schedule `jobs` grouped by context generation and then in stable lexicographical
/// namespace order (`(generation, ns_key, original_index)`), keeping contiguous
/// mathematical sub-hierarchies together on each worker for `Store` cache locality.
fn ns_lex_order(jobs: &[Job], env: &Environment) -> Vec<usize> {
    let names = env.names();
    let mut keyed: Vec<(u64, &str, usize)> = jobs
        .iter()
        .enumerate()
        .map(|(i, job)| (job.context.generation, ns_key(names[job.decl.name as usize].as_ref()), i))
        .collect();
    keyed.sort_unstable();
    keyed.into_iter().map(|(_, _, i)| i).collect()
}

/// Schedule `jobs` in LIFO topological dependency order so each declaration
/// immediately follows the definitions and shared subterms it depends on.
/// Every edge goes from an earlier job index `j < i` to `i`, so the graph is
/// acyclic and every job is visited exactly once in O(|nodes| + |edges|). Its tables hold the jobs' names and the
/// pages of the nodes their declarations reach, not the store's.
fn reorder_jobs(jobs: &[Job], t: &Terms) -> Vec<usize> {
    let n = jobs.len();
    assert!(n < CHECKED_UNOWNED as usize, "too many queued jobs");
    let mut name_to_job: FxHashMap<Name, u32> = FxHashMap::default();
    for (i, job) in jobs.iter().enumerate() {
        name_to_job.insert(job.decl.name, i as u32);
    }
    let view = t.base_view();
    // The job that reached each node first, plus one: 0 for none.
    let mut owner: NodeMemo<u32> = NodeMemo::default();
    owner.cover(t.node_len());
    let mut dep_stamp = vec![u32::MAX; n];
    let mut in_deg = vec![0u32; n];
    let mut out_deg = vec![0u32; n];
    let mut edges: Vec<(u32, u32)> = Vec::with_capacity(n * 3);
    let mut todo: Vec<Expr> = Vec::with_capacity(256);

    for (i, job) in jobs.iter().enumerate() {
        let iu = i as u32;
        todo.clear();
        todo.push(job.decl.ty);
        if let Some(v) = job.value {
            todo.push(v);
        }
        while let Some(e) = todo.pop() {
            let idx = e as usize;
            let prev = owner.get(idx).wrapping_sub(1);
            if prev == iu {
                continue;
            }
            match view.view_node(e) {
                crate::term::NodeView::Const(name, _) => {
                    owner.replace(idx, iu + 1);
                    let dep = name_to_job.get(&name).copied().unwrap_or(u32::MAX);
                    if dep < iu && dep_stamp[dep as usize] != iu {
                        dep_stamp[dep as usize] = iu;
                        edges.push((dep, iu));
                        in_deg[i] += 1;
                        out_deg[dep as usize] += 1;
                    }
                }
                crate::term::NodeView::Proj(name, _, s) => {
                    if prev != u32::MAX {
                        if prev < iu && dep_stamp[prev as usize] != iu {
                            dep_stamp[prev as usize] = iu;
                            edges.push((prev, iu));
                            in_deg[i] += 1;
                            out_deg[prev as usize] += 1;
                        }
                        continue;
                    }
                    owner.replace(idx, iu + 1);
                    let dep = name_to_job.get(&name).copied().unwrap_or(u32::MAX);
                    if dep < iu && dep_stamp[dep as usize] != iu {
                        dep_stamp[dep as usize] = iu;
                        edges.push((dep, iu));
                        in_deg[i] += 1;
                        out_deg[dep as usize] += 1;
                    }
                    todo.push(s);
                }
                crate::term::NodeView::App(a, b)
                | crate::term::NodeView::Lam(a, b)
                | crate::term::NodeView::Pi(a, b) => {
                    if prev != u32::MAX {
                        if prev < iu && dep_stamp[prev as usize] != iu {
                            dep_stamp[prev as usize] = iu;
                            edges.push((prev, iu));
                            in_deg[i] += 1;
                            out_deg[prev as usize] += 1;
                        }
                        continue;
                    }
                    owner.replace(idx, iu + 1);
                    todo.push(a);
                    todo.push(b);
                }
                crate::term::NodeView::Let(a, v, b) => {
                    if prev != u32::MAX {
                        if prev < iu && dep_stamp[prev as usize] != iu {
                            dep_stamp[prev as usize] = iu;
                            edges.push((prev, iu));
                            in_deg[i] += 1;
                            out_deg[prev as usize] += 1;
                        }
                        continue;
                    }
                    owner.replace(idx, iu + 1);
                    todo.push(a);
                    todo.push(v);
                    todo.push(b);
                }
                _ => {}
            }
        }
    }
    drop(owner);
    drop(name_to_job);
    drop(dep_stamp);
    drop(todo);

    kahn_lifo_order(n, edges, in_deg, out_deg)
}

fn kahn_lifo_order(
    n: usize,
    edges: Vec<(u32, u32)>,
    in_deg: Vec<u32>,
    out_deg: Vec<u32>,
) -> Vec<usize> {
    let mut offsets = vec![0usize; n + 1];
    for i in 0..n {
        offsets[i + 1] = offsets[i] + out_deg[i] as usize;
    }
    drop(out_deg);
    kahn_lifo_from_offsets(n, edges, in_deg, offsets)
}

fn kahn_lifo_from_offsets(
    n: usize,
    edges: Vec<(u32, u32)>,
    mut in_deg: Vec<u32>,
    offsets: Vec<usize>,
) -> Vec<usize> {
    // Build CSR adjacency list of dependents.
    let mut cursor = offsets[..n].to_vec();
    let mut targets = vec![0u32; edges.len()];
    for (dep, user) in edges {
        let pos = cursor[dep as usize];
        cursor[dep as usize] = pos + 1;
        targets[pos] = user;
    }
    drop(cursor);

    // LIFO Kahn's topological sort: push in reverse order so earlier jobs pop first.
    let mut stack = Vec::with_capacity(n);
    for i in (0..n).rev() {
        if in_deg[i] == 0 {
            stack.push(i as u32);
        }
    }
    let mut order = Vec::with_capacity(n);
    while let Some(u) = stack.pop() {
        order.push(u as usize);
        let start = offsets[u as usize];
        let end = offsets[u as usize + 1];
        for &v in targets[start..end].iter().rev() {
            let d = &mut in_deg[v as usize];
            *d -= 1;
            if *d == 0 {
                stack.push(v);
            }
        }
    }
    assert_eq!(order.len(), n, "dependency order must include every job");
    order
}

/// What a worker yields: its first error, keyed by the failing job's original
/// submission index, its value store, whether it released an oversized store,
/// whether a check panicked (the error then stands for the panic), and the
/// schedule positions it checked successfully.
type Outcome = (std::result::Result<(), (usize, crate::error::Error)>, Store, bool, bool, Coverage);

/// Schedule positions, as intervals `[start, end)` of a batch's order.
type Coverage = Vec<(usize, usize)>;

/// Add schedule position `position` to `covered`, extending its last interval when it ends there.
fn cover(covered: &mut Coverage, position: usize) {
    match covered.last_mut() {
        Some((_, end)) if *end == position => *end += 1,
        _ => covered.push((position, position + 1)),
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum StoreAction {
    Keep,
    Clear,
    Release,
}

struct CheckingBudget {
    base: usize,
    max: usize,
    bytes: usize,
    small_streak: u32,
    large_release: bool,
}

impl CheckingBudget {
    fn new(base: usize, max: usize) -> Self {
        Self {
            base,
            max: max.max(base),
            bytes: base,
            small_streak: 0,
            large_release: false,
        }
    }

    fn decide(&mut self, live_before: usize, live_size: usize, cap_size: usize) -> StoreAction {
        let delta = live_size.saturating_sub(live_before);
        let doubled = delta.saturating_mul(2);
        if doubled > self.bytes {
            self.bytes = doubled.min(self.max);
            self.small_streak = 0;
        } else if delta > self.base / 2 {
            self.small_streak = 0;
        } else {
            self.small_streak = self.small_streak.saturating_add(1);
            if self.bytes > self.base && self.small_streak >= DECAY_STREAK {
                self.bytes = (self.bytes / 2).max(self.base);
                self.small_streak = 0;
            }
        }
        let oversized = cap_size > self.bytes.saturating_mul(3);
        self.large_release |= oversized;
        if oversized {
            StoreAction::Release
        } else if live_size > self.bytes {
            StoreAction::Clear
        } else {
            StoreAction::Keep
        }
    }
}

struct Job {
    decl: std::sync::Arc<Decl>,
    value: Option<Expr>,
    theorem: bool,
    /// The limits of the check that declared it, which apply on the thread that checks it.
    limits: crate::limits::Limits,
    /// The spelling context of its check: the declarations installed before it, as the module view routed them.
    context: std::sync::Arc<crate::synthetic::Context>,
}
/// The outcome a worker handle `received` (`None` when the worker died): its failure, by original job index, the store
/// to keep, whether it took a large release, whether it stands for a panic or a dead worker, and the schedule
/// positions it checked (none for a dead worker).
fn settle_worker_outcome(
    received: Option<Outcome>,
) -> (Option<(usize, crate::error::Error)>, Option<Store>, bool, bool, Coverage) {
    match received {
        Some((r, store, large_release, panicked, covered)) => (r.err(), Some(store), large_release, panicked, covered),
        None => (Some((0, crate::error::Error::Internal("worker panic".into()))), None, false, true, Vec::new()),
    }
}

/// Keep in `slot` the failure of the smaller original index, the earlier one of equals.
fn keep_earliest(slot: &mut Option<(usize, crate::error::Error)>, failure: (usize, crate::error::Error)) {
    if slot.as_ref().is_none_or(|(best, _)| failure.0 < *best) {
        *slot = Some(failure);
    }
}

/// Where a worker gets the ranges of schedule positions it checks.
trait Ranges {
    fn next_range(&mut self) -> Option<(usize, usize)>;
}

/// The whole schedule, in chunks from the front, for a batch's only worker.
struct Cursor {
    next: usize,
    end: usize,
}

impl Ranges for Cursor {
    fn next_range(&mut self) -> Option<(usize, usize)> {
        if self.next == self.end {
            return None;
        }
        let start = self.next;
        self.next += (self.end - start).min(LOCAL_CHUNK);
        Some((start, self.next))
    }
}

/// The queues the workers of a batch share, from which worker `worker_id` claims (`claim_range`).
struct Shared<'q> {
    queues: &'q [std::sync::Mutex<(usize, usize)>],
    worker_id: usize,
}

impl Ranges for Shared<'_> {
    fn next_range(&mut self) -> Option<(usize, usize)> {
        claim_range(self.queues, self.worker_id)
    }
}

/// The next range of schedule positions worker `worker_id` checks: a chunk from the front of its own queue, else the
/// back half (at most `STEAL_MAX`) of the fullest other queue, the first of equals; `None` once every queue is empty.
/// Each queue's guard is released through `page_cache::unlock` as soon as it is read or written back, so no two are held
/// at once.
fn claim_range(
    queues: &[std::sync::Mutex<(usize, usize)>],
    worker_id: usize,
) -> Option<(usize, usize)> {
    use crate::storage::page_cache::unlock;
    use std::sync::PoisonError;
    let mut own = queues[worker_id].lock().unwrap_or_else(PoisonError::into_inner);
    if own.0 < own.1 {
        let take = (own.1 - own.0).min(LOCAL_CHUNK);
        let s = own.0;
        own.0 += take;
        unlock(own);
        return Some((s, s + take));
    }
    unlock(own);
    let (best_idx, best_rem) = fullest(queues, worker_id, 0, 0, 0);
    if best_rem == 0 {
        return None;
    }
    let mut q = queues[best_idx].lock().unwrap_or_else(PoisonError::into_inner);
    let rem = q.1 - q.0;
    if rem == 0 {
        unlock(q);
        return None;
    }
    let steal = (rem / 2).clamp(1, STEAL_MAX).min(rem);
    let e = q.1;
    q.1 -= steal;
    unlock(q);
    Some((e - steal, e))
}

/// The first of the fullest queues from `idx` on other than `worker_id`'s, against the fullest `(best_idx, best_rem)`
/// before `idx`: `(best_idx, best_rem)` when none is fuller. Each queue is read through `remaining`.
fn fullest(
    queues: &[std::sync::Mutex<(usize, usize)>],
    worker_id: usize,
    idx: usize,
    best_idx: usize,
    best_rem: usize,
) -> (usize, usize) {
    if idx >= queues.len() {
        return (best_idx, best_rem);
    }
    if idx != worker_id {
        let rem = remaining(queues, idx);
        if rem > best_rem {
            return fullest(queues, worker_id, idx + 1, idx, rem);
        }
    }
    fullest(queues, worker_id, idx + 1, best_idx, best_rem)
}

/// The positions left in queue `idx`, read under its guard, which is released through `page_cache::unlock`.
fn remaining(queues: &[std::sync::Mutex<(usize, usize)>], idx: usize) -> usize {
    let guard = queues[idx].lock().unwrap_or_else(std::sync::PoisonError::into_inner);
    let rem = guard.1 - guard.0;
    crate::storage::page_cache::unlock(guard);
    rem
}

/// Check the ranges `ranges` gives until none is left, recording in `progress.at` the original index of each range's
/// first job and in `covered` the positions checked; the term storage and store come back with the verdict.
fn worker_loop(
    mut terms: Terms,
    env: &Environment,
    mut store: Store,
    jobs: &[Job],
    order: &[usize],
    ranges: &mut impl Ranges,
    base: crate::term::TermsCheckpoint,
    progress: &mut Progress,
    covered: &mut Coverage,
) -> (Terms, Store, std::result::Result<(), (usize, crate::error::Error)>) {
    while let Some(range) = ranges.next_range() {
        progress.at = order[range.0];
        let r;
        (terms, store, r) = check_positions(terms, env, store, jobs, order, range, covered, base, &mut progress.budget);
        if r.is_err() {
            return (terms, store, r);
        }
    }
    (terms, store, Ok(()))
}

/// What a worker's run keeps across a panic in it: the original index of the first job of the range it is in, and
/// its store budget with the large-release flag.
struct Progress {
    at: usize,
    budget: CheckingBudget,
}

/// What a worker's run owns: its term storage, store and range source, and what it checks.
struct WorkerState<'a, R> {
    terms: Terms,
    store: Store,
    ranges: R,
    env: &'a Environment,
    jobs: &'a [Job],
    order: &'a [usize],
    base: crate::term::TermsCheckpoint,
}

/// `f(state, out)`, or `Err(())` when it panics; `out` keeps what `f` wrote to it before.
fn catch_worker<S, O, R, F: FnOnce(S, &mut O) -> R>(state: S, out: &mut O, f: F) -> std::result::Result<R, ()> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || f(state, out))).map_err(|_| ())
}

/// A worker's checking, run under [`catch_worker`]: its verdict, its store and the schedule positions it checked.
fn worker_run<R: Ranges>(
    mut state: WorkerState<'_, R>,
    progress: &mut Progress,
) -> (std::result::Result<(), (usize, crate::error::Error)>, Store, Coverage) {
    let mut covered = Vec::new();
    let (_, store, r) = worker_loop(
        state.terms,
        state.env,
        state.store,
        state.jobs,
        state.order,
        &mut state.ranges,
        state.base,
        progress,
        &mut covered,
    );
    (r, store, covered)
}

/// A checking worker's run as a checking thread takes it (`checkers::run`): a fork of the terms, a pooled store, the
/// batch's checking environment, jobs and schedule, the worker's share of the schedule and its store's budget
/// (`worker_entry`).
struct Work {
    terms: Terms,
    env: std::sync::Arc<Environment>,
    store: Store,
    jobs: std::sync::Arc<Vec<Job>>,
    order: std::sync::Arc<Vec<usize>>,
    share: Share,
    budget: (usize, usize),
}

/// The positions of a batch's schedule a worker checks.
enum Share {
    /// All of them, for a batch's only worker (`Cursor`).
    Whole,
    /// Those the worker claims from the queues the batch's workers share (`Shared`): the queues and its index.
    Queues(std::sync::Arc<Vec<std::sync::Mutex<(usize, usize)>>>, usize),
}

impl Work {
    /// Check the worker's share of the schedule: its outcome, and whether no check panicked (`worker_entry`).
    fn run(self) -> (Outcome, bool) {
        let Work { terms, env, store, jobs, order, share, budget } = self;
        match share {
            Share::Whole => worker_entry(terms, &env, store, &jobs, &order, Cursor { next: 0, end: order.len() }, budget),
            Share::Queues(queues, worker_id) => {
                worker_entry(terms, &env, store, &jobs, &order, Shared { queues: &queues, worker_id }, budget)
            }
        }
    }
}

/// A checking worker's whole run over the ranges `ranges` gives: its outcome, and whether no check panicked (a panic is
/// reported at the original index of the range it occurred in, with a fresh store and no positions).
fn worker_entry(
    terms: Terms,
    env: &Environment,
    store: Store,
    jobs: &[Job],
    order: &[usize],
    ranges: impl Ranges,
    (store_base, store_max): (usize, usize),
) -> (Outcome, bool) {
    let base = terms.checkpoint();
    let mut progress = Progress { at: 0, budget: CheckingBudget::new(store_base, store_max) };
    let state = WorkerState { terms, store, ranges, env, jobs, order, base };
    match catch_worker(state, &mut progress, worker_run) {
        Ok((r, store, covered)) => ((r, store, progress.budget.large_release, false, covered), true),
        Err(()) => {
            let failure = Err((progress.at, crate::error::Error::Internal("worker panic".into())));
            ((failure, Store::default(), progress.budget.large_release, true, Vec::new()), false)
        }
    }
}

/// Check the jobs at schedule positions `start..end` of `order` on one worker, in order, adding each position checked to
/// `covered`; the first failure ends the run. The term storage and store come back with the verdict.
fn check_positions(
    mut t: Terms,
    env: &Environment,
    mut store: Store,
    jobs: &[Job],
    order: &[usize],
    (start, end): (usize, usize),
    covered: &mut Coverage,
    base: crate::term::TermsCheckpoint,
    budget: &mut CheckingBudget,
) -> (Terms, Store, std::result::Result<(), (usize, crate::error::Error)>) {
    let mut position = start;
    while position < end {
        let orig_idx = order[position];
        let r;
        (t, store, r) = check_one(t, env, store, &jobs[orig_idx], base, budget);
        if let Err(e) = r {
            return (t, store, Err((orig_idx, e)));
        }
        cover(covered, position);
        position += 1;
    }
    (t, store, Ok(()))
}

/// Check `job` on the term storage and store a worker owns, which it hands back with the verdict, clearing the store
/// (and the terms added since `base`) when the check left it over its budget or left terms above `base`.
fn check_one(
    t: Terms,
    env: &Environment,
    store: Store,
    job: &Job,
    base: crate::term::TermsCheckpoint,
    budget: &mut CheckingBudget,
) -> (Terms, Store, Result<()>) {
    let live_before = store.live_size();
    let (mut t, mut store, r) = check_job(t, env, store, job);
    let cap_size = store.size();
    let live_size = store.live_size();
    let action = budget.decide(live_before, live_size, cap_size);
    if let Err(e) = r {
        // The diagnostic owns its syntax. A failed check leaves no store to keep.
        return (t, Store::default(), Err(e.context(&env.names()[job.decl.name as usize])));
    }
    match action {
        StoreAction::Release => {
            store.release_values();
            t.rewind(base);
        }
        StoreAction::Clear => {
            store.clear();
            t.rewind(base);
        }
        StoreAction::Keep => {
            if t.checkpoint() != base {
                store.clear();
                t.rewind(base);
            }
        }
    }
    (t, store, Ok(()))
}

/// Mark the original indices covered by `covered` in `seen`, returning the number of newly
/// marked unique jobs, or `None` if an interval leaves the schedule or covers a job twice.
fn covered_indices(order: &[usize], covered: &[(usize, usize)], seen: &mut [bool]) -> Option<usize> {
    let mut count = 0usize;
    for &(start, end) in covered {
        if start > end || end > order.len() {
            return None;
        }
        for &orig_idx in &order[start..end] {
            let Some(slot) = seen.get_mut(orig_idx) else {
                return None;
            };
            if std::mem::replace(slot, true) {
                return None;
            }
            count += 1;
        }
    }
    Some(count)
}

/// What the cold re-check owns: its term storage and store, and the batch it checks again.
struct RecheckState<'a> {
    terms: Terms,
    store: Store,
    batch: &'a Batch,
    seen: &'a [bool],
    before: usize,
    base: crate::term::TermsCheckpoint,
}

/// The cold re-check, run under [`catch_worker`]: check again, in submission order, each job before `before` that no
/// worker covered, recording in `progress.at` the one being checked; its first failure and its store.
fn recheck_run(mut state: RecheckState<'_>, progress: &mut Progress) -> (Option<(usize, crate::error::Error)>, Store) {
    let mut orig_idx = 0;
    while orig_idx < state.before {
        if !state.seen[orig_idx] {
            progress.at = orig_idx;
            let job = &state.batch.jobs[orig_idx];
            let (t, store, r) = check_one(state.terms, &state.batch.env, state.store, job, state.base, &mut progress.budget);
            state.terms = t;
            state.store = store;
            if let Err(e) = r {
                return (Some((orig_idx, e)), state.store);
            }
        }
        orig_idx += 1;
    }
    (None, state.store)
}

fn check_job(
    t: Terms,
    env: &Environment,
    store: Store,
    job: &Job,
) -> (Terms, Store, Result<()>) {
    #[cfg(test)]
    tests::panic_probe(env, job);
    #[cfg(test)]
    let before = store.generation();
    // A store's values may depend on how spellings resolve, so it serves the jobs of one context generation.
    let store = store.for_context(&job.context);
    #[cfg(test)]
    tests::store_probe(env, job, before, &store);
    crate::check::check_declaration(t, env, &job.context, store, &job.decl, job.value, job.theorem, job.limits)
}

/// Validate a reserved declaration's signature without keeping the expected signature's temporary nodes or levels.
fn validate_signature(t: &mut Terms, env: &Environment, context: &crate::synthetic::Context, decl: &Decl) -> Result<()> {
    let base = t.checkpoint();
    let result = crate::builtins::validate(t, env, context, decl);
    if t.checkpoint() != base {
        t.rewind(base);
    }
    result
}

#[path = "parse/transaction.rs"]
mod transaction;
#[path = "artifact/mod.rs"]
pub mod artifact;
#[path = "parse/views.rs"]
mod views;
#[path = "parse/query.rs"]
mod query;
#[path = "parse/pages.rs"]
pub(crate) mod pages;
#[path = "parse/checkers.rs"]
mod checkers;
pub use checkers::{pool as checker_pool, Checkers};
pub use transaction::Checkpoint;
pub(crate) use views::COPY;

#[cfg(test)]
include!("../tests/unit/parse.rs");
