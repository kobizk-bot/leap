//! The IR interpreter.
//!
//! Every function of the loaded IR has an id. A function runs from its IR, decoded on first call, or as a
//! primitive: a Rust function registered under the Lean name, which replaces externs (Lean's C runtime)
//! and any function the host takes over (the engine's boundary). Values are pointer-sized words in a
//! frame per call: objects, or scalars of the IR's unboxed types. Reference counting follows the IR's
//! explicit `inc`/`dec`; a primitive receives its arguments with the ownership its declaration states.
use crate::ir::*;
use crate::prog::*;
use crate::name::{NameKey, NameMap, NameRef};
use crate::obj::*;
use crate::views::NameView;
use rustc_hash::FxHashMap;
use std::rc::Rc;

/// A failure of interpretation itself (a missing function or primitive), as opposed to a Lean exception.
#[derive(Debug)]
pub struct Trap(pub String);
pub type R<T> = Result<T, Trap>;

/// Whether block `b` calls `g`.
fn calls(b: &Block, g: u32) -> bool {
    b.instrs.iter().any(|i| matches!(i, Instr::VDecl(_, _, Expr::Fap(h, _) | Expr::Pap(h, _)) if *h == g))
        || matches!(&*b.term, Term::Case(_, _, _, alts) if alts.iter().any(|(_, _, b)| calls(b, g)))
}

/// The most parameters a primitive with an inline form has (erased ones included).
const INLINE_ARGS: usize = 6;

pub fn trap<T>(s: impl Into<String>) -> R<T> {
    Err(Trap(s.into()))
}

impl<H: Host> Rt<H> {
    /// The innermost IR functions currently running, without changing the live call stack.
    pub fn current_frames(&self) -> String {
        self.frames.iter().rev().take(8).map(|&f| self.name_of(f)).collect::<Vec<_>>().join(" < ")
    }

    /// The innermost IR functions of the last trap, and reset the record.
    pub fn trap_frames(&mut self) -> String {
        let frames = std::mem::take(&mut self.trapped_frames);
        let mut fs: Vec<String> = frames.iter().rev().map(|&f| self.name_of(f)).collect();
        if self.trace_frames {
            eprintln!("[frames] {}", fs.join(" < "));
        }
        fs.truncate(8);
        fs.join(" < ")
    }

    fn unwind_frames(&mut self, base: usize, failed: bool) {
        if failed && self.trapped_frames.is_empty() {
            self.trapped_frames.clone_from(&self.frames);
        }
        self.frames.truncate(base);
    }
}

pub type Prim<H> = fn(&mut Rt<H>, &[u64]) -> R<u64>;

/// How a call from IR runs a function. (`rc-check` builds call through [`Rt::call`], which checks borrowed arguments.)
#[cfg_attr(feature = "rc-check", allow(dead_code))]
pub(crate) enum Entry<H: Host> {
    /// Through [`Rt::call`].
    Slow,
    /// From its body.
    Ir(&'static Prog),
    /// A primitive, with the arguments it receives owned and the interpreter releases after it (bit `i` for argument
    /// `i`).
    Prim(Prim<H>, u64),
    /// A constant's persistent value, once computed.
    Const(u64),
    /// A constant's shared value, kept alive by a permanent reference and retained for each caller.
    ConstShared(u64),
    /// Native code, through its adapter.
    Native(crate::native::NativeFn),
}

const ENTRY_CHUNK: usize = 16;

/// Two-level chunked entry dispatch table so untouched imported functions default to `Entry::Slow` without
/// allocating dense per-function storage.
struct Entries<H: Host> {
    len: usize,
    slow: Entry<H>,
    chunks: Vec<Option<Box<[Entry<H>; ENTRY_CHUNK]>>>,
}

impl<H: Host> Entries<H> {
    fn new() -> Self {
        Self { len: 0, slow: Entry::Slow, chunks: Vec::new() }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn resize_slow(&mut self, len: usize) {
        self.len = len;
        let nchunks = len.div_ceil(ENTRY_CHUNK);
        if self.chunks.len() < nchunks {
            self.chunks.resize_with(nchunks, || None);
        }
    }

    #[inline]
    fn push(&mut self, value: Entry<H>) {
        let id = self.len;
        self.len += 1;
        let c = id / ENTRY_CHUNK;
        if c >= self.chunks.len() {
            self.chunks.push(None);
        }
        if !matches!(value, Entry::Slow) {
            self[id] = value;
        }
    }

    fn shrink_to_fit(&mut self) {
        self.chunks.shrink_to_fit();
    }

    #[inline]
    fn set_slow(&mut self, id: usize) {
        if let Some(Some(chunk)) = self.chunks.get_mut(id / ENTRY_CHUNK) {
            chunk[id % ENTRY_CHUNK] = Entry::Slow;
        }
    }

    #[inline(always)]
    fn get_copy(&self, id: usize) -> Entry<H> {
        match self.chunks.get(id / ENTRY_CHUNK) {
            Some(Some(chunk)) => chunk[id % ENTRY_CHUNK],
            _ => Entry::Slow,
        }
    }

    #[inline]
    fn get(&self, id: usize) -> Option<&Entry<H>> {
        if id >= self.len {
            return None;
        }
        match self.chunks.get(id / ENTRY_CHUNK) {
            Some(Some(chunk)) => Some(&chunk[id % ENTRY_CHUNK]),
            _ => Some(&self.slow),
        }
    }

    fn iter_non_slow(&self, limit: usize) -> impl Iterator<Item = (usize, Entry<H>)> + '_ {
        let max_chunks = limit.div_ceil(ENTRY_CHUNK).min(self.chunks.len());
        self.chunks[..max_chunks].iter().enumerate().flat_map(move |(ci, slot)| {
            let base = ci * ENTRY_CHUNK;
            let count = (limit - base).min(ENTRY_CHUNK);
            slot.as_deref()
                .into_iter()
                .flat_map(move |chunk| chunk[..count].iter().enumerate().map(move |(o, &e)| (base + o, e)))
        })
    }
}

impl<H: Host> std::ops::Index<usize> for Entries<H> {
    type Output = Entry<H>;
    #[inline(always)]
    fn index(&self, id: usize) -> &Entry<H> {
        debug_assert!(id < self.len);
        match &self.chunks[id / ENTRY_CHUNK] {
            Some(chunk) => &chunk[id % ENTRY_CHUNK],
            None => &self.slow,
        }
    }
}

impl<H: Host> std::ops::IndexMut<usize> for Entries<H> {
    #[inline(always)]
    fn index_mut(&mut self, id: usize) -> &mut Entry<H> {
        debug_assert!(id < self.len);
        let chunk = self.chunks[id / ENTRY_CHUNK].get_or_insert_with(|| Box::new([Entry::Slow; ENTRY_CHUNK]));
        &mut chunk[id % ENTRY_CHUNK]
    }
}

/// Imported constant values after their initializers have run in the owner runtime.
/// Object values are persistent or shared with a permanent reference in the owner runtime.
#[derive(Clone)]
pub struct InitializedConstants {
    imported: usize,
    directory_key: Option<blake3::Hash>,
    values: Vec<(u32, usize, InitializedValue)>,
    roots: Vec<Obj>,
}

#[derive(Clone, Copy)]
enum InitializedValue {
    Persistent(u64),
    Shared(u64),
}

impl InitializedValue {
    fn entry<H: Host>(self) -> Entry<H> {
        match self {
            Self::Persistent(v) => Entry::Const(v),
            Self::Shared(v) => Entry::ConstShared(v),
        }
    }
}

// SAFETY: `initialized_value` accepts only persistent or shared object values. Persistent
// reference cells synchronize reads and writes when another runtime accesses them.
unsafe impl Send for InitializedConstants {}

impl<H: Host> Clone for Entry<H> {
    fn clone(&self) -> Self {
        *self
    }
}
impl<H: Host> Copy for Entry<H> {}

/// The words before a callee's frame that say where its call returns to.
#[cfg_attr(feature = "rc-check", allow(dead_code))]
const RET: u32 = 4;

enum WideFlow { Next, Jump(u32), Ret(u64) }

macro_rules! rt_sl {
    ($args:expr, $a:expr, $n:expr) => {{
        // SAFETY: `flatten` emits `(a, n)` slices within `p.args`.
        #[allow(unused_unsafe)]
        let s = unsafe { std::slice::from_raw_parts(($args).add($a as usize), $n as usize) };
        s
    }};
}
macro_rules! rt_fval {
    ($fp:expr, $x:expr) => {{
        // SAFETY: `flatten` allocates `p.nvars` frame slots at `fp` covering every variable index `$x`.
        #[allow(unused_unsafe)]
        let v: u64 = unsafe { *($fp).add($x as usize) };
        v
    }};
}
macro_rules! rt_ref_at {
    ($fp:expr, $x:expr) => {{
        // SAFETY: variable `$x` in `fp` holds a live Lean value for this instruction.
        #[allow(unused_unsafe)]
        let r: Ref<'_> = unsafe { Ref::from_word(*($fp).add($x as usize)) };
        r
    }};
}
macro_rules! rt_obj_at {
    ($fp:expr, $x:expr) => {{
        // SAFETY: variable `$x` in `fp` holds an owned Lean value consumed (or exclusively mutated) by this instruction.
        #[allow(unused_unsafe)]
        let o: Obj = unsafe { Obj::from_word(*($fp).add($x as usize)) };
        o
    }};
}
macro_rules! rt_wr {
    ($fp:expr, $x:expr, $v:expr) => {{
        let v = $v;
        // SAFETY: `flatten` allocates `p.nvars` frame slots at `fp` covering variable index `$x`.
        #[allow(unused_unsafe)]
        unsafe { *($fp).add($x as usize) = v }
    }};
}
macro_rules! rt_table_at {
    ($tables:expr, $idx:expr) => {{
        // SAFETY: `flatten` sizes each branch table in `p.tables` for every index read here.
        #[allow(unused_unsafe)]
        unsafe { *($tables).add($idx) }
    }};
}

/// Argument words of a call, on the Rust stack up to `INLINE` of them.
const INLINE: usize = 12;
/// Supply a saturated closure's captures and new arguments, transferring its owned captures.
#[inline(always)]
fn with_closure_args<T>(c: Obj, append: impl FnOnce(&mut [u64]), k: impl FnOnce(&[u64]) -> T) -> T {
    let (_, arity, fixed) = c.borrow().closure_info().expect("a closure");
    if arity <= INLINE {
        let mut local = [0u64; INLINE];
        c.take_closure_captures(&mut local[..fixed]);
        append(&mut local[fixed..arity]);
        k(&local[..arity])
    } else {
        let mut heap = vec![0u64; arity];
        c.take_closure_captures(&mut heap[..fixed]);
        append(&mut heap[fixed..arity]);
        k(&heap)
    }
}
/// `k` of the values of arguments `a`, variables of the frame at `fp`.
///
/// # Safety
/// Every index in `a` must lie within the live frame at `fp`.
#[inline(always)]
unsafe fn with_vals<T>(fp: *mut u64, a: &[u32], k: impl FnOnce(&[u64]) -> T) -> T {
    if a.len() <= INLINE {
        let mut b = [std::mem::MaybeUninit::<u64>::uninit(); INLINE];
        // SAFETY: caller guarantees every index in `a` is within the frame at `fp`, and `a.len() <= INLINE`.
        // `copy_args` initializes the first `a.len()` words of `b`.
        let slice = unsafe {
            let ptr = b.as_mut_ptr() as *mut u64;
            copy_args(ptr, fp, a);
            std::slice::from_raw_parts(ptr, a.len())
        };
        k(slice)
    } else {
        // SAFETY: caller guarantees every index in `a` is within the frame at `fp`.
        let v: Vec<u64> = a.iter().map(|&a| unsafe { val(fp, a) }).collect();
        k(&v)
    }
}

/// Write the values of arguments `a` (variables of the frame at `fp`) to the first variables of the frame at `nfp`.
///
/// # Safety
/// `nfp` must be valid for `a.len()` writes and every index in `a` must lie within the live frame at `fp`.
#[cfg_attr(feature = "rc-check", allow(dead_code))]
#[inline(always)]
unsafe fn copy_args(nfp: *mut u64, fp: *mut u64, a: &[u32]) {
    // SAFETY: caller guarantees `nfp` has room for `a.len()` words and every index in `a` is valid in `fp`.
    unsafe {
        macro_rules! cp {
            ($($i:literal)*) => {{ $(*nfp.add($i) = val(fp, *a.get_unchecked($i));)* }};
        }
        match a.len() {
            0 => {}
            1 => cp!(0),
            2 => cp!(0 1),
            3 => cp!(0 1 2),
            4 => cp!(0 1 2 3),
            5 => cp!(0 1 2 3 4),
            6 => cp!(0 1 2 3 4 5),
            7 => cp!(0 1 2 3 4 5 6),
            8 => cp!(0 1 2 3 4 5 6 7),
            _ => {
                for (i, &y) in a.iter().enumerate() {
                    *nfp.add(i) = val(fp, y);
                }
            }
        }
    }
}

/// # Safety
/// `a` must be a valid variable index in the live frame at `fp`.
#[inline(always)]
unsafe fn val(fp: *mut u64, a: u32) -> u64 {
    // SAFETY: caller guarantees `a` is within the live frame at `fp`.
    unsafe { *fp.add(a as usize) }
}

/// The frames of the functions running from IR: a reserved region, so that frames stay in place. Each task's fiber
/// has one ([`crate::tasks`]).
pub(crate) struct Stack {
    base: *mut u64,
    /// Words in use, and reserved.
    top: usize,
    cap: usize,
}

impl Stack {
    pub(crate) fn new() -> Stack {
        let cap = if cfg!(miri) { 1usize << 16 } else { 1usize << 27 };
        let flags = if cfg!(miri) {
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS
        } else {
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE
        };
        // SAFETY: anonymous private mapping of `cap * 8` bytes; checked against `MAP_FAILED` below.
        let base = unsafe { libc::mmap(std::ptr::null_mut(), cap * 8, libc::PROT_READ | libc::PROT_WRITE, flags, -1, 0) };
        assert!(base != libc::MAP_FAILED, "reserving the interpreter's stack");
        Stack { base: base as *mut u64, top: 0, cap }
    }
    /// A stack with no room, the place of one a fiber took.
    pub(crate) fn none() -> Stack {
        Stack { base: std::ptr::null_mut(), top: 0, cap: 0 }
    }
    /// Release the frames and the pages they touched, keeping the reservation.
    pub(crate) fn release(&mut self) {
        self.top = 0;
        if !self.base.is_null() {
            #[cfg(not(miri))]
            // SAFETY: `self.base..self.base + self.cap * 8` is our exclusive `mmap` reservation with no live frames (`top == 0`).
            unsafe { libc::madvise(self.base as *mut libc::c_void, self.cap * 8, libc::MADV_DONTNEED) };
        }
    }
    /// A frame of `n` variables.
    #[inline(always)]
    fn push(&mut self, n: u32) -> R<*mut u64> {
        if self.top + n as usize > self.cap {
            crate::segv::stack_overflow();
        }
        // SAFETY: `self.top + n <= self.cap` within the `mmap` reservation at `self.base`.
        let fp = unsafe { self.base.add(self.top) };
        self.top += n as usize;
        Ok(fp)
    }
    /// A frame for body `p` after `extra` words, its erased-argument variable set.
    #[inline(always)]
    fn frame(&mut self, p: &Prog, extra: u32) -> R<*mut u64> {
        let base = self.push(p.nvars + extra)?;
        // SAFETY: `push` reserved `extra + p.nvars` words starting at `base`; `fp` skips the `extra` return words.
        let fp = unsafe { base.add(extra as usize) };
        if p.erased {
            // SAFETY: `p.erased` guarantees `p.nvars >= 1` and slot `p.nvars - 1` is the erased variable.
            unsafe { *fp.add(p.nvars as usize - 1) = bx(0) as u64 };
        }
        Ok(fp)
    }
    /// Release the frames from `fp` on.
    #[inline(always)]
    fn pop(&mut self, fp: *mut u64) {
        self.top = (fp as usize - self.base as usize) / 8;
    }
}

impl Drop for Stack {
    fn drop(&mut self) {
        if !self.base.is_null() {
            // SAFETY: `self.base..self.base + self.cap * 8` was mapped by `Stack::new` and is unmapped once on drop.
            unsafe { libc::munmap(self.base as *mut libc::c_void, self.cap * 8) };
        }
    }
}

/// Every `every` calls, the clock's advance since the last sample is charged to each function on the stack
/// (inclusive) and to the innermost one (self).
pub struct Profile {
    /// Dispatched calls while profiling, excluding inlined operations.
    pub calls: u64,
    pub every: u64,
    pub clock: fn() -> u64,
    last: u64,
    /// Totals indexed by the runtime's dense function IDs.
    pub incl: Vec<u64>,
    pub own: Vec<u64>,
    /// Calls of each host function.
    pub host_calls: Vec<u64>,
    seen: Vec<u64>,
    sample_id: u64,
}

impl Profile {
    pub fn new(every: u64, clock: fn() -> u64) -> Profile {
        Profile { calls: 0, every, clock, last: clock(), incl: Vec::new(), own: Vec::new(), host_calls: Vec::new(), seen: Vec::new(), sample_id: 0 }
    }
    fn call(&mut self, frames: &[u32]) {
        self.calls += 1;
        if self.calls % self.every == 0 { self.sample(frames); }
    }
    fn sample(&mut self, frames: &[u32]) {
        let now = (self.clock)();
        // The clock steps back when instructions are excluded after the fact: nothing is charged then.
        let d = now.saturating_sub(self.last);
        self.last = now;
        if d == 0 { return; }
        self.sample_id = self.sample_id.wrapping_add(1);
        if self.sample_id == 0 {
            self.seen.fill(0);
            self.sample_id = 1;
        }
        for &f in frames {
            let f = f as usize;
            if f >= self.seen.len() {
                let len = (f + 1).next_power_of_two();
                self.seen.resize(len, 0);
                self.incl.resize(len, 0);
                self.own.resize(len, 0);
            }
            if self.seen[f] != self.sample_id {
                self.seen[f] = self.sample_id;
                self.incl[f] += d;
            }
        }
        if let Some(&f) = frames.last() {
            self.own[f as usize] += d;
        }
        // Keep the attribution work out of the next sample.
        self.last = (self.clock)();
    }
    /// Entry into host function `f` from `frames`: what ran before it is charged to the callers.
    fn enter_host(&mut self, frames: &[u32], f: u32) {
        self.sample(frames);
        let f = f as usize;
        if f >= self.host_calls.len() { self.host_calls.resize((f + 1).next_power_of_two(), 0); }
        self.host_calls[f] += 1;
    }
    /// Restart the clock (after time spent outside the interpreter).
    pub fn reset(&mut self) {
        self.last = (self.clock)();
    }
}

/// Instruction attribution at IR/native boundaries. Runtime primitives and inline operations belong to IR;
/// host callbacks belong to the native engine, with reentrant IR calls charged back to IR.
pub struct RunMeter {
    clock: fn() -> u64,
    kind: u8,
    last: u64,
    totals: [u64; 2],
}

impl RunMeter {
    pub fn new(clock: fn() -> u64) -> Self { Self { clock, kind: 0, last: 0, totals: [0; 2] } }
    fn switch(&mut self, kind: u8) -> u8 {
        let old = self.kind;
        if old != kind {
            let now = (self.clock)();
            if old != 0 { self.totals[old as usize - 1] += now - self.last; }
            self.last = now;
            self.kind = kind;
        }
        old
    }
    /// Cumulative IR/runtime and native callback instructions, including an active span.
    pub fn totals(&self) -> [u64; 2] {
        let mut totals = self.totals;
        if self.kind != 0 { totals[self.kind as usize - 1] += (self.clock)() - self.last; }
        totals
    }
}

/// Instruction counts at Lean's `profileit` boundaries: calls, inclusive total, IR/runtime, native callbacks.
pub struct CategoryProfile {
    pub clock: fn() -> u64,
    pub totals: FxHashMap<String, [u64; 4]>,
}

impl CategoryProfile {
    pub fn new(clock: fn() -> u64) -> Self { Self { clock, totals: FxHashMap::default() } }
}

/// How a primitive treats its arguments.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Own {
    /// As borrowed: the interpreter releases the owned ones after the call.
    Borrow,
    /// As the declaration states: the primitive consumes the owned ones.
    Decl,
    /// As its typed signature states, which registration checks against the declaration: it consumes the owned ones.
    Typed(&'static crate::typed::Sig),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SimpMethodConst {
    ContinueNone,
    DoneResultSame,
    DoneExprSame,
    OptionNone,
    Custom,
}

#[derive(Clone, Debug)]
enum ConstSym {
    Param0,
    World,
    Erased,
    Other,
    Scalar(u64),
    Ctor { cidx: u32, objs: Vec<ConstSym>, sbyte0: Option<u8> },
}

pub enum Kind<H: Host> {
    Ir,
    /// A primitive whose arguments are borrowed (`Own::Borrow`).
    PrimBorrow(Prim<H>),
    /// A primitive whose arguments match its declaration (`Own::Decl`).
    PrimDecl(Prim<H>),
    /// A primitive with a typed signature (`Own::Typed`), boxed so `Kind` stays 16 bytes.
    PrimTyped(std::sync::Arc<(Prim<H>, &'static crate::typed::Sig)>),
    /// An extern implemented in Lean under `@[export]`: the implementing function.
    Alias(u32),
    /// The `_redArg` variant of a replaced function: that function, with its erased arguments put back.
    Expand(u32),
    /// A name the IR mentions without a declaration or primitive.
    Missing,
    /// An `extern` that C code in a build's native libraries defines: its symbol's address (`dlsym`).
    Foreign(usize),
}

impl<H: Host> Kind<H> {
    #[inline]
    pub fn prim(p: Prim<H>, own: Own) -> Self {
        match own {
            Own::Borrow => Self::PrimBorrow(p),
            Own::Decl => Self::PrimDecl(p),
            Own::Typed(sig) => Self::PrimTyped(std::sync::Arc::new((p, sig))),
        }
    }

    #[inline]
    pub fn as_prim(&self) -> Option<(Prim<H>, Own)> {
        match self {
            Self::PrimBorrow(p) => Some((*p, Own::Borrow)),
            Self::PrimDecl(p) => Some((*p, Own::Decl)),
            Self::PrimTyped(b) => Some((b.0, Own::Typed(b.1))),
            _ => None,
        }
    }

    #[inline]
    pub fn is_prim(&self) -> bool {
        matches!(self, Self::PrimBorrow(_) | Self::PrimDecl(_) | Self::PrimTyped(_))
    }
}

impl<H: Host> Clone for Kind<H> {
    fn clone(&self) -> Self {
        match self {
            Self::Ir => Self::Ir,
            Self::PrimBorrow(f) => Self::PrimBorrow(*f),
            Self::PrimDecl(f) => Self::PrimDecl(*f),
            Self::PrimTyped(b) => Self::PrimTyped(b.clone()),
            Self::Alias(id) => Self::Alias(*id),
            Self::Expand(id) => Self::Expand(*id),
            Self::Missing => Self::Missing,
            Self::Foreign(p) => Self::Foreign(*p),
        }
    }
}

pub struct Fun<H: Host> {
    /// Its name, persistent: the runtime keeps it for good. Stored untyped and validated lazily via [`Fun::name`]
    /// so restoring an imported function directory faults no unused IR pages.
    name: Ref<'static>,
    pub head: Option<Head>,
    pub kind: Kind<H>,
    /// The decoded body, kept for the process.
    pub code: Option<&'static Prog>,
    /// Whether the host replaces it (`over`).
    pub host: bool,
    /// Whether evaluating this constant in a build zygote failed (so lanes and later absorbs skip retrying it).
    pub(crate) const_failed: bool,
    /// Its native code, when loaded ([`Rt::load_native`]).
    pub native: Option<crate::native::NativeFn>,
}

impl<H: Host> Fun<H> {
    pub(crate) fn new(name: Ref<'static, crate::views::Name>, head: Option<Head>, kind: Kind<H>, host: bool) -> Self {
        Self { name: name.erase(), head, kind, code: None, host, const_failed: false, native: None }
    }

    pub(crate) fn new_deferred(name: Ref<'static>, head: Option<Head>, kind: Kind<H>, host: bool) -> Self {
        Self { name, head, kind, code: None, host, const_failed: false, native: None }
    }

    #[inline]
    pub fn name(&self) -> Ref<'static, crate::views::Name> {
        self.name.downcast().expect("IR decl name")
    }

    #[inline]
    pub fn raw_name(&self) -> Ref<'static> {
        self.name
    }

    #[inline]
    pub fn name_addr(&self) -> usize {
        self.name.addr()
    }

    pub fn set_name(&mut self, name: Ref<'static, crate::views::Name>) {
        self.name = name.erase();
    }
}

impl<H: Host> Clone for Fun<H> {
    fn clone(&self) -> Self {
        Self { name: self.name, head: self.head.clone(),
            kind: self.kind.clone(), code: self.code, host: self.host, const_failed: self.const_failed, native: self.native }
    }
}

// Startup calls initializers scattered through the imported directory. Decode their
// immediate neighbors together without allocating a page of unrelated functions.
const FN_CHUNK: usize = 8;

enum ImportedStorage<H: Host> {
    Eager(Box<[Fun<H>]>),
    Mapped {
        src: crate::load::MappedRows,
        registered: FxHashMap<u32, (Kind<H>, bool)>,
        chunks: Box<[std::sync::OnceLock<Box<[Fun<H>]>>]>,
    },
}

fn decode_mapped_chunk<H: Host>(
    src: &crate::load::MappedRows,
    registered: &FxHashMap<u32, (Kind<H>, bool)>,
    chunk_idx: usize,
) -> Box<[Fun<H>]> {
    let start = chunk_idx * FN_CHUNK;
    let end = (start + FN_CHUNK).min(src.len());
    (start..end).map(|id| src.decode_fun(id, registered)).collect()
}

struct ImportedFunctions<H: Host> {
    storage: ImportedStorage<H>,
    /// Heads backed by heap declarations or directly decoded signatures.
    shared_heads: Vec<u32>,
}

impl<H: Host> ImportedFunctions<H> {
    fn empty() -> Self {
        Self { storage: ImportedStorage::Eager(Box::default()), shared_heads: Vec::new() }
    }

    #[inline]
    fn len(&self) -> usize {
        match &self.storage {
            ImportedStorage::Eager(fns) => fns.len(),
            ImportedStorage::Mapped { src, .. } => src.len(),
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    fn get(&self, id: usize) -> &Fun<H> {
        match &self.storage {
            ImportedStorage::Eager(fns) => &fns[id],
            ImportedStorage::Mapped { src, registered, chunks } => {
                let chunk_idx = id / FN_CHUNK;
                let chunk = chunks[chunk_idx].get_or_init(|| decode_mapped_chunk(src, registered, chunk_idx));
                &chunk[id % FN_CHUNK]
            }
        }
    }

    #[inline]
    fn get_mut(&mut self, id: usize) -> &mut Fun<H> {
        match &mut self.storage {
            ImportedStorage::Eager(fns) => &mut fns[id],
            ImportedStorage::Mapped { src, registered, chunks } => {
                let chunk_idx = id / FN_CHUNK;
                if chunks[chunk_idx].get().is_none() {
                    let _ = chunks[chunk_idx].set(decode_mapped_chunk(src, registered, chunk_idx));
                }
                &mut chunks[chunk_idx].get_mut().expect("decoded imported chunk")[id % FN_CHUNK]
            }
        }
    }

    #[inline(always)]
    fn name_at(&self, id: usize) -> Ref<'static, crate::views::Name> {
        match &self.storage {
            ImportedStorage::Eager(fns) => fns[id].name(),
            ImportedStorage::Mapped { src, .. } => src.name_at(id),
        }
    }

    #[inline(always)]
    fn quick_decl_addr(&self, id: usize) -> Option<usize> {
        match &self.storage {
            ImportedStorage::Eager(fns) => fns[id].head.as_ref().map(Head::source_addr),
            ImportedStorage::Mapped { src, .. } => src.decl_addr_at(id),
        }
    }

    #[inline(always)]
    fn quick_is_pure_ir(&self, id: usize) -> Option<bool> {
        match &self.storage {
            ImportedStorage::Eager(_) => None,
            ImportedStorage::Mapped { src, .. } => Some(src.is_pure_ir_at(id)),
        }
    }

    #[inline(always)]
    fn quick_is_expand_to(&self, id: usize, target: u32) -> bool {
        match &self.storage {
            ImportedStorage::Eager(fns) => matches!(fns[id].kind, Kind::Expand(t) if t == target),
            ImportedStorage::Mapped { src, .. } => src.is_expand_to_at(id, target),
        }
    }

    #[inline(always)]
    fn quick_native(&self, id: usize) -> Option<crate::native::NativeFn> {
        match &self.storage {
            ImportedStorage::Eager(fns) => fns[id].native,
            ImportedStorage::Mapped { chunks, .. } => {
                chunks[id / FN_CHUNK].get().and_then(|c| c[id % FN_CHUNK].native)
            }
        }
    }

    #[inline(always)]
    fn quick_code(&self, id: usize) -> Option<&'static crate::prog::Prog> {
        match &self.storage {
            ImportedStorage::Eager(fns) => fns[id].code,
            ImportedStorage::Mapped { chunks, .. } => {
                chunks[id / FN_CHUNK].get().and_then(|c| c[id % FN_CHUNK].code)
            }
        }
    }

    #[inline(always)]
    fn quick_return_type(&self, id: usize) -> Option<crate::ir::Ty> {
        match &self.storage {
            ImportedStorage::Eager(fns) => fns[id].head.as_ref().map(Head::return_type),
            ImportedStorage::Mapped { src, .. } => src.quick_ret_code(id).map(crate::ir::ty_of_code),
        }
    }

    #[inline(always)]
    fn quick_arity(&self, id: usize) -> Option<usize> {
        match &self.storage {
            ImportedStorage::Eager(fns) => fns[id].head.as_ref().map(Head::params_len),
            ImportedStorage::Mapped { src, .. } => src.quick_arity(id),
        }
    }

    #[inline]
    fn quick_sorry_dep(&self, id: usize) -> Option<String> {
        match &self.storage {
            ImportedStorage::Eager(fns) => fns[id].head.as_ref().and_then(Head::sorry_dep),
            ImportedStorage::Mapped { src, .. } => src.quick_sorry_dep(id),
        }
    }

    #[inline]
    fn check_sig(&self, id: usize, sig: &crate::typed::Sig) -> Option<Result<(), String>> {
        match &self.storage {
            ImportedStorage::Eager(fns) => fns[id].head.as_ref().map(|h| h.check_sig(sig)),
            ImportedStorage::Mapped { src, .. } => src.quick_sig_bytes(id).map(|b| sig.check_packed(b)),
        }
    }

    #[inline(always)]
    fn quick_slot_meta(&self, id: usize) -> (u16, bool, bool, bool) {
        match &self.storage {
            ImportedStorage::Eager(fns) => fun_slot_meta(&fns[id]),
            ImportedStorage::Mapped { src, registered, .. } => {
                let (arity, is_extern, is_registered, is_missing) = src.quick_slot_info(id);
                let is_prim = is_registered && registered.get(&(id as u32)).is_some_and(|(k, _)| k.is_prim());
                (arity, is_extern, is_prim, is_missing)
            }
        }
    }
}

#[inline(always)]
fn fun_slot_meta<H: Host>(fun: &Fun<H>) -> (u16, bool, bool, bool) {
    let is_prim = fun.kind.is_prim();
    let is_missing = matches!(fun.kind, Kind::Missing);
    match &fun.head {
        Some(h) => (u16::try_from(h.params_len()).unwrap_or(0), h.is_extern(), is_prim, is_missing),
        None => (0, true, is_prim, true),
    }
}

/// An imported function directory whose reachable Lean objects have shared reference counts.
pub struct SharedFunctions<H: Host>(std::sync::Arc<ImportedFunctions<H>>);

/// A runtime's own functions for another runtime of this process ([`Rt::local_decls`]). It owns a reference to each
/// name and declaration, all shared between threads, so that what the runtime they come from replaces or frees
/// meanwhile stays alive for the runtime that installs them.
#[derive(Default)]
pub struct LocalDecls {
    /// ID, name and declaration.
    decls: Vec<(u32, Ref<'static, crate::views::Name>, Obj<crate::views::IrDecl>)>,
    /// ID and name of each registered function.
    registered: Vec<(u32, Ref<'static, crate::views::Name>)>,
    /// Imports may be initialized from an artifact after the immutable
    /// directory was built. Their values can contain closures, so the two
    /// runtimes must use the same function numbers.
    initialized: Option<(LinkDirectory, Vec<(u32, u32, InitializedValue)>)>,
    initialized_roots: Vec<Obj>,
    /// ID and name of each function with nothing to install.
    refused: Vec<(u32, Ref<'static, crate::views::Name>)>,
}

// SAFETY: every object it holds is shared between threads (or persistent), and it owns a reference to each.
unsafe impl Send for LocalDecls {}

impl LocalDecls {
    /// The functions with nothing to install, by their ID and name in the runtime they come from.
    pub fn refused(&self) -> &[(u32, Ref<'static, crate::views::Name>)] { &self.refused }
}

/// Closures in initialized registries also call code linked after import.
/// Runtimes sharing those registries agree on the number for each name.
/// They still load bodies and resolve missing declarations independently.
#[derive(Default)]
struct LinkNames {
    names: Vec<PublishedObj<crate::views::Name>>,
    by_hash: FxHashMap<u64, smallvec::SmallVec<[usize; 1]>>,
}

impl LinkNames {
    fn intern(&mut self, n: Ref<'_, crate::views::Name>) -> usize {
        let bucket = self.by_hash.entry(crate::name::hash(n)).or_default();
        for &slot in bucket.iter() {
            if crate::name::eq(self.names[slot].acquire().borrow(), n) { return slot; }
        }
        let slot = self.names.len();
        self.names.push(PublishedObj::pure(n.to_owned()).expect("a function name"));
        bucket.push(slot);
        slot
    }
}

type LinkDirectory = std::sync::Arc<std::sync::Mutex<LinkNames>>;

/// A runtime's immutable import directory and function numbering. A runtime over it runs no startup initializers.
pub struct SharedImports<H: Host> {
    linked: LinkDirectory,
    functions: SharedFunctions<H>,
    names: crate::load::FunctionIndex,
    reduced: FxHashMap<u32, u32>,
    exported: FxHashMap<u32, u32>,
    export_symbols: std::sync::Arc<FxHashMap<String, u32>>,
    inits: FxHashMap<u32, u32>,
    uninitialized: FxHashMap<u32, u32>,
    key: Option<blake3::Hash>,
}

// SAFETY: the function directory's Lean objects are marked shared by `shared_imports`.
unsafe impl<H: Host> Send for SharedImports<H> {}

// SAFETY: `Functions::share_imported` marks reachable Lean objects before making this value.
// The directory never changes after `finish_imports`; lazy signature and primitive caches use OnceLock.
unsafe impl<H: Host> Send for SharedFunctions<H> {}

/// IR function IDs address the imported directory followed by declarations linked during execution.
/// Adding a declaration leaves the much larger imported table in place.
pub struct Functions<H: Host> {
    imported: std::sync::Arc<ImportedFunctions<H>>,
    changed_bits: Box<[u64]>,
    changed: FxHashMap<u32, Box<Fun<H>>>,
    added: Vec<Fun<H>>,
}

impl<H: Host> Functions<H> {
    fn new() -> Self { Self { imported: std::sync::Arc::new(ImportedFunctions::empty()),
        changed_bits: Box::default(), changed: FxHashMap::default(), added: Vec::new() } }

    /// End the imports: the functions added so far become the imported directory.
    pub(crate) fn finish_imports(&mut self) {
        if !self.imported.is_empty() && self.added.is_empty() {
            return;
        }
        let fns: Box<[Fun<H>]> = if self.imported.is_empty() {
            std::mem::take(&mut self.added).into_boxed_slice()
        } else {
            let imported_len = self.imported.len();
            let mut combined = Vec::with_capacity(imported_len + self.added.len());
            for id in 0..imported_len {
                if let Some(changed) = self.changed.remove(&(id as u32)) {
                    combined.push(*changed);
                } else {
                    combined.push(self.imported.get(id).clone());
                }
            }
            combined.append(&mut self.added);
            combined.into_boxed_slice()
        };
        let shared_heads = fns.iter().enumerate().filter(|(_, fun)| fun.head.as_ref().is_some_and(Head::needs_sharing)).map(|(id, _)| id as u32).collect();
        self.changed = FxHashMap::default();
        self.changed_bits = vec![0u64; fns.len().div_ceil(64)].into_boxed_slice();
        self.imported = std::sync::Arc::new(ImportedFunctions { storage: ImportedStorage::Eager(fns), shared_heads });
    }

    fn install_mapped(&mut self, src: crate::load::MappedRows, registered: FxHashMap<u32, (Kind<H>, bool)>) {
        let n = src.len();
        let nchunks = n.div_ceil(FN_CHUNK);
        let chunks = (0..nchunks).map(|_| std::sync::OnceLock::new()).collect();
        self.added = Vec::new();
        self.changed = FxHashMap::default();
        self.changed_bits = vec![0u64; n.div_ceil(64)].into_boxed_slice();
        self.imported = std::sync::Arc::new(ImportedFunctions {
            storage: ImportedStorage::Mapped {
                src,
                registered,
                chunks,
            },
            shared_heads: Vec::new(),
        });
    }

    pub fn len(&self) -> usize { self.imported.len() + self.added.len() }
    /// The imported functions are the first this many.
    pub(crate) fn imported_len(&self) -> usize { self.imported.len() }
    /// The name of function `id` of the imported directory. While the rest of the imports load over a restored prefix
    /// directory, before [`Functions::finish_imports`], the directory's functions are still added ones.
    #[inline(always)]
    pub fn imported_name(&self, id: usize) -> Ref<'static, crate::views::Name> {
        let n = self.imported.len();
        if id < n {
            self.imported.name_at(id)
        } else {
            self.added[id - n].name()
        }
    }

    /// Declaration address of function `id` without materializing lazy `Mapped` chunks when unchanged.
    #[inline(always)]
    pub(crate) fn quick_decl_addr(&self, id: usize) -> Option<usize> {
        let n = self.imported.len();
        if id < n {
            if !self.is_changed(id) {
                self.imported.quick_decl_addr(id)
            } else {
                self.changed[&(id as u32)].head.as_ref().map(Head::source_addr)
            }
        } else {
            self.added[id - n].head.as_ref().map(Head::source_addr)
        }
    }

    #[inline(always)]
    pub fn has_head(&self, id: usize) -> bool {
        let n = self.imported.len();
        if id < n {
            if !self.is_changed(id) {
                self.imported.quick_decl_addr(id).is_some()
            } else {
                self.changed[&(id as u32)].head.is_some()
            }
        } else {
            self.added[id - n].head.is_some()
        }
    }

    #[inline(always)]
    pub(crate) fn quick_is_expand_to(&self, id: usize, target: u32) -> bool {
        let n = self.imported.len();
        if id < n {
            if !self.is_changed(id) {
                self.imported.quick_is_expand_to(id, target)
            } else {
                matches!(self.changed[&(id as u32)].kind, Kind::Expand(t) if t == target)
            }
        } else {
            matches!(self.added[id - n].kind, Kind::Expand(t) if t == target)
        }
    }

    #[inline]
    pub(crate) fn changed_is_empty(&self) -> bool {
        self.changed.is_empty()
    }

    pub(crate) fn changed_iter(&self) -> impl Iterator<Item = (u32, &Fun<H>)> {
        self.changed.iter().map(|(&id, fun)| (id, fun.as_ref()))
    }

    #[inline]
    pub(crate) fn added_slice(&self) -> &[Fun<H>] {
        &self.added
    }

    #[inline(always)]
    pub(crate) fn quick_is_pure_ir(&self, id: usize) -> Option<bool> {
        if id < self.imported.len() && !self.is_changed(id) {
            self.imported.quick_is_pure_ir(id)
        } else {
            None
        }
    }

    #[inline(always)]
    pub(crate) fn quick_native(&self, id: usize) -> Option<crate::native::NativeFn> {
        let n = self.imported.len();
        if id < n {
            if !self.is_changed(id) {
                self.imported.quick_native(id)
            } else {
                self.changed[&(id as u32)].native
            }
        } else {
            self.added[id - n].native
        }
    }

    #[inline(always)]
    pub(crate) fn quick_code(&self, id: usize) -> Option<&'static crate::prog::Prog> {
        let n = self.imported.len();
        if id < n {
            if !self.is_changed(id) {
                self.imported.quick_code(id)
            } else {
                self.changed[&(id as u32)].code
            }
        } else {
            self.added[id - n].code
        }
    }

    #[inline(always)]
    pub fn quick_return_type(&self, id: usize) -> Option<crate::ir::Ty> {
        let n = self.imported.len();
        if id < n {
            if !self.is_changed(id) {
                self.imported.quick_return_type(id)
            } else {
                self.changed[&(id as u32)].head.as_ref().map(Head::return_type)
            }
        } else {
            self.added[id - n].head.as_ref().map(Head::return_type)
        }
    }

    #[inline(always)]
    pub fn quick_arity(&self, id: usize) -> Option<usize> {
        let n = self.imported.len();
        if id < n {
            if !self.is_changed(id) {
                self.imported.quick_arity(id)
            } else {
                self.changed[&(id as u32)].head.as_ref().map(Head::params_len)
            }
        } else {
            self.added[id - n].head.as_ref().map(Head::params_len)
        }
    }

    #[inline]
    pub fn quick_sorry_dep(&self, id: usize) -> Option<String> {
        let n = self.imported.len();
        if id < n {
            if !self.is_changed(id) {
                self.imported.quick_sorry_dep(id)
            } else {
                self.changed[&(id as u32)].head.as_ref().and_then(Head::sorry_dep)
            }
        } else {
            self.added[id - n].head.as_ref().and_then(Head::sorry_dep)
        }
    }

    #[inline]
    pub(crate) fn check_sig(&self, id: usize, sig: &crate::typed::Sig) -> Option<Result<(), String>> {
        let n = self.imported.len();
        if id < n {
            if !self.is_changed(id) {
                self.imported.check_sig(id, sig)
            } else {
                self.changed[&(id as u32)].head.as_ref().map(|h| h.check_sig(sig))
            }
        } else {
            self.added[id - n].head.as_ref().map(|h| h.check_sig(sig))
        }
    }

    /// `(arity, is_extern, is_prim, is_missing)` for function `id` without materializing untouched `Mapped` chunks.
    #[inline(always)]
    pub(crate) fn quick_slot_meta(&self, id: usize) -> (u16, bool, bool, bool) {
        let n = self.imported.len();
        if id < n {
            if !self.is_changed(id) {
                self.imported.quick_slot_meta(id)
            } else {
                fun_slot_meta(&self.changed[&(id as u32)])
            }
        } else {
            self.added.get(id - n).map_or((0, true, false, true), fun_slot_meta)
        }
    }

    /// Whether function `id` is extern (or missing/disallowed in the current active scope).
    #[inline(always)]
    pub fn is_extern(&self, id: u32) -> bool {
        self.quick_slot_meta(id as usize).1
    }

    /// Candidate primitive IDs when the imported table is `Mapped`, avoiding scanning untouched chunks.
    fn mapped_primitive_candidates(&self) -> Option<Vec<u32>> {
        let ImportedStorage::Mapped { registered, .. } = &self.imported.storage else { return None };
        let mut ids: Vec<u32> = Vec::with_capacity(registered.len() + self.changed.len() + self.added.len());
        ids.extend(registered.keys().copied());
        for &id in self.changed.keys() {
            if !registered.contains_key(&id) {
                ids.push(id);
            }
        }
        let base = self.imported.len();
        for offset in 0..self.added.len() {
            ids.push((base + offset) as u32);
        }
        ids.sort_unstable();
        Some(ids)
    }

    #[inline(always)]
    fn is_changed(&self, id: usize) -> bool {
        !self.changed.is_empty() && (self.changed_bits[id >> 6] & (1u64 << (id & 63))) != 0
    }

    fn set_native(&mut self, id: usize, n: crate::native::NativeFn) {
        if id < self.imported_len() && !self.is_changed(id)
            && let Some(imported) = std::sync::Arc::get_mut(&mut self.imported)
        {
            imported.get_mut(id).native = Some(n);
            return;
        }
        self[id].native = Some(n);
    }

    /// Give function `id` compiled bytecode `c`, writing directly into the imported directory when unshared so the
    /// zygote keeps `changed` empty across `absorb_learned` and forked lanes share the compiled entry.
    fn set_code(&mut self, id: usize, c: &'static Prog) {
        if id < self.imported_len() && !self.is_changed(id)
            && let Some(imported) = std::sync::Arc::get_mut(&mut self.imported)
        {
            imported.get_mut(id).code = Some(c);
            return;
        }
        self[id].code = Some(c);
    }
    pub fn is_empty(&self) -> bool { self.imported.is_empty() && self.added.is_empty() }
    pub fn iter(&self) -> impl Iterator<Item = &Fun<H>> {
        (0..self.imported_len()).map(|id| &self[id]).chain(self.added.iter())
    }

    fn share_imported(&self) -> SharedFunctions<H> {
        for &id in &self.imported.shared_heads {
            self.imported.get(id as usize).head.as_ref().unwrap().mark_shared();
        }
        SharedFunctions(self.imported.clone())
    }

    fn install_shared(&mut self, shared: SharedFunctions<H>) {
        assert_eq!(self.imported_len(), shared.0.len(), "shared function directories differ");
        for id in 0..self.imported_len() {
            assert!(crate::name::eq(self.imported.name_at(id), shared.0.name_at(id)), "shared function names differ");
        }
        self.imported = shared.0;
    }

    fn install_shared_empty(&mut self, shared: SharedFunctions<H>) {
        assert!(self.imported.is_empty() && self.added.is_empty(), "shared imports require a fresh runtime");
        self.changed.clear();
        self.changed_bits = vec![0u64; shared.0.len().div_ceil(64)].into_boxed_slice();
        self.imported = shared.0;
    }
}

impl<H: Host> std::ops::Index<usize> for Functions<H> {
    type Output = Fun<H>;
    #[inline]
    fn index(&self, id: usize) -> &Fun<H> {
        let n = self.imported_len();
        if id < n {
            if !self.is_changed(id) {
                self.imported.get(id)
            } else {
                self.changed[&(id as u32)].as_ref()
            }
        } else {
            &self.added[id - n]
        }
    }
}

impl<H: Host> std::ops::IndexMut<usize> for Functions<H> {
    #[inline]
    fn index_mut(&mut self, id: usize) -> &mut Fun<H> {
        let n = self.imported_len();
        if id < n {
            self.changed_bits[id >> 6] |= 1u64 << (id & 63);
            let imported = &self.imported;
            self.changed
                .entry(id as u32)
                .or_insert_with(|| Box::new(imported.get(id).clone()))
                .as_mut()
        } else {
            &mut self.added[id - n]
        }
    }
}

/// What the interpreter asks of its host: the meaning of external objects (store handles).
pub trait Host: Sized {
    /// Resolve effects deferred to the owner before changing any shared cell.
    fn readers_interrupted(_: &mut Rt<Self>) -> R<()> { Ok(()) }
    /// Whether values returned by host primitives can contain handles local to the current elaboration.
    fn can_hold_local_handles(&self) -> bool;
    /// Native context in which newly allocated mutable cells may retain external handles: where the host keeps it, so
    /// that native code reads the current one ([`crate::native::NativeCtx::cell_context`]).
    fn cell_context(_: &Rt<Self>) -> &usize { &0 }
    /// An owned value that can outlive the current native context, from a borrowed value about to replace the value at
    /// address `previous`: the cell's value it retained before, or for a cell emptied by `ST.Ref.take` the value last
    /// taken from it, which may since have been freed (a scalar when there is neither). A host reads `previous` only
    /// once it has certified it itself: its address alone vouches for nothing.
    fn retain_cell_value(_: &mut Rt<Self>, _target: usize, value: Ref<'_>, _previous: usize) -> R<Obj> { Ok(value.to_owned()) }

    /// Expand runtime-owned representations in an initialized cell into Lean data.
    /// The caller checks the resulting graph before permitting a reader.
    fn share_cell_value(_: &mut Rt<Self>, _: Ref<'_>) -> R<Obj> { trap("runtime-local initialized value") }
    /// Whether an already-persistent global constant is pure-immutable (no Promise, unstable Task, or host version handle).
    fn check_global_constant(_: &mut Rt<Self>, _value: Ref<'_>) -> bool { true }
    fn ext_tag(rt: &mut Rt<Self>, o: Ref<'_>) -> R<usize>;
    /// Field `i` of an external object, as a value the object keeps alive.
    fn ext_proj<'a>(rt: &mut Rt<Self>, o: Ref<'a>, i: usize) -> R<Ref<'a>>;
    /// The scalar at `sproj[n, off]` of an external object.
    fn ext_sproj(rt: &mut Rt<Self>, o: Ref<'_>, n: usize, off: usize) -> R<u64>;
    /// The plain Lean value (owned) external object `o` stands for, as a compacted region stores it.
    fn ext_value(_: &mut Rt<Self>, _o: Ref<'_>) -> R<Obj> { trap("an external object has no plain value") }
    /// The host's state of a task the running one creates now, which runs later on a fiber of its own and starts
    /// from this state ([`Host::switch_task`]'s `into` when it first runs), as its Lean closure starts from what its
    /// creator gave it.
    fn task_context(_: &mut Rt<Self>) -> crate::tasks::HostState { crate::tasks::HostState::default() }
    /// Switch from the running task to the next: the host's state of the running task goes to `out` (unless it
    /// `finished`), and that of the next comes from `into` (for a task that has not run, what
    /// [`Host::task_context`] gave it when it was created). The next runs on the stack whose highest address is
    /// `stack_top` (`None`: the thread's own).
    fn switch_task(_: &mut Rt<Self>, _out: &mut crate::tasks::HostState, _into: &mut crate::tasks::HostState, _finished: bool, _stack_top: Option<usize>) {}
    /// The IR of function `f`, which the runtime does not have, added with [`Rt::add_decl`]: whether it was.
    fn resolve(_: &mut Rt<Self>, _f: u32) -> R<bool> {
        Ok(false)
    }
    /// Bits 40..64 of `Expr.data`, including variable flags and the loose bound variable range.
    fn ext_expr_flags(rt: &mut Rt<Self>, o: Ref<'_>) -> R<u64> {
        Self::ext_sproj(rt, o, 0, 0).map(|data| data & (u64::MAX << 40))
    }
    /// Construct an application on owned expression arguments that include external views.
    fn ext_expr_app(rt: &mut Rt<Self>, f: Obj, a: Obj) -> R<Obj> {
        rt.expr_app_object(f, a)
    }
    /// An owned application head, optionally looking through metadata on its spine.
    fn ext_expr_app_fn(rt: &mut Rt<Self>, mut e: Ref<'_>, mdata: bool) -> R<Obj> {
        loop {
            match rt.expr_tag(e)? {
                5 => e = rt.expr_field(e, 0)?,
                10 if mdata => e = rt.expr_field(e, 1)?,
                _ => return Ok(e.to_owned()),
            }
        }
    }
    /// The application spine's length, optionally looking through metadata.
    fn ext_expr_app_num_args(rt: &mut Rt<Self>, mut e: Ref<'_>, mdata: bool) -> R<usize> {
        let mut n = 0;
        loop {
            match rt.expr_tag(e)? {
                5 => { e = rt.expr_field(e, 0)?; n += 1; }
                10 if mdata => e = rt.expr_field(e, 1)?,
                _ => return Ok(n),
            }
        }
    }
    /// An `IO` task's action starts (it runs at once, to completion): what the host keeps outside Lean's values on
    /// its behalf is the task's until `task_end`. A scheduled task (`isolated`) has a fresh heartbeat counter;
    /// a synchronous continuation uses the caller's.
    fn task_begin(_: &mut Rt<Self>, _isolated: bool) {}
    /// The task's action has ended.
    fn task_end(_: &mut Rt<Self>) {}
    /// Preserve the host's native unit counters and fractional heartbeat while
    /// the runtime initializes a shared value (rules 5 and 6 of ideas/heartbeats.md).
    fn with_shared_init<T>(rt: &mut Rt<Self>, init: impl FnOnce(&mut Rt<Self>) -> T) -> T { init(rt) }
    /// Current heartbeat count, flushing any host-side work units (`IO.getNumHeartbeats`).
    fn heartbeats(_: &mut Rt<Self>) -> u64 { crate::obj::heartbeats() }
    /// Set the heartbeat count and synchronize any host-side work-unit bookmark (`IO.setNumHeartbeats`).
    fn set_heartbeats(_: &mut Rt<Self>, n: u64) { crate::obj::set_heartbeats(n); }
    /// The `IO` result `r` a primitive returns to Lean code, as the host has it: the host may make it an error the
    /// primitive's native code left to raise.
    #[inline(always)]
    fn est_return<T>(_: &mut Rt<Self>, r: Obj<crate::view::IoResult<T>>) -> R<Obj<crate::view::IoResult<T>>> { Ok(r) }
    /// What Lean code writes to the process's standard output (`fd` 1) or error (2).
    fn console(rt: &mut Rt<Self>, fd: i32, b: &[u8]) -> std::io::Result<()> {
        crate::prims::io::write_process(rt, fd, b)
    }
}

/// Primitives by the text of their name, as `name_string` prints it, found from a name object without building the
/// text: keyed by a hash of its bytes. Collision checks walk components from the end.
struct ByText<H: Host>(FxHashMap<u64, Vec<(Box<str>, Prim<H>, Own)>>);

impl<H: Host> ByText<H> {
    fn insert(&mut self, s: &str, f: Prim<H>, own: Own) {
        let v = self.0.entry(hash_bytes(s.bytes())).or_default();
        v.retain(|e| &*e.0 != s);
        v.push((s.into(), f, own));
    }

    /// The registered names.
    fn names(&self) -> impl Iterator<Item = &str> {
        self.0.values().flatten().map(|e| &*e.0)
    }

    /// The primitive named `n`, whose `text_hash` is `h`.
    fn get(&self, h: u64, n: Ref<'_, crate::views::Name>) -> Option<(Prim<H>, Own)> {
        let v = self.0.get(&h)?;
        v.iter()
            .find(|e| {
                let mut s = e.0.bytes().rev();
                let mut eq = true;
                rev_text(n, |b| eq &= s.next() == Some(b));
                eq && s.next().is_none()
            })
            .map(|e| (e.1, e.2))
    }
}

/// A runtime's registered primitives and overrides ([`Rt::registry`]).
pub(crate) struct Registry<'a, H: Host> {
    suffixes: &'a rustc_hash::FxHashSet<u64>,
    prims: &'a ByText<H>,
    overrides: &'a ByText<H>,
    specialized: &'a ByText<H>,
}

impl<H: Host> Registry<'_, H> {
    /// The implementation registered for function `name`, and whether it replaces the function (host override).
    pub(crate) fn kind(&self, name: Ref<'_, crate::views::Name>) -> (Kind<H>, bool) {
        if !self.may_be_registered(name) {
            return (Kind::Missing, false);
        }
        let mut prefixes = smallvec::SmallVec::new();
        let h = text_hashes(name, &mut prefixes);
        let over = self.override_of(name, h, &prefixes);
        let kind = match over.or_else(|| self.prims.get(h, name)) {
            Some((p, o)) => Kind::prim(p, o),
            None => Kind::Missing,
        };
        (kind, over.is_some())
    }

    /// Whether `name` can be a registered primitive, override or specialization of one (`registered_suffixes`), so
    /// that most names skip hashing their whole text.
    fn may_be_registered(&self, name: Ref<'_, crate::views::Name>) -> bool {
        let registered = |n: Ref<'_, crate::views::Name>| {
            matches!(n.view(), NameView::Anonymous) || self.suffixes.contains(&component_hash(n))
        };
        if registered(name) {
            return true;
        }
        let mut n = name;
        while let Some(pre) = prefix(n.view()) {
            if let Some((c, parent)) = str_part(n) && (c == b"_at_" || c.starts_with(b"spec_")) && registered(parent) {
                return true;
            }
            n = pre;
        }
        false
    }

    /// The override of function `name`: its own, or that of the function it specializes.
    fn override_of(&self, name: Ref<'_, crate::views::Name>, h: u64, prefixes: &[(Ref<'_, crate::views::Name>, u64)]) -> Option<(Prim<H>, Own)> {
        if let Some(o) = self.overrides.get(h, name).or_else(|| self.specialized.get(h, name)) {
            return Some(o);
        }
        // A specialization can name several enclosing specializations. Prefer the narrowest
        // registered seam, including the owner just before its `spec_i` suffix.
        for (i, &(n, _)) in prefixes.iter().enumerate() {
            if let Some((component, _)) = str_part(n) && (component == b"_at_" || component.starts_with(b"spec_")) {
                let (parent, hash) = prefixes.get(i + 1).copied()
                    .unwrap_or((crate::name::anonymous(), 0xcbf29ce484222325));
                if let Some(o) = self.specialized.get(hash, parent) { return Some(o); }
            }
        }
        None
    }
}

/// The text of a name's last component as `name_string` prints it: a string's bytes, or a number in decimal (one too
/// large for a word printed as `u64::MAX`).
fn component<'d>(n: NameView<'d>, digits: &'d mut [u8; 20]) -> &'d [u8] {
    match n {
        NameView::Str(s) => s.str().bytes(),
        NameView::Num(m) => {
            let mut k = m.i().small().map_or(u64::MAX, |k| k as u64);
            let mut first = digits.len();
            loop {
                first -= 1;
                digits[first] = b'0' + (k % 10) as u8;
                k /= 10;
                if k == 0 { break; }
            }
            &digits[first..]
        }
        NameView::Anonymous => &[],
    }
}

/// The name a component extends, unless `n` is anonymous.
fn prefix(n: NameView<'_>) -> Option<Ref<'_, crate::views::Name>> {
    match n {
        NameView::Str(s) => Some(s.pre()),
        NameView::Num(m) => Some(m.pre()),
        NameView::Anonymous => None,
    }
}

/// The bytes of `name_string(n)` (but `[anonymous]`), last first.
fn rev_text(mut n: Ref<'_, crate::views::Name>, mut f: impl FnMut(u8)) {
    let (mut first, mut digits) = (true, [0u8; 20]);
    while let Some(pre) = prefix(n.view()) {
        if !first {
            f(b'.');
        }
        first = false;
        component(n.view(), &mut digits).iter().rev().for_each(|&b| f(b));
        n = pre;
    }
}

fn hash_bytes(bytes: impl Iterator<Item = u8>) -> u64 {
    bytes.fold(0xcbf29ce484222325, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3))
}

/// `hash_bytes` of the text of `n`'s last component (a number in decimal), as [`text_hashes`] reads it.
fn component_hash(n: Ref<'_, crate::views::Name>) -> u64 {
    hash_bytes(component(n.view(), &mut [0u8; 20]).iter().copied())
}

/// Hash each prefix in one forward pass. The entries stay in deepest-first order so
/// specialization resolution can prefer the nearest registered ancestor.
fn text_hashes<'a>(n: Ref<'a, crate::views::Name>, prefixes: &mut smallvec::SmallVec<[(Ref<'a, crate::views::Name>, u64); 16]>) -> u64 {
    prefixes.clear();
    let mut at = n;
    while let Some(pre) = prefix(at.view()) {
        prefixes.push((at, 0));
        at = pre;
    }
    let (mut h, mut digits) = (0xcbf29ce484222325u64, [0u8; 20]);
    for (i, (name, hash)) in prefixes.iter_mut().rev().enumerate() {
        if i != 0 { h = (h ^ b'.' as u64).wrapping_mul(0x100000001b3); }
        for &b in component(name.view(), &mut digits) {
            h = (h ^ b as u64).wrapping_mul(0x100000001b3);
        }
        *hash = h;
    }
    h
}

/// The text of `n`'s last component and the name it extends, when it is a string component.
fn str_part<'a>(n: Ref<'a, crate::views::Name>) -> Option<(&'a [u8], Ref<'a, crate::views::Name>)> {
    match n.view() {
        NameView::Str(s) => Some((s.str().bytes(), s.pre())),
        _ => None,
    }
}

fn core_builtin(n: Ref<'_, crate::views::Name>) -> Option<Bi> {
    let (last, mut at) = str_part(n)?;
    // Components `parts` from `at` outwards, then what they extend.
    let strip = |mut at, parts: &[&str]| {
        for part in parts {
            let (c, pre) = str_part(at)?;
            if c != part.as_bytes() { return None; }
            at = pre;
        }
        Some(at)
    };
    let anonymous = |at: Ref<'_, crate::views::Name>| matches!(at.view(), NameView::Anonymous);
    if last == b"_redArg" {
        let at = strip(n, &["_redArg", "loop", "insertIdx", "Array"])?;
        let NameView::Num(m) = at.view() else { return None };
        if m.i().small() != Some(0) { return None; }
        let at = strip(m.pre(), &["Basic", "Array", "Data", "Init", "_private"])?;
        return anonymous(at).then_some(Bi::ArrayInsert);
    }
    let (bi, parents): (_, &[&str]) = match last {
        b"strCore" => (Bi::JsonString, &["Parser", "Json", "Lean"]),
        b"cmp" => (Bi::NameLexCmp, &["Name", "Lean"]),
        b"lt" => (Bi::NameLexLt, &["Name", "Lean"]),
        b"_override" => (Bi::ExprApp, &["app", "Expr", "Lean"]),
        b"cleanupAnnotations" => (Bi::ExprCleanup, &["Expr", "Lean"]),
        b"hasFVar" => (Bi::ExprHas { shift: 40, width: 1 }, &["Expr", "Lean"]),
        b"hasExprMVar" => (Bi::ExprHas { shift: 41, width: 1 }, &["Expr", "Lean"]),
        b"hasLevelMVar" => (Bi::ExprHas { shift: 42, width: 1 }, &["Expr", "Lean"]),
        b"hasMVar" => (Bi::ExprHas { shift: 41, width: 2 }, &["Expr", "Lean"]),
        b"hasLevelParam" => (Bi::ExprHas { shift: 43, width: 1 }, &["Expr", "Lean"]),
        b"hasLooseBVars" => (Bi::ExprHas { shift: 44, width: 20 }, &["Expr", "Lean"]),
        b"isBVar" => (Bi::ExprIs(0), &["Expr", "Lean"]),
        b"isFVar" => (Bi::ExprIs(1), &["Expr", "Lean"]),
        b"isMVar" => (Bi::ExprIs(2), &["Expr", "Lean"]),
        b"isSort" => (Bi::ExprIs(3), &["Expr", "Lean"]),
        b"isConst" => (Bi::ExprIs(4), &["Expr", "Lean"]),
        b"isApp" => (Bi::ExprIs(5), &["Expr", "Lean"]),
        b"isLambda" => (Bi::ExprIs(6), &["Expr", "Lean"]),
        b"isForall" => (Bi::ExprIs(7), &["Expr", "Lean"]),
        b"isLet" => (Bi::ExprIs(8), &["Expr", "Lean"]),
        b"isLit" => (Bi::ExprIs(9), &["Expr", "Lean"]),
        b"isMData" => (Bi::ExprIs(10), &["Expr", "Lean"]),
        b"isProj" => (Bi::ExprIs(11), &["Expr", "Lean"]),
        b"isAtomic" => (Bi::ExprIsAtomic, &["Expr", "Lean"]),
        b"isAppOf" => (Bi::ExprIsAppOf, &["Expr", "Lean"]),
        b"getAppFn" => (Bi::ExprAppFn { mdata: false }, &["Expr", "Lean"]),
        b"getAppFn'" => (Bi::ExprAppFn { mdata: true }, &["Expr", "Lean"]),
        b"getAppNumArgs" => (Bi::ExprAppNumArgs { mdata: false }, &["Expr", "Lean"]),
        b"getAppNumArgs'" => (Bi::ExprAppNumArgs { mdata: true }, &["Expr", "Lean"]),
        b"hash" => {
            match str_part(at)?.0 {
                b"Expr" => (Bi::ExprHash, &["Expr", "Lean"]),
                b"ExprStructEq" => (Bi::ExprHash, &["ExprStructEq", "Lean"]),
                _ => return None,
            }
        },
        _ => return None,
    };
    at = strip(at, parents)?;
    anonymous(at).then_some(bi)
}

/// The id of a function the host calls that is not loaded.
pub(crate) const UNRESOLVED: u32 = u32::MAX;

/// Initialized reference cells reachable from values shared by the command owner and reader.
pub struct SharedRefState {
    cells: std::sync::RwLock<rustc_hash::FxHashSet<usize>>,
    registered_roots: std::sync::Mutex<rustc_hash::FxHashSet<usize>>,
    image_count: usize,
    paused: std::sync::atomic::AtomicBool,
    retired: std::sync::atomic::AtomicBool,
    interruption: std::sync::OnceLock<&'static str>,
    quiesced: std::sync::atomic::AtomicBool,
    active: std::sync::Mutex<usize>,
    idle: std::sync::Condvar,
}

/// Keeps the owner gate live until the reader has finished or unwound.
pub struct SharedRefJob {
    state: std::sync::Arc<SharedRefState>,
    completed: bool,
}

impl SharedRefJob {
    /// A speculative result that needs the owner invalidates the other
    /// readers, which may be waiting for its preliminary proof.
    pub fn interrupt(&self, reason: &'static str) -> bool {
        self.state.interrupt(reason)
    }

    pub fn finish(mut self, succeeded: bool) {
        self.state.end_job(succeeded);
        self.completed = true;
    }
}

impl Drop for SharedRefJob {
    fn drop(&mut self) {
        if !self.completed { self.state.end_job(false); }
    }
}

impl SharedRefState {
    pub fn new(cells: rustc_hash::FxHashSet<usize>, image_count: usize) -> std::sync::Arc<Self> {
        std::sync::Arc::new(Self {
            cells: std::sync::RwLock::new(cells), registered_roots: std::sync::Mutex::new(rustc_hash::FxHashSet::default()),
            image_count, paused: std::sync::atomic::AtomicBool::new(false),
            retired: std::sync::atomic::AtomicBool::new(false),
            interruption: std::sync::OnceLock::new(),
            quiesced: std::sync::atomic::AtomicBool::new(false), active: std::sync::Mutex::new(0), idle: std::sync::Condvar::new(),
        })
    }

    pub fn retired(&self) -> bool { self.retired.load(std::sync::atomic::Ordering::Acquire) }
    fn paused(&self) -> bool { self.paused.load(std::sync::atomic::Ordering::Acquire) }
    // An owner write closes admission and waits before touching the slot.
    // Accepted jobs still see unchanged values. A forbidden reader action
    // invalidates its result even when a nested Lean task catches the trap.
    pub fn interruption(&self) -> Option<&'static str> { self.interruption.get().copied() }
    fn interrupted(&self) -> bool { self.interruption().is_some() }
    fn interrupt(&self, reason: &'static str) -> bool {
        let first = self.interruption.set(reason).is_ok();
        self.retired.store(true, std::sync::atomic::Ordering::Release);
        first
    }
    pub fn image_count(&self) -> usize { self.image_count }
    fn quiesced(&self) -> bool { self.quiesced.load(std::sync::atomic::Ordering::Acquire) }
    pub fn begin_job(self: &std::sync::Arc<Self>) -> Option<SharedRefJob> {
        let mut active = self.active.lock().expect("command reader gate");
        if self.retired() || self.paused() { return None; }
        *active += 1;
        Some(SharedRefJob { state: std::sync::Arc::clone(self), completed: false })
    }
    pub fn end_job(&self, succeeded: bool) {
        let mut active = self.active.lock().expect("command reader gate");
        *active = active.checked_sub(1).expect("reader job was active");
        if !succeeded { self.retired.store(true, std::sync::atomic::Ordering::Release); }
        if *active == 0 {
            // An interrupted proof hands its effects back to the owner.
            // Its next write must still pass through the owner hook.
            if self.retired() && !self.interrupted() { self.quiesced.store(true, std::sync::atomic::Ordering::Release); }
            self.idle.notify_all();
        }
    }
    pub fn retire_and_wait(&self) {
        self.retired.store(true, std::sync::atomic::Ordering::Release);
        self.pause_and_wait();
    }

    fn pause_and_wait(&self) {
        let mut active = self.active.lock().expect("command reader gate");
        self.paused.store(true, std::sync::atomic::Ordering::Release);
        while *active != 0 { active = self.idle.wait(active).expect("command reader gate"); }
        self.quiesced.store(true, std::sync::atomic::Ordering::Release);
    }
    fn resume(&self) {
        let active = self.active.lock().expect("command reader gate");
        assert!(*active == 0 && self.quiesced() && self.paused());
        self.quiesced.store(false, std::sync::atomic::Ordering::Release);
        self.paused.store(false, std::sync::atomic::Ordering::Release);
    }

    fn contains(&self, addr: usize) -> bool { self.cells.read().expect("command reader cells").contains(&addr) }
    fn register(&self, cells: impl IntoIterator<Item = usize>) {
        self.cells.write().expect("command reader cells").extend(cells);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SharedRefRole { Owner, Reader }

pub struct Rt<H: Host> {
    pub fns: Functions<H>,
    /// Typed primitives whose signatures disagree with the declarations added since [`Rt::refuse_signature_errors`].
    pub(crate) signature_errors: Vec<String>,
    /// The functions of [`crate::calls::CALLS`], by index: each one's id here, or [`UNRESOLVED`] ([`Rt::resolve_calls`]).
    pub(crate) calls: Vec<u32>,
    linked: std::cell::OnceCell<LinkDirectory>,
    by_name: NameMap<u32>,
    /// The names the process this one was forked from registered ([`Rt::begin_learning`]), read here and never written:
    /// a forked lane registers into `by_name`, a table of its own, so that it copies none of the inherited table's
    /// pages.
    inherited_by_name: NameMap<u32>,
    pub(crate) imported_names: crate::load::FunctionIndex,
    /// The hashes (`hash_bytes`) of every dot-separated suffix of the registered primitives', overrides' and
    /// specialized overrides' names: a name whose last component's text is none of them is none of theirs, nor is a
    /// specialization of one unless the name before its `_at_`/`spec_` component ends in one.
    registered_suffixes: rustc_hash::FxHashSet<u64>,
    prims: ByText<H>,
    overrides: ByText<H>,
    /// Overrides of a function together with its specializations (`f._at_.g.spec_i`, their `_redArg` variants).
    specialized: ByText<H>,
    /// Original reduced bodies behind full-arity overrides, without the adapter back to the override.
    pub(crate) reduced_original: FxHashMap<u32, u32>,
    pub(crate) exported_original: FxHashMap<u32, u32>,
    pub(crate) export_symbols: std::sync::Arc<FxHashMap<String, u32>>,
    /// Initializers: a nullary declaration's value is computed by the `IO` action of its `[init]` function.
    pub inits: FxHashMap<u32, u32>,
    /// Unconditional cross-module duplicate IR declaration or `@[export]` symbol pairs `(a, b)`.
    pub ir_dup_collisions: Vec<(u32, u32)>,
    /// Unconditional cross-module `(provider_mod, consumer_mod)` pairs from `@[extern]`->`@[export]` and `[init]` links.
    pub extern_links: Vec<(u32, u32)>,
    /// The regular `[init]` initializers of declarations whose module's initialization waits for an import
    /// ([`Rt::run_pending_init`]): until then, reading the declaration fails, as stock's interpreter refuses an
    /// uninitialized `[init]` declaration.
    pub uninitialized: FxHashMap<u32, u32>,
    pub(crate) stack: Stack,
    /// By function id, how a call from IR runs it, once known.
    entry: Entries<H>,
    pub host: H,
    /// The externs a primitive implements that the functions run so far call (Lean's `@[extern]` declarations, by
    /// function id), as a compiled program's code references them.
    pub externs_reached: rustc_hash::FxHashSet<u32>,
    pub trace: bool,
    /// Check each function's ownership discipline ([`crate::ownership::check`]) before it first runs interpreted.
    pub check_ownership: bool,
    /// Print every frame of a trap's context to stderr.
    pub trace_frames: bool,
    /// A sampling profile of the IR functions running, when set.
    pub profile: Option<Profile>,
    pub meter: Option<RunMeter>,
    pub categories: Option<CategoryProfile>,
    /// The bodies calls of a function run inline (`None` for one called normally), on first use.
    inline_bodies: FxHashMap<u32, Option<Rc<Code>>>,
    /// Name-based builtin classification for primitives, cached lazily on first bytecode compile.
    primitive_builtins: std::cell::RefCell<FxHashMap<u32, Option<Bi>>>,
    /// The IR functions running, innermost last, for the context of a trap.
    pub frames: Vec<u32>,
    /// The current fiber is constructing the lazy part of an import.
    pub(crate) import_thunks: bool,
    /// The live stack at a trap's origin, retained while calls unwind.
    pub(crate) trapped_frames: Vec<u32>,
    /// The number of `[init]` initializers running (`IO.initializing`).
    pub initializing: u32,
    /// The declarations with initializers (`IO Unit` ones and those giving a declaration's value), in the order stock
    /// Lean runs them.
    pub init_order: Vec<u32>,
    /// Startup initializers completed in source order for another runtime using this function directory.
    pub initialized_startup: Vec<u32>,
    /// Where each of the imported initializers [`crate::load::load`] listed in `init_order` comes from, in its order:
    /// its image's index and whether it is a regular `[init]` (not `[builtin_init]`). The host takes it with the
    /// order, to run the initializers of the images a program imports and keep the others for an import at run time.
    pub init_origins: Vec<(usize, bool)>,
    /// Open files and child processes.
    pub io: crate::prims::io::Io,
    /// The task manager.
    pub tasks: crate::tasks::Tasks,
    /// Results from other threads waiting to be published on this runtime.
    pub(crate) background_tasks: Vec<crate::tasks::Completion<H>>,
    /// Native code, once loaded.
    pub(crate) native: Option<Box<crate::native::State>>,
    /// Compiled native code for host-overridden functions and `_redArg` expansions, used by [`Rt::call_ir`].
    pub(crate) fallback_native: FxHashMap<u32, crate::native::NativeFn>,
    /// Prepared code kept across runs ([`Rt::open_prepared`]).
    pub(crate) prepared: Option<Box<crate::prepared::Store>>,
    /// The value last taken from each converted cell (an escaped or shared one, `ST.Ref.take`), unowned, by the cell's
    /// address: the cell's next write offers it to the host as the value it replaces ([`Host::retain_cell_value`]).
    pub(crate) taken: rustc_hash::FxHashMap<usize, usize>,
    shared_init_roots: FxHashMap<usize, Obj>,
    /// Initialized cells whose contents the owner changed since the preceding reader.
    changed_cells: FxHashMap<usize, Obj>,
    /// What this forked process learns for its parent ([`crate::learned`]).
    pub(crate) learning: Option<Box<crate::learned::Learning>>,
    /// The constants forked processes learned as computed without an effect, which [`Rt::absorb`] may compute.
    pub(crate) pure_constants: rustc_hash::FxHashSet<u32>,
    /// Whether [`Rt::absorb`] computes a constant now: one outside [`Self::pure_constants`] is not computed on the way.
    pub(crate) absorbing: bool,
    /// The key of the function directory the imports were numbered by, when they come from or go to the directory
    /// cache: runs under the same key number every imported function alike.
    pub(crate) directory_key: Option<blake3::Hash>,
    /// Trusted read directories and optional writable directory for persisted native slot sidecars (`.slots-*`).
    pub(crate) slots_cache: crate::native::SlotsCache,
    /// Address of the current module's `fileName` string object (`0` outside a module).
    pub(crate) file_name_ptr: usize,
    /// Whether Lean code inspected the content, length, hash, or equality of the current module's `fileName`.
    pub(crate) file_name_observed: bool,
    /// Whether `ST.Ref` undo tracking is active for a perturbed-prefix non-interference probe.
    pub(crate) ref_undo_active: bool,
    /// Optional `[min, max)` cell-context range identifying `ST.Ref`s allocated inside the active
    /// probe scope (including natively allocated cells via `Form::RefMk`), which are local state
    /// and excluded from pre-existing `ST.Ref` undo tracking.
    pub(crate) ref_undo_local_context: Option<(usize, usize)>,
    /// Pre-existing `ST.Ref` snapshots and newly-created ref/promise addresses for the active probe scope.
    pub(crate) ref_undo: Option<RefUndoLog>,
    /// The enclosing probe scopes' `(local_context, log)`, innermost last, while a probe scope is nested in another.
    pub(crate) ref_undo_stack: Vec<(Option<(usize, usize)>, Option<RefUndoLog>)>,
    shared_refs: Option<(std::sync::Arc<SharedRefState>, SharedRefRole)>,
}

/// Undo log of pre-existing `ST.Ref` mutations during a single non-interference probe scope.
#[derive(Default)]
pub struct RefUndoLog {
    /// Addresses of `ST.Ref` / `IO.Promise` cells allocated inside the scope (excluded as local state).
    pub created: rustc_hash::FxHashSet<usize>,
    /// Pre-mutation `(ref_obj, original_value)` for each pre-existing `ST.Ref` modified in the scope.
    pub originals: rustc_hash::FxHashMap<usize, (Obj, Obj)>,
    /// True if a non-undoable side effect occurred (e.g. resolving a pre-existing `IO.Promise`).
    pub non_undoable: bool,
}

thread_local! {
    static FILE_NAME_CAPI: std::cell::Cell<(usize, bool)> = const { std::cell::Cell::new((0, false)) };
    static REF_UNDO_WATCH: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static COMMAND_RUNTIME: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Whether `ST.Ref` undo tracking is currently armed on this thread (disables the `Bi::RefTake` fast path).
#[inline(always)]
pub(crate) fn ref_cross_runtime() -> bool { COMMAND_RUNTIME.get() != 0 }

/// A native environment lookup can await another command while it
/// borrows the runtime. Park its task manager for the duration, just as
/// when waiting for a worker's reply with the runtime borrowed mutably.
pub fn wait_for_command<T>(wait: impl FnOnce() -> T) -> T {
    crate::tasks::while_parked(COMMAND_RUNTIME.get(), wait)
}

pub(crate) fn ref_undo_watching() -> bool {
    REF_UNDO_WATCH.with(|c| c.get())
}

/// Record C-ABI string operations touching the active module's `fileName` object.
#[inline(always)]
pub(crate) fn observe_str_capi(addr: usize) {
    FILE_NAME_CAPI.with(|cell| {
        let (ptr, observed) = cell.get();
        if !observed && ptr != 0 && addr == ptr {
            cell.set((ptr, true));
        }
    });
}

impl<H: Host> Rt<H> {
    pub fn new(host: H) -> Self {
        Rt { linked: Default::default(), registered_suffixes: Default::default(), fns: Functions::new(), signature_errors: Vec::new(), calls: Vec::new(), imported_names: Default::default(), by_name: Default::default(), inherited_by_name: Default::default(), prims: ByText(FxHashMap::default()), overrides: ByText(FxHashMap::default()), specialized: ByText(FxHashMap::default()), reduced_original: FxHashMap::default(), exported_original: FxHashMap::default(), export_symbols: std::sync::Arc::new(FxHashMap::default()), inits: FxHashMap::default(), ir_dup_collisions: Vec::new(), extern_links: Vec::new(), uninitialized: FxHashMap::default(), stack: Stack::new(), entry: Entries::new(), host, externs_reached: Default::default(), trace: false, check_ownership: false, trace_frames: false, profile: None, meter: None, categories: None, inline_bodies: FxHashMap::default(), primitive_builtins: Default::default(), frames: Vec::new(), import_thunks: false, trapped_frames: Vec::new(), initializing: 0, init_order: Vec::new(), initialized_startup: Vec::new(), init_origins: Vec::new(), io: Default::default(), tasks: crate::tasks::Tasks::new(), background_tasks: Vec::new(), native: None, fallback_native: FxHashMap::default(), prepared: None, taken: Default::default(), shared_init_roots: FxHashMap::default(), changed_cells: FxHashMap::default(), learning: None, pure_constants: Default::default(), absorbing: false, directory_key: None, slots_cache: Default::default(), file_name_ptr: 0, file_name_observed: false, ref_undo_active: false, ref_undo_local_context: None, ref_undo: None, ref_undo_stack: Vec::new(), shared_refs: None }
    }

    /// Configure where resolved native call-slot sidecars are read from and persisted.
    pub fn set_slots_cache(&mut self, cache: crate::native::SlotsCache) {
        self.slots_cache = cache;
    }

    /// Hide imported IR declarations and `@[export]` symbols belonging to images outside `in_scope`
    /// so later workspace declarations cannot inherit heads or exports from unrelated shared-cache images.
    /// Must be called right after `load::load`, before any imported functions are materialized or shared.
    pub fn restrict_imported_modules(&mut self, im: &crate::images::Images, in_scope: &[bool]) {
        {
            let imported = std::sync::Arc::get_mut(&mut self.fns.imported)
                .expect("unshared imported functions before startup restriction");
            match &mut imported.storage {
                ImportedStorage::Mapped { src, chunks, .. } => {
                    debug_assert!(chunks.iter().all(|c| c.get().is_none()), "mapped chunks materialized before restriction");
                    src.set_allowed_modules(in_scope.to_vec().into_boxed_slice());
                }
                ImportedStorage::Eager(fns) => {
                    let regions = crate::load::Regions::new(im);
                    for fun in fns.iter_mut() {
                        if let Some(addr) = fun.head.as_ref().map(Head::source_addr)
                            && let Some(loc) = regions.locate(addr)
                            && loc.region != u32::MAX
                            && !in_scope.get((loc.region / 2) as usize).copied().unwrap_or(false)
                        {
                            fun.head = None;
                            if !fun.host && !fun.kind.is_prim() {
                                fun.kind = Kind::Missing;
                            }
                        }
                    }
                }
            }
        }
        if !self.export_symbols.is_empty() {
            let filtered: FxHashMap<String, u32> = self
                .export_symbols
                .iter()
                .filter(|&(_, &id)| self.fns.quick_decl_addr(id as usize).is_some())
                .map(|(sym, &id)| (sym.clone(), id))
                .collect();
            self.export_symbols = std::sync::Arc::new(filtered);
        }
        self.reduced_original.retain(|&k, &mut v| {
            self.fns.quick_decl_addr(k as usize).is_some()
                && self.fns.quick_decl_addr(v as usize).is_some()
        });
        self.exported_original.retain(|&k, &mut v| {
            self.fns.quick_decl_addr(k as usize).is_some()
                && self.fns.quick_decl_addr(v as usize).is_some()
        });
    }

    /// Track observations of the current module's `fileName` string object at `addr`.
    pub fn track_file_name(&mut self, addr: usize) {
        self.file_name_ptr = addr;
        self.file_name_observed = false;
        FILE_NAME_CAPI.with(|c| c.set((addr, false)));
        if let Some(n) = &self.native {
            n.ctx.file_name_ptr.set(addr as u64);
            n.ctx.file_name_observed.set(0);
        }
    }

    /// Stop tracking the current module's `fileName` and return whether its value was inspected.
    pub fn clear_file_name(&mut self) -> bool {
        let observed = self.file_name_observed();
        self.file_name_ptr = 0;
        self.file_name_observed = false;
        FILE_NAME_CAPI.with(|c| c.set((0, false)));
        if let Some(n) = &self.native {
            n.ctx.file_name_ptr.set(0);
            n.ctx.file_name_observed.set(0);
        }
        observed
    }

    /// Whether the current module's `fileName` string has been inspected so far.
    pub fn file_name_observed(&self) -> bool {
        self.file_name_observed
            || FILE_NAME_CAPI.with(|c| c.get().1)
            || self.native.as_ref().is_some_and(|n| n.ctx.file_name_observed.get() != 0)
    }

    /// Override the current module's `fileName` observation flag (used around `include_str` of a static relative literal).
    pub fn set_file_name_observed(&mut self, observed: bool) {
        self.file_name_observed = observed;
        let ptr = self.file_name_ptr;
        FILE_NAME_CAPI.with(|c| c.set((ptr, observed)));
        if let Some(n) = &self.native {
            n.ctx.file_name_observed.set(observed as u64);
        }
    }

    /// Note that a string operation inspected the string object at `addr`.
    #[inline(always)]
    pub fn observe_str(&mut self, addr: usize) {
        if addr != 0 && addr == self.file_name_ptr {
            self.file_name_observed = true;
        }
    }

    /// Begin recording pre-existing `ST.Ref` mutations and `IO.Promise` resolutions for rollback and
    /// non-interference comparison. When `local_context` is `Some((min, max))`, non-persistent,
    /// non-shared `ST.Ref`s whose `cell_context()` lies in `[min, max)` were allocated inside this
    /// scope (including inline native `Form::RefMk` allocations) and are excluded as local state.
    /// A scope begun inside another is nested in it: the enclosing scope resumes when it ends.
    pub fn begin_ref_undo(&mut self, local_context: Option<(usize, usize)>) {
        if self.ref_undo_active {
            let outer = (self.ref_undo_local_context.take(), self.ref_undo.take());
            self.ref_undo_stack.push(outer);
        }
        self.ref_undo_active = true;
        self.ref_undo_local_context = local_context;
        self.ref_undo = None;
        REF_UNDO_WATCH.with(|c| c.set(true));
    }

    /// End `ST.Ref` mutation recording and return the collected undo log. When the scope was nested, the enclosing
    /// scope resumes and takes what the nested one recorded that it would have recorded itself: the original values of
    /// references that are pre-existing for it, the references created since it began, and whether anything was not
    /// undoable.
    pub fn end_ref_undo(&mut self) -> RefUndoLog {
        let log = self.ref_undo.take().unwrap_or_default();
        let Some((outer_context, outer_log)) = self.ref_undo_stack.pop() else {
            self.ref_undo_active = false;
            self.ref_undo_local_context = None;
            REF_UNDO_WATCH.with(|c| c.set(false));
            return log;
        };
        self.ref_undo_local_context = outer_context;
        let mut outer = outer_log.unwrap_or_default();
        for (&addr, (reference, original)) in &log.originals {
            if let Some((min_ctx, max_ctx)) = outer_context {
                let r = reference.borrow();
                let ctx = r.cell_context();
                if !r.is_persistent() && !r.is_shared_cell() && ctx >= min_ctx && ctx < max_ctx {
                    continue;
                }
            }
            if !outer.created.contains(&addr) && !outer.originals.contains_key(&addr) {
                outer.originals.insert(addr, (reference.clone(), original.clone()));
            }
        }
        outer.created.extend(log.created.iter().copied());
        outer.non_undoable |= log.non_undoable;
        self.ref_undo = Some(outer);
        log
    }

    /// Run `f` with `ST.Ref` undo recording paused, for writes that restore recorded values.
    pub fn without_ref_undo<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let active = std::mem::replace(&mut self.ref_undo_active, false);
        let watch = REF_UNDO_WATCH.with(|c| c.replace(false));
        let result = f(self);
        self.ref_undo_active = active;
        REF_UNDO_WATCH.with(|c| c.set(watch));
        result
    }

    /// Record a freshly allocated `ST.Ref` or `IO.Promise` inside the active undo scope.
    #[inline(always)]
    pub(crate) fn note_ref_created(&mut self, addr: usize) {
        if self.ref_undo_active {
            self.ref_undo.get_or_insert_with(RefUndoLog::default).created.insert(addr);
        }
    }

    pub fn set_shared_refs(&mut self, state: std::sync::Arc<SharedRefState>, role: SharedRefRole) {
        COMMAND_RUNTIME.set(self.tasks.owner_id());
        self.shared_refs = Some((state, role));
    }

    pub fn clear_shared_refs(&mut self) {
        COMMAND_RUNTIME.set(0);
        self.shared_refs = None;
        self.shared_init_roots.clear();
        self.changed_cells.clear();
    }

    pub fn shared_ref_state(&self) -> Option<(&std::sync::Arc<SharedRefState>, SharedRefRole)> {
        self.shared_refs.as_ref().map(|(state, role)| (state, *role))
    }

    pub fn check_reader_side_effect(&self) -> R<()> {
        if let Some((state, SharedRefRole::Reader)) = &self.shared_refs {
            state.interrupt("external IO");
            return trap("command reader performed external IO");
        }
        Ok(())
    }

    // An interrupted job's result is discarded, but its remaining
    // reads still have the original initialized graph. The owner waits
    // for every admitted job before any mutation, including a take.
    /// A reader may evaluate an initialized thunk in its own runtime.
    /// The owner can publish a result containing private handles only
    /// after every reader has released the initialized graph.
    pub(crate) fn reader_forces_locally(&mut self, thunk: Ref<'_>) -> R<bool> {
        let Some((state, role)) = &self.shared_refs else { return Ok(false) };
        if !state.contains(thunk.addr()) { return Ok(false); }
        if *role == SharedRefRole::Reader { return Ok(true); }
        self.check_shared_ref_write(thunk)?;
        Ok(false)
    }

    pub(crate) fn check_shared_ref_write(&mut self, reference: Ref<'_>) -> R<()> {
        if reference.is_shared_cell()
            && let Some((state, role)) = &self.shared_refs
            && state.contains(reference.addr()) {
            match role {
                SharedRefRole::Reader => {
                    state.interrupt("initialized reference write");
                    return trap("command reader wrote an initialized reference");
                }
                SharedRefRole::Owner => {
                    let state = std::sync::Arc::clone(state);
                    if !state.quiesced() {
                        let active = self.tasks.is_active();
                        self.tasks.set_active(false);
                        state.pause_and_wait();
                        self.tasks.set_active(active);
                        if state.interrupted() { H::readers_interrupted(self)?; }
                    }
                    // Capture the cell, not the value. Ref.modify can leave it
                    // empty between take and put, and can write other cells.
                    if !state.retired() {
                        self.changed_cells.entry(reference.addr()).or_insert_with(|| reference.to_owned());
                    }
                }
            }
        }
        Ok(())
    }

    /// Called only at a command boundary. The owner has finished all
    /// writes, and the gate still excludes every accepted or queued job.
    pub fn prepare_shared_refs(&mut self) -> Result<(), String> {
        let Some((state, SharedRefRole::Owner)) = &self.shared_refs else { return Ok(()) };
        if state.retired() { return Err("command reader retired".into()); }
        if self.changed_cells.is_empty() { return Ok(()); }
        let state = std::sync::Arc::clone(state);
        let roots: Vec<_> = self.changed_cells.drain().map(|(_, c)| c).collect();
        match self.prepare_initialized_roots(&roots) {
            Ok(cells) => {
                state.register(cells);
                state.resume();
                Ok(())
            }
            Err((_, kind)) => {
                state.retire_and_wait();
                Err(format!("changed initialized value contains {kind:?}"))
            }
        }
    }

    /// Record the pre-mutation value of `reference` if it is a pre-existing `ST.Ref` in the active undo scope.
    #[inline(always)]
    pub(crate) fn note_ref_before_write(&mut self, reference: Ref<'_>) {
        if !self.ref_undo_active {
            return;
        }
        if let Some((min_ctx, max_ctx)) = self.ref_undo_local_context {
            let ctx = reference.cell_context();
            if !reference.is_persistent() && !reference.is_shared_cell() && ctx >= min_ctx && ctx < max_ctx {
                return;
            }
        }
        let log = self.ref_undo.get_or_insert_with(RefUndoLog::default);
        let addr = reference.addr();
        if log.created.contains(&addr) || log.originals.contains_key(&addr) {
            return;
        }
        if reference.cell_value_addr() == 0 {
            log.non_undoable = true;
        } else {
            log.originals.insert(addr, (reference.to_owned(), reference.read_ref_cell(false)));
        }
    }

    /// Record that a pre-existing `IO.Promise` was resolved inside the active undo scope.
    #[inline(always)]
    pub(crate) fn note_promise_resolve(&mut self, promise: Ref<'_>) {
        if !self.ref_undo_active {
            return;
        }
        if let Some((min_ctx, max_ctx)) = self.ref_undo_local_context {
            let ctx = promise.cell_context();
            if !promise.is_persistent() && !promise.is_shared_cell() && ctx >= min_ctx && ctx < max_ctx {
                return;
            }
        }
        let log = self.ref_undo.get_or_insert_with(RefUndoLog::default);
        if !log.created.contains(&promise.addr()) {
            log.non_undoable = true;
        }
    }

    /// Restore every pre-existing `ST.Ref` recorded in `log` to its pre-scope value.
    pub fn rollback_ref_undo(&mut self, log: &RefUndoLog) -> R<()> {
        self.without_ref_undo(|rt| {
            for (ref_obj, orig_val) in log.originals.values() {
                let _ = crate::prims::sys::swap_ref(rt, ref_obj.borrow(), orig_val.clone())?;
            }
            Ok(())
        })
    }

    /// Replace the temporary cold-load name hash map with a compact imported `FunctionIndex` and trim slack.
    pub(crate) fn compact_imported_index(&mut self) {
        self.imported_names = crate::load::FunctionIndex::new_prefix(&self.fns, self.fns.imported_len());
        self.by_name = Default::default();
        self.entry.shrink_to_fit();
    }

    /// Share the immutable import directory with a runtime loaded from the same images.
    pub fn shared_functions(&self) -> SharedFunctions<H> { self.fns.share_imported() }

    /// Seal the functions added so far as the immutable imported directory.
    pub fn finish_imports(&mut self) { self.fns.finish_imports(); }

    /// The imported functions have the same IDs in every runtime using this directory.
    pub fn imported_function_count(&self) -> usize { self.fns.imported_len() }

    /// The functions this runtime has beyond its imports, and its replacements of imported ones, for another runtime
    /// of this process ([`Rt::install_local_decls`]): each one's ID here, name and current declaration, the
    /// declarations marked shared between threads. A function this runtime registers (a host primitive known by name)
    /// is installed by name. One with neither a declaration nor a registration (a name referenced only, or a head given
    /// decoded) has nothing to install: [`LocalDecls::refused`] lists them.
    pub fn local_decls(&self) -> LocalDecls {
        let imported = self.fns.imported_len();
        let mut local = LocalDecls::default();
        let mut changed_ids: Vec<u32> = self.fns.changed.keys().copied().collect();
        changed_ids.sort_unstable();
        for id in changed_ids.into_iter().map(|i| i as usize).chain(imported..self.fns.len()) {
            let f = &self.fns[id];
            if id < imported {
                let Some(changed) = self.fns.changed.get(&(id as u32)).map(Box::as_ref) else { continue };
                let source = |f: &Fun<H>| f.head.as_ref().map(Head::source_addr);
                if source(changed) == self.fns.imported.quick_decl_addr(id) { continue; }
            }
            match f.head.as_ref().and_then(Head::source) {
                Some(decl) => {
                    // Shared between threads before the reference the packet takes, so that its counts are atomic.
                    decl.mark_mt();
                    local.decls.push((id as u32, f.name(), decl.to_owned()));
                    if let Some(&init) = self.inits.get(&(id as u32))
                        && let Some((value, root)) = self.initialized_value(id, self.entry[id])
                    {
                        let (_, values) = local.initialized.get_or_insert_with(|| (self.link_names().clone(), Vec::new()));
                        values.push((id as u32, init, value));
                        if let Some(root) = root { local.initialized_roots.push(root); }
                    }
                }
                _ if f.kind.is_prim() => local.registered.push((id as u32, f.name())),
                _ => local.refused.push((id as u32, f.name())),
            }
        }
        local
    }

    /// Install another runtime's [`Rt::local_decls`] here, over the same imports: each declaration under its name,
    /// replacing what the name had, and each registered function by its name. The ID here of each function installed,
    /// by its ID there. Runtimes with a shared directory use the same
    /// number, including for a name first referenced by a reader.
    pub fn install_local_decls(&mut self, local: &LocalDecls) -> FxHashMap<u32, u32> {
        let mut ids = FxHashMap::default();
        if let Some(directory) = self.linked.get().cloned() {
            let linked = directory.lock().expect("linked function names");
            self.reserve_links(&linked, linked.names.len());
        }
        for (id, name, decl) in &local.decls {
            let target = self.fun_id_of(*name);
            if self.fns.quick_decl_addr(target as usize) != Some(decl.borrow().addr()) {
                self.replace_ir_decl(decl.borrow());
            }
            ids.insert(*id, target);
        }
        for &(id, name) in &local.registered {
            ids.insert(id, self.fun_id_of(name));
        }
        // Install after the bodies. A nullary [init] declaration's IR
        // is unreachable, and re-running its initializer would give the
        // reader a different global reference or register a second linter.
        if let Some((source, values)) = &local.initialized {
            assert!(self.linked.get().is_some_and(|target| std::sync::Arc::ptr_eq(source, target)),
                "initialized declarations require a shared function directory");
            for root in &local.initialized_roots {
                self.shared_init_roots.entry(root.borrow().addr()).or_insert_with(|| root.clone());
            }
            for &(id, init, value) in values {
                assert_eq!(ids[&id], id);
                self.uninitialized.remove(&id);
                self.inits.insert(id, init);
                self.entry[id as usize] = value.entry();
            }
        }
        ids
    }

    fn link_names(&self) -> &LinkDirectory {
        self.linked.get_or_init(|| {
            let mut ids = LinkNames::default();
            for (slot, f) in self.fns.added.iter().enumerate() {
                assert_eq!(ids.intern(f.name()), slot, "duplicate local function name");
            }
            std::sync::Arc::new(std::sync::Mutex::new(ids))
        })
    }

    /// Share the already linked import directory with another runtime in this process.
    pub fn shared_imports(&self) -> SharedImports<H> {
        let imported = self.fns.imported_len() as u32;
        let only_imported = |(name, target): (&u32, &u32)| *name < imported && *target < imported;
        SharedImports {
            linked: self.link_names().clone(),
            functions: self.fns.share_imported(),
            names: if self.imported_names.is_empty() {
                crate::load::FunctionIndex::new_prefix(&self.fns, imported as usize)
            } else { self.imported_names.clone() },
            reduced: self.reduced_original.iter().filter(|entry| only_imported(*entry)).map(|(&a, &b)| (a, b)).collect(),
            exported: self.exported_original.iter().filter(|entry| only_imported(*entry)).map(|(&a, &b)| (a, b)).collect(),
            export_symbols: std::sync::Arc::clone(&self.export_symbols),
            inits: self.inits.iter().filter(|entry| only_imported(*entry)).map(|(&a, &b)| (a, b)).collect(),
            uninitialized: self.uninitialized.iter().filter(|entry| only_imported(*entry)).map(|(&a, &b)| (a, b)).collect(),
            key: self.directory_key,
        }
    }

    /// Install a linked directory without decoding its image declarations again.
    pub(crate) fn install_shared_imports(&mut self, shared: SharedImports<H>) {
        assert!(self.entry.is_empty(), "shared imports require a fresh runtime");
        assert!(self.linked.set(shared.linked).is_ok(), "shared imports installed once");
        self.entry.resize_slow(shared.functions.0.len());
        self.fns.install_shared_empty(shared.functions);
        self.imported_names = shared.names;
        self.reduced_original = shared.reduced;
        self.exported_original = shared.exported;
        self.export_symbols = shared.export_symbols;
        self.inits = shared.inits;
        self.uninitialized = shared.uninitialized;
        self.directory_key = shared.key;
    }

    /// Keep local function changes while replacing the import base with the shared directory.
    pub fn install_shared_functions(&mut self, shared: SharedFunctions<H>) {
        self.fns.install_shared(shared);
    }

    fn initialized_value(&self, id: usize, entry: Entry<H>) -> Option<(InitializedValue, Option<Obj>)> {
        Some(match entry {
            Entry::Const(value) => {
                let head = self.fns[id].head.as_ref().expect("an initialized constant's declaration");
                let root = if head.ret_is_obj() && value & 1 == 0 {
                    // SAFETY: `Entry::Const` for an object return type holds a persistent live Lean object.
                    let root = unsafe { Ref::from_word(value) };
                    assert!(root.is_persistent(), "an initialized constant must be persistent");
                    root.mark_mt();
                    Some(root.to_owned())
                } else { None };
                (InitializedValue::Persistent(value), root)
            }
            Entry::ConstShared(value) => {
                // SAFETY: `Entry::ConstShared` holds a shared thread-safe Lean object with a permanent reference.
                let root = unsafe { Ref::from_word(value) };
                assert!(root.is_mt(), "a shared initialized constant must be thread-safe");
                (InitializedValue::Shared(value), Some(root.to_owned()))
            }
            _ => return None,
        })
    }

    /// Share the initialized import values, leaving runtime-owned constants
    /// to their initializers in the new runtime.
    pub fn initialized_constants(&self, private: &[u32]) -> InitializedConstants {
        let imported = self.fns.imported_len();
        let mut roots = Vec::new();
        let values = self.entry.iter_non_slow(imported).filter_map(|(id, entry)| {
            let f = id as u32;
            if private.contains(&f) { return None; }
            // A computed nullary declaration can cache this runtime's native handles.
            if self.host.can_hold_local_handles() && !self.inits.contains_key(&f) { return None; }
            let (value, root) = self.initialized_value(id, entry)?;
            if let Some(root) = root { roots.push(root); }
            Some((f, self.fns[id].name_addr(), value))
        }).collect();
        InitializedConstants { imported, directory_key: self.directory_key, values, roots }
    }

    /// Visit every reachable initialized value before another runtime reads it.
    fn inspect_initialized_roots(&self, roots: &[Obj]) -> Result<rustc_hash::FxHashSet<usize>, (usize, ObjKind)> {
        let mut todo = Vec::new();
        let mut seen = rustc_hash::FxHashSet::default();
        let mut cells = rustc_hash::FxHashSet::default();
        for root in roots {
            todo.push(root.clone());
            while let Some(value) = todo.pop() {
                let r = value.borrow();
                if r.is_scalar() || !seen.insert(r.addr()) { continue; }
                match r.object_kind() {
                    ObjKind::Ref => {
                        if !r.is_shared_cell() { return Err((root.borrow().addr(), ObjKind::Ref)); }
                        cells.insert(r.addr());
                        if self.taken.contains_key(&r.addr()) { return Err((root.borrow().addr(), ObjKind::Ref)); }
                        todo.push(r.read_ref_cell(false));
                    }
                    ObjKind::Ctor(_) | ObjKind::Array | ObjKind::Closure => {
                        todo.extend(r.children().map(Ref::to_owned));
                    }
                    ObjKind::Task if r.task_state().stable => {
                        if let Some(value) = r.task_result() { todo.push(value.to_owned()); }
                    }
                    ObjKind::Thunk if r.thunk_value_ref().is_some() => {
                        // A forced thunk keeps its published value for the
                        // lifetime of the thunk. Inspect it like a pure task.
                        todo.push(r.thunk_value_owned().expect("forced thunk"));
                    }
                    ObjKind::Thunk if r.is_shared_cell() => {
                        let Some(f) = r.thunk_take_shared_closure() else {
                            return Err((root.borrow().addr(), ObjKind::Thunk));
                        };
                        if !f.borrow().is_shared_cell() || f.borrow().closure().is_none() {
                            r.thunk_restore_closure(f);
                            return Err((root.borrow().addr(), ObjKind::Thunk));
                        }
                        todo.push(f.clone());
                        r.thunk_restore_closure(f);
                        cells.insert(r.addr());
                    }
                    ObjKind::External | ObjKind::Promise | ObjKind::Thunk | ObjKind::Task => {
                        return Err((root.borrow().addr(), r.object_kind()));
                    }
                    _ => {}
                }
            }
        }
        Ok(cells)
    }

    /// Under exclusive ownership, an initialized reference can contain
    /// terms represented by this runtime's native handles. Keep the cell
    /// identity and replace only those representations with constructors.
    fn prepare_initialized_roots(&mut self, roots: &[Obj]) -> Result<rustc_hash::FxHashSet<usize>, (usize, ObjKind)> {
        loop {
            let error = match self.inspect_initialized_roots(roots) {
                Ok(cells) => return Ok(cells),
                Err(e @ (_, ObjKind::External)) => e,
                Err(e) => return Err(e),
            };
            let cell = roots.iter().find(|r| r.borrow().addr() == error.0).expect("initialized root").borrow();
            if cell.object_kind() != ObjKind::Ref { return Err(error); }
            let value = cell.read_ref_cell(false);
            let portable = H::share_cell_value(self, value.borrow()).map_err(|_| error)?;
            if value.borrow().same(portable.borrow()) { return Err(error); }
            self.inspect_initialized_roots(std::slice::from_ref(&portable)).map_err(|_| error)?;
            drop(cell.swap_shared_ref(portable));
        }
    }

    pub fn initialized_ref_cells(&mut self, initialized: &InitializedConstants) -> Result<rustc_hash::FxHashSet<usize>, String> {
        self.prepare_initialized_roots(&initialized.roots).map_err(|(addr, kind)| {
            let id = initialized.values.iter().find(|(_, _, v)| match *v {
                InitializedValue::Persistent(word) | InitializedValue::Shared(word) => word as usize == addr,
            }).expect("initialized root");
            format!("initialized {} contains {kind:?}", self.name_of(id.0))
        })
    }

    /// Register initialized values from the current module before its declarations enter a reader job.
    pub fn register_local_initialized(&mut self, local: &LocalDecls) -> Result<(), String> {
        let Some((state, SharedRefRole::Owner)) = &self.shared_refs else {
            return Err("local initialized values need an owner reader gate".into());
        };
        let state = std::sync::Arc::clone(state);
        let fresh: Vec<_> = {
            let known = state.registered_roots.lock().expect("command reader roots");
            local.initialized_roots.iter().filter(|root| !known.contains(&root.borrow().addr())).cloned().collect()
        };
        let cells = self.inspect_initialized_roots(&fresh)
            .map_err(|(_, kind)| format!("module initializer contains {kind:?}"))?;
        state.register(cells);
        let mut known = state.registered_roots.lock().expect("command reader roots");
        for root in fresh {
            let addr = root.borrow().addr();
            known.insert(addr);
            self.shared_init_roots.insert(addr, root);
        }
        Ok(())
    }

    /// Reuse initialized import values after verifying that the imported functions have the same IDs.
    pub fn install_initialized_constants(&mut self, initialized: InitializedConstants) {
        assert_eq!(self.fns.imported_len(), initialized.imported, "compiler imports differ");
        assert_eq!(self.directory_key, initialized.directory_key, "compiler function directory differs");
        self.shared_init_roots = initialized.roots.into_iter().map(|root| {
            let addr = root.borrow().addr();
            (addr, root)
        }).collect();
        for (id, name, value) in initialized.values {
            assert_eq!(self.fns[id as usize].name_addr(), name, "compiler function numbering differs");
            self.entry[id as usize] = value.entry();
        }
    }

    #[inline]
    fn meter_switch(&mut self, kind: u8) -> u8 {
        self.meter.as_mut().map_or(0, |m| m.switch(kind))
    }

    /// Register the primitive implementing the extern `name` (Lean's C runtime), before the IR is added.
    pub fn prim(&mut self, name: &str, f: Prim<H>, own: Own) {
        assert!(self.fns.is_empty(), "primitive {name} registered after the IR");
        self.register_suffixes(name);
        self.prims.insert(name, f, own);
    }

    fn register_suffixes(&mut self, name: &str) {
        self.registered_suffixes.insert(hash_bytes(name.bytes()));
        for (i, _) in name.match_indices('.') {
            self.registered_suffixes.insert(hash_bytes(name[i + 1..].bytes()));
        }
    }

    /// Replace the function `name`, whatever its IR, by a primitive (the host's boundary), before the IR
    /// is added. With [`Own::Borrow`] the interpreter releases the owned arguments after the primitive returns, so a
    /// primitive that runs the replaced IR for arguments it does not serve does so with [`Rt::fallback`]: a plain
    /// `call_ir` lets the IR consume them too, a double release.
    pub fn over(&mut self, name: &str, f: Prim<H>, own: Own) {
        assert!(self.fns.is_empty(), "override {name} registered after the IR");
        self.register_suffixes(name);
        self.overrides.insert(name, f, own);
    }

    /// Replace the function `name` by a typed primitive, whose signature [`Rt::add_decl`] checks against the IR
    /// declaration, before the IR is added.
    pub fn over_typed(&mut self, name: &str, f: crate::typed::Typed<H>) {
        assert!(self.fns.is_empty(), "override {name} registered after the IR");
        self.register_suffixes(name);
        self.overrides.insert(name, f.imp, Own::Typed(f.sig));
    }

    /// Replace the function of generated signature `S` by primitive `f`, before the IR is added.
    pub fn over_sig<S: crate::typed::Signature>(&mut self, f: crate::typed::SigFn<H, S>) {
        self.over_typed(S::NAME, f.typed());
    }

    /// Replace the function `name` and each of its specializations by a primitive, before the IR is added. The
    /// primitive sees the arguments of whichever variant was called (its declaration's parameters), taking them as
    /// `own` says, and runs that variant's IR for the arguments it does not serve: through [`Rt::fallback`] with
    /// [`Own::Borrow`], through [`Rt::fallback_given`] with [`Own::Decl`].
    pub fn over_specialized(&mut self, name: &str, f: Prim<H>, own: Own) {
        assert!(self.fns.is_empty(), "override {name} registered after the IR");
        self.register_suffixes(name);
        self.specialized.insert(name, f, own);
    }

    /// The names registered as primitives and overrides ([`Rt::prim`], [`Rt::over`], [`Rt::over_typed`],
    /// [`Rt::over_specialized`]) that no loaded function has: a registration that binds nothing. A specialized
    /// override binds the function of its name or a specialization named under it.
    pub fn unbound_registrations(&self) -> Vec<&str> {
        let loaded: Vec<String> = self.fns.iter().map(|f| f.name().to_string()).collect();
        let exact: rustc_hash::FxHashSet<&str> = loaded.iter().map(String::as_str).collect();
        let mut out: Vec<&str> = [&self.prims, &self.overrides].into_iter().flat_map(|t| t.names()).filter(|n| !exact.contains(n))
            .chain(self.specialized.names().filter(|n| !exact.contains(n) && !loaded.iter().any(|f| f.strip_prefix(*n).is_some_and(|r| r.starts_with('.')))))
            .collect();
        out.sort_unstable();
        out
    }

    /// The names registered as primitives and overrides, sorted.
    pub fn registered_names(&self) -> Vec<&str> {
        let mut out: Vec<&str> = [&self.prims, &self.overrides, &self.specialized].into_iter().flat_map(|t| t.names()).collect();
        out.sort_unstable();
        out
    }


    /// The arguments `args`, as function `f` takes them, that are not erased: what a function of `f`'s relevant
    /// parameters takes (an extern's `@[export]` implementation, as stock's `emitSimpleExternalCall` passes them; a
    /// `_redArg` variant).
    fn relevant_args(&self, f: u32, args: &[u64]) -> Vec<u64> {
        let h = self.fns[f as usize].head.as_ref().expect("a declared signature");
        h.params.iter().zip(args).filter_map(|(p, &a)| (p.ty != Ty::Erased).then_some(a)).collect()
    }

    /// Release the arguments `args` of the running function that its declaration takes owned: what a primitive of
    /// [`Own::Decl`] does with those it neither keeps nor passes on.
    pub fn release_given(&self, args: &[u64]) {
        self.release_owned(self.current(), args);
    }

    /// Resolve a lazily loaded specialization before its override inspects
    /// the argument types with [`Rt::object_arg`].
    pub fn resolve_current_head(&mut self) -> R<()> {
        let f = self.current();
        if self.fns[f as usize].head.is_none() {
            H::resolve(self, f)?;
            if self.fns[f as usize].head.is_none() {
                return trap(format!("no IR for {}", self.name_of(f)));
            }
        }
        Ok(())
    }

    /// Argument `i` of the running function's arguments `args`, borrowed while they are, when its declaration passes
    /// it as an object: what a primitive of positional arguments (a specialization's) reads.
    #[inline(always)]
    pub fn object_arg<'a>(&self, args: &'a [u64], i: usize) -> Option<Ref<'a>> {
        self.object_args(args, [i]).map(|[r]| r)
    }

    /// Arguments at `indices` of the running function's `args`, borrowed while they are, when the declaration passes
    /// each as an object (resolving the current function's signature once).
    #[inline(always)]
    pub fn object_args<'a, const N: usize>(&self, args: &'a [u64], indices: [usize; N]) -> Option<[Ref<'a>; N]> {
        let h = self.fns[self.current() as usize].head.as_ref()?;
        let params = &h.params;
        let mut out = [Ref::scalar(0); N];
        for (slot, i) in out.iter_mut().zip(indices) {
            let (p, &a) = (params.get(i)?, args.get(i)?);
            if !p.ty.is_obj() { return None; }
            // SAFETY: an object argument of the running call, alive while its arguments are.
            *slot = unsafe { <Ref<'a> as crate::typed::Param>::take(a) };
        }
        Some(out)
    }

    /// Release the arguments `args` of function `f` that its declaration takes owned.
    fn release_owned(&self, f: u32, args: &[u64]) {
        if let Some(h) = &self.fns[f as usize].head {
            for (p, &a) in h.params.iter().zip(args) {
                if !p.borrow && p.ty.is_obj() {
                    // SAFETY: parameter `p` is owned by the callee `f` and released after an `Own::Borrow` call.
                    drop(unsafe { Obj::from_word(a) });
                }
            }
        }
    }

    /// Run the original Lean implementation on the borrowed arguments received by an override.
    pub fn fallback(&mut self, args: &[u64]) -> R<u64> {
        self.fallback_passing(args, false)
    }

    /// [`Rt::fallback`] with the arguments as the running function's declaration takes them: those it takes owned
    /// are given.
    pub fn fallback_given(&mut self, args: &[u64]) -> R<u64> {
        self.fallback_passing(args, true)
    }

    fn fallback_passing(&mut self, args: &[u64], given: bool) -> R<u64> {
        let mut f = self.current();
        if let Some(&imp) = self.exported_original.get(&f) {
            let args = self.relevant_args(f, args);
            return if given { self.call(imp, &args) } else { self.call_borrowing(imp, &args) };
        }
        let reduced;
        let args = if let Some(&r) = self.reduced_original.get(&f) {
            reduced = self.relevant_args(f, args);
            f = r;
            reduced.as_slice()
        } else { args };
        if self.fns[f as usize].head.is_none() {
            H::resolve(self, f)?;
        }
        if !given && let Some(h) = &self.fns[f as usize].head {
            for (p, &a) in h.params.iter().zip(args) {
                if p.ty.is_obj() && !p.borrow {
                    // SAFETY: `a` is a live object argument borrowed by the caller and retained for the fallback call.
                    unsafe { Ref::from_word(a) }.retain_n(1);
                }
            }
        }
        self.call_ir(f, args)
    }

    /// Send the `_redArg` variants of replaced functions to the replacements (after the IR is added).
    pub fn link_reduced(&mut self) {
        if let Some(ids) = self.fns.mapped_primitive_candidates() {
            for f in ids {
                self.link_reduced_one(f as usize);
            }
        } else {
            for f in 0..self.fns.len() {
                self.link_reduced_one(f);
            }
        }
    }

    fn link_reduced_one(&mut self, f: usize) {
        if !self.fns.quick_slot_meta(f).2 || !self.fns.has_head(f) {
            return;
        }
        let red = crate::name::mk_str(self.fns.imported_name(f).to_owned(), "_redArg");
        if let Some(r) = self.find_name(red.borrow())
            && self.fns.has_head(r as usize)
            && !self.fns.quick_slot_meta(r as usize).2
        {
            if !self.fns.quick_is_expand_to(r as usize, f as u32) {
                self.fns[r as usize].kind = Kind::Expand(f as u32);
            }
            self.entry.set_slow(r as usize);
            self.reduced_original.insert(f as u32, r);
        }
    }

    /// Run the IR of `f` when it is an extern implemented in Lean (`@[export sym]` on `imp`).
    pub fn export(&mut self, f: u32, imp: u32) {
        if matches!(self.fns[f as usize].kind, Kind::Missing) {
            self.fns[f as usize].kind = Kind::Alias(imp);
        } else if self.fns[f as usize].host {
            self.exported_original.entry(f).or_insert(imp);
        }
    }

    /// Add an IR declaration (a `Lean.IR.Decl` object).
    pub fn add_ir_decl(&mut self, d: Ref<'_, crate::views::IrDecl>) {
        let _ = self.add_ir_decl_checked(d);
    }

    /// Add an IR declaration, returning `Some(existing_id)` when a declaration of the same name was already
    /// registered (so the first declaration stays active).
    pub(crate) fn add_ir_decl_checked(&mut self, d: Ref<'_, crate::views::IrDecl>) -> Option<u32> {
        let name = match d.view() {
            crate::views::IrDeclView::Fdecl(x) => x.f(),
            crate::views::IrDeclView::Extern(x) => x.f(),
        };
        let id = self.fun_id_of(name);
        if self.fns.has_head(id as usize) {
            return Some(id);
        }
        let f = &mut self.fns[id as usize];
        // `fun_id_of` resolves the registered implementation even before a declaration is available.
        // Runtime primitives apply to externs; host replacements apply to both externs and IR.
        if !f.host && d.erase().tag() == 0 { f.kind = Kind::Ir; }
        f.head = Some(if d.erase().is_persistent() { Head::from_image(d.lasting()) } else { Head::new(d.to_owned()) });
        if let Kind::PrimTyped(b) = &f.kind
            && let Err(e) = b.1.check(f.head.as_ref().unwrap())
        {
            self.signature_errors.push(format!("primitive {}: {e}", name.to_string()));
        }
        if d.erase().tag() == 1 && !self.export_symbols.is_empty() {
            let imp = self.fns[id as usize].head.as_ref()
                .and_then(|h| h.extern_symbols())
                .and_then(|syms| syms.iter().find_map(|s| self.export_symbols.get(s).copied()));
            if let Some(imp) = imp {
                self.export(id, imp);
            }
        }
        self.native_for_added(id, d.addr());
        self.learn_decl(id, d.addr());
        None
    }

    /// Install `d` (a `Lean.IR.Decl`) in place of the declaration of the same name, its decoded code and constant
    /// value dropped: Lean code compiled another declaration under a name it reuses (`#eval`'s `_eval`).
    pub fn replace_ir_decl(&mut self, d: Ref<'_, crate::views::IrDecl>) {
        let name = match d.view() {
            crate::views::IrDeclView::Fdecl(x) => x.f(),
            crate::views::IrDeclView::Extern(x) => x.f(),
        };
        let id = self.fun_id_of(name);
        let f = &mut self.fns[id as usize];
        f.head = None;
        f.code = None;
        f.native = None;
        self.fallback_native.remove(&id);
        self.entry.set_slow(id as usize);
        self.inline_bodies.remove(&id);
        self.primitive_builtins.borrow_mut().remove(&id);
        self.add_ir_decl(d);
        self.refuse_signature_errors();
        self.relink_native_for(id);
    }

    /// Run `f` from native code `n` (compiled from its declaration), which takes parameters or not.
    pub(crate) fn set_native(&mut self, f: u32, n: crate::native::NativeFn, params: bool) {
        let id = f as usize;
        let fun = &self.fns[id];
        // A function the host replaces is reached through its replacement, never its compiled body.
        assert!(matches!(fun.kind, Kind::Ir) && !fun.host, "native code for {}, which the host replaces", fun.name().to_string());
        self.fns.set_native(id, n);
        if params {
            self.entry[id] = Entry::Native(n);
        }
    }

    #[inline(always)]
    pub(crate) fn entry_native(&self, f: u32) -> Option<crate::native::NativeFn> {
        match self.entry.get(f as usize) {
            Some(&Entry::Native(n)) => Some(n),
            _ => None,
        }
    }

    #[inline(always)]
    pub(crate) fn cache_entry_native(&mut self, f: u32, n: crate::native::NativeFn) {
        self.entry[f as usize] = Entry::Native(n);
    }

    /// Clear cached fast dispatch, inlining, and native call-slot state for `f` so a subsequent call
    /// re-dispatches from `self.fns[f]`.
    pub fn reset_entry(&mut self, f: u32) {
        self.entry.set_slow(f as usize);
        self.inline_bodies.remove(&f);
        self.relink_native_for(f);
    }

    /// Record compiled native code `n` for `f`'s original Lean IR when `f` is replaced by a host override
    /// or `_redArg` expansion, so [`Rt::call_ir`] / [`Rt::fallback`] runs native code instead of interpreting.
    pub(crate) fn set_fallback_native(&mut self, f: u32, n: crate::native::NativeFn) {
        self.fallback_native.insert(f, n);
    }

    #[cfg(not(feature = "rc-check"))]
    #[inline(always)]
    pub(crate) fn entry_copy(&self, f: u32) -> Entry<H> {
        self.entry.get_copy(f as usize)
    }

    #[cfg(not(feature = "rc-check"))]
    #[inline(always)]
    pub(crate) fn call_prim_fast(&mut self, f: u32, pf: Prim<H>, mut owned: u64, args: &[u64]) -> R<u64> {
        let base = self.frames.len();
        self.frames.push(f);
        let result = if self.meter.is_none() {
            pf(self, args)
        } else {
            self.call_metered_primitive(f, pf, args)
        };
        while owned != 0 {
            // SAFETY: `owned` marks parameters passed owned to an `Own::Borrow` primitive.
            drop(unsafe { Obj::from_word(args[owned.trailing_zeros() as usize]) });
            owned &= owned - 1;
        }
        if result.is_ok() {
            self.frames.pop();
        } else {
            self.unwind_frames(base, true);
        }
        result
    }

    #[cfg(not(feature = "rc-check"))]
    #[inline(always)]
    pub(crate) fn call_ir_fast(&mut self, f: u32, code: &'static Prog, args: &[u64]) -> R<u64> {
        if self.meter.is_none() {
            return self.enter(f, code, args);
        }
        let metered = self.meter_switch(1);
        let result = self.enter(f, code, args);
        self.meter_switch(metered);
        result
    }

    #[cfg(not(feature = "rc-check"))]
    #[inline(always)]
    fn call_native_fast(&mut self, n: crate::native::NativeFn, args: &[u64]) -> R<u64> {
        if self.meter.is_none() {
            return self.call_native(n, args);
        }
        let metered = self.meter_switch(1);
        let result = self.call_native(n, args);
        self.meter_switch(metered);
        result
    }

    /// Reset any cached `Entry::Ir` whose declaration address lies in one of `ranges` (sorted by `begin`)
    /// and now has native code in a loaded image, so functions interpreted before a library loads upgrade
    /// on their next call while functions without native code keep `Entry::Ir`.
    pub(crate) fn reset_ir_entries_in_ranges(&mut self, ranges: &[(usize, usize)]) {
        if ranges.is_empty() {
            return;
        }
        let len = self.entry.len;
        let mut to_reset = Vec::new();
        for (chunk_idx, slot) in self.entry.chunks.iter().enumerate() {
            let Some(chunk) = slot.as_deref() else { continue; };
            let base = chunk_idx * ENTRY_CHUNK;
            for (off, entry) in chunk.iter().enumerate() {
                if !matches!(entry, Entry::Ir(_)) {
                    continue;
                }
                let id = base + off;
                if id >= len {
                    break;
                }
                if let Some(addr) = self.fns.quick_decl_addr(id) {
                    let i = ranges.partition_point(|&(_, end)| end <= addr);
                    if i < ranges.len() && addr >= ranges[i].0 {
                        to_reset.push(id);
                    }
                }
            }
        }
        for id in to_reset {
            if self.has_image_native(id as u32) {
                self.entry.set_slow(id);
            }
        }
    }

    /// Call `f` from native code, dispatching resolved primitives, IR, and native entries directly.
    #[inline]
    pub(crate) fn call_from_native(&mut self, f: u32, args: &[u64]) -> R<u64> {
        #[cfg(not(feature = "rc-check"))]
        if !self.trace && self.profile.is_none() {
            match self.entry.get_copy(f as usize) {
                Entry::Prim(pf, owned) => return self.call_prim_fast(f, pf, owned, args),
                Entry::Ir(code) => return self.call_ir_fast(f, code, args),
                Entry::Native(n) => return self.call_native_fast(n, args),
                _ => {}
            }
        }
        self.call(f, args)
    }

    #[cold]
    #[inline(never)]
    fn call_metered_primitive(&mut self, f: u32, primitive: Prim<H>, args: &[u64]) -> R<u64> {
        let metered = self.meter_switch(if self.fns[f as usize].host { 2 } else { 1 });
        let result = primitive(self, args);
        self.meter_switch(metered);
        result
    }

    /// The native function of `f` if its entry dispatches directly to native code.
    #[inline(always)]
    #[cfg(not(feature = "rc-check"))]
    pub(crate) fn native_entry(&mut self, f: u32) -> Option<crate::native::NativeFn> {
        if let Some(&Entry::Native(n)) = self.entry.get(f as usize) {
            return Some(n);
        }
        if matches!(self.entry.get(f as usize), Some(Entry::Slow)) {
            let is_ir = self.fns.quick_is_pure_ir(f as usize).unwrap_or_else(|| {
                let fun = &self.fns[f as usize];
                matches!(fun.kind, Kind::Ir) && !fun.host
            });
            if is_ir && let Some((n, true)) = self.resolve_image_native(f) {
                self.entry[f as usize] = Entry::Native(n);
                return Some(n);
            }
        }
        None
    }

    /// Whether `f`'s value is computed and cached (a constant).
    pub(crate) fn is_constant(&self, f: u32) -> bool {
        matches!(self.entry[f as usize], Entry::Const(_) | Entry::ConstShared(_))
    }

    /// Persistent cached value of constant `f` if already computed (`Entry::Const` only),
    /// without allocating untouched entry chunks.
    #[inline(always)]
    pub(crate) fn persistent_const_value(&self, f: u32) -> Option<u64> {
        match self.entry.get_copy(f as usize) {
            Entry::Const(v) => Some(v),
            _ => None,
        }
    }

    /// A locally added or replaced constant whose value this runtime has already computed.
    pub fn has_local_constant_value(&self, f: u32) -> bool {
        let id = f as usize;
        self.is_constant(f) && (id >= self.fns.imported_len() || self.fns.is_changed(id))
    }

    /// A closure of `g` with the owned arguments `args` (the IR's `pap`).
    pub(crate) fn partial_application(&mut self, g: u32, args: &[u64]) -> R<u64> {
        // A function whose IR the runtime lacks is the host's to resolve, as for a call.
        let arity = match self.arity(g) {
            Some(arity) => arity,
            None => {
                H::resolve(self, g)?;
                self.arity(g).ok_or_else(|| Trap(format!("partial application of {} without a declaration", self.name_of(g))))?
            }
        };
        // SAFETY: `args` holds owned Lean object words transferred into the new closure.
        let c = Obj::closure_from_fn(g, arity as u16, args.len() as u16, |i| unsafe { Obj::from_word(args[i]) });
        Ok(c.into_raw() as u64)
    }

    /// The id of the function named `name`, registering the name if it is new: the runtime keeps it for good, so it
    /// becomes persistent.
    pub fn fun_id_of(&mut self, name: Ref<'_, crate::views::Name>) -> u32 {
        if let Some(i) = self.find_name(name) { return i; }
        let name = name.lasting();
        let i = if let Some(directory) = self.linked.get().cloned() {
            let mut linked = directory.lock().expect("linked function names");
            let slot = linked.intern(name);
            self.reserve_links(&linked, slot + 1);
            (self.fns.imported_len() + slot) as u32
        } else {
            let i = self.fns.len() as u32;
            let (kind, host) = self.registered_kind(name);
            self.install_head(name, None, kind, host);
            i
        };
        self.by_name.insert(NameKey::of(name), i);
        i
    }

    /// Reserve slots without making another runtime's private declarations
    /// visible in this runtime's name index.
    fn reserve_links(&mut self, linked: &LinkNames, end: usize) {
        for slot in self.fns.added.len()..end {
            let name = linked.names[slot].acquire().borrow().lasting();
            let (kind, host) = self.registered_kind(name);
            self.install_head(name, None, kind, host);
        }
    }

    /// The address of the C function an `extern` declaration `f` names, when a loaded native library defines it.
    fn foreign_address(&self, f: u32) -> Option<usize> {
        let ext = self.fns[f as usize].head.as_ref()?.ext.clone()?;
        ext.iter().find_map(|sym| crate::capi::symbol_address(sym))
    }

    /// Call the C function at `p` that `extern` declaration `f` names, as stock's `emitSimpleExternalCall` does: with
    /// the arguments of its relevant parameters (erased ones are dropped), scalars unboxed and objects owned or borrowed
    /// as the declaration has them, through Lean's C ABI. Lean code the C function applies (`lean_apply_n`) or calls
    /// (`@[export]` declarations) runs on this runtime ([`crate::capi::Current`]); a trap there is the call's.
    fn call_foreign(&mut self, f: u32, p: usize, args: &[u64]) -> R<u64> {
        self.check_reader_side_effect()?;
        let (passed, ret) = {
            let head = self.fns[f as usize].head.as_ref().expect("a foreign extern's signature");
            let unsupported = |t: &Ty| matches!(t, Ty::Float | Ty::Float32 | Ty::Struct | Ty::Union);
            if head.params.iter().any(|p| unsupported(&p.ty)) || unsupported(&head.ret) {
                return trap(format!("C extern {} with a floating-point or structure type", self.fns[f as usize].name().to_string()));
            }
            let passed: Vec<u64> = head.params.iter().zip(args).filter(|(p, _)| !matches!(p.ty, Ty::Erased)).map(|(_, &a)| a).collect();
            (passed, head.ret)
        };
        let current = crate::capi::Current::enter(self as *mut Self as *mut (), apply_from_c::<H>, call_export_from_c::<H>);
        // SAFETY: `p` was resolved from `@[extern]` via `dlsym` and `passed` matches its non-erased word arguments.
        let r = unsafe { crate::capi::call_c(p, &passed) };
        current.leave()?;
        let r = r.ok_or_else(|| Trap(format!("C extern {} with {} arguments", self.fns[f as usize].name().to_string(), passed.len())))?;
        Ok(match ret {
            Ty::U8 => r & 0xff,
            Ty::U16 => r & 0xffff,
            Ty::U32 => r & 0xffff_ffff,
            _ => r,
        })
    }

    /// The implementation registered for function `name`, and whether it replaces the function (host override).
    pub(crate) fn registered_kind(&self, name: Ref<'_, crate::views::Name>) -> (Kind<H>, bool) {
        self.registry().kind(name)
    }

    /// The registrations, for threads to read together.
    pub(crate) fn registry(&self) -> Registry<'_, H> {
        Registry { suffixes: &self.registered_suffixes, prims: &self.prims, overrides: &self.overrides, specialized: &self.specialized }
    }

    #[cfg(test)]
    fn override_of(&self, name: Ref<'_, crate::views::Name>, h: u64, prefixes: &[(Ref<'_, crate::views::Name>, u64)]) -> Option<(Prim<H>, Own)> {
        self.registry().override_of(name, h, prefixes)
    }

    pub(crate) fn install_head(&mut self, name: Ref<'static, crate::views::Name>, head: Option<Head>, kind: Kind<H>, host: bool) {
        self.fns.added.push(Fun::new(name, head, kind, host));
        self.entry.push(Entry::Slow);
    }

    /// Install a complete directory of validated function heads.
    #[cfg(test)]
    pub(crate) fn install_imports(&mut self, functions: Vec<Fun<H>>) {
        debug_assert!(self.fns.is_empty() && self.entry.is_empty());
        self.entry.resize_slow(functions.len());
        self.fns.added = functions;
    }

    /// Install a lazy `mmap`ped function directory backed by `ir-rows-*.bin`.
    pub(crate) fn install_mapped_imports(
        &mut self,
        rows: crate::load::MappedRows,
        registered: FxHashMap<u32, (Kind<H>, bool)>,
    ) {
        debug_assert!(self.fns.is_empty() || self.fns.len() == rows.len());
        self.install_mapped_imports_unchecked(rows, registered);
    }

    fn install_mapped_imports_unchecked(&mut self, rows: crate::load::MappedRows, registered: FxHashMap<u32, (Kind<H>, bool)>) {
        self.by_name = Default::default();
        self.entry.resize_slow(rows.len());
        self.fns.install_mapped(rows, registered);
    }

    /// Install a lazy directory that extends the one installed, whose functions keep their IDs: nothing has changed
    /// or added a function since.
    pub(crate) fn extend_mapped_imports(
        &mut self,
        rows: crate::load::MappedRows,
        registered: FxHashMap<u32, (Kind<H>, bool)>,
    ) {
        assert!(self.fns.added.is_empty() && self.fns.changed.is_empty() && self.fns.len() <= rows.len(),
            "extending an imported directory that changed");
        self.install_mapped_imports_unchecked(rows, registered);
    }

    /// Whether the imports can link into a directory without a function of their own each ([`crate::load::load`]): no
    /// function is registered yet, and adding a declaration has no effect beyond its function (no native code waits for
    /// one by name, and this process learns none).
    pub(crate) fn links_directory_privately(&self) -> bool {
        self.fns.added.is_empty() && self.fns.changed.is_empty() && self.by_name.is_empty()
            && self.inherited_by_name.is_empty() && self.linked.get().is_none() && self.learning.is_none()
            && self.signature_errors.is_empty()
            && self.native.as_ref().is_none_or(|st| st.pending_named.is_empty())
    }

    /// Keep the names registered so far as the inherited ones, which a forked process reads but does not write: its
    /// own go to a table of its own ([`Rt::find`] reads both).
    pub(crate) fn inherit_names(&mut self) {
        let own = std::mem::take(&mut self.by_name);
        if self.inherited_by_name.is_empty() {
            self.inherited_by_name = own;
        } else {
            self.inherited_by_name.extend(own);
        }
    }

    /// The id of the function named `name`, if it has one.
    #[inline]
    pub fn find_name(&self, name: Ref<'_, crate::views::Name>) -> Option<u32> {
        if !self.by_name.is_empty()
            && let Some(&id) = self.by_name.get(&NameRef(name))
        {
            return Some(id);
        }
        if !self.inherited_by_name.is_empty()
            && let Some(&id) = self.inherited_by_name.get(&NameRef(name))
        {
            return Some(id);
        }
        self.imported_names.find(name, &self.fns)
    }

    /// Find a function by its hashed name and a structural comparison against its stored name.
    pub(crate) fn find_hashed(&self, hash: u64, mut matches: impl FnMut(Ref<'_, crate::views::Name>) -> bool) -> Option<u32> {
        if !self.by_name.is_empty()
            && let Some((_, &id)) = self.by_name.raw_entry().from_hash(hash, |key| matches(key.name()))
        {
            return Some(id);
        }
        if !self.inherited_by_name.is_empty()
            && let Some((_, &id)) = self.inherited_by_name.raw_entry().from_hash(hash, |key| matches(key.name()))
        {
            return Some(id);
        }
        self.imported_names.find_hashed(hash, &self.fns, matches)
    }

    /// Find a function by dot-separated string components without allocating temporary `Name` objects.
    pub fn find_str(&self, name: &str) -> Option<u32> {
        use std::hash::BuildHasher as _;
        // A numeric component is a number (a private name's).
        let mut lean_hash = 1723u64;
        for comp in name.split('.') {
            let k = match comp.parse::<u64>() {
                Ok(num) => num,
                Err(_) => crate::name::string_hash(comp.as_bytes()),
            };
            lean_hash = crate::name::mix_hash(lean_hash, k);
        }
        let hash = rustc_hash::FxBuildHasher.hash_one(lean_hash);
        self.find_hashed(hash, |mut cand| {
            for comp in name.rsplit('.') {
                cand = match (comp.parse::<u64>(), cand.view()) {
                    (Ok(num), crate::views::NameView::Num(x)) if x.i().to_machine::<u64>() == Some(num) => x.pre(),
                    (Err(_), crate::views::NameView::Str(x)) if x.str().bytes() == comp.as_bytes() => x.pre(),
                    _ => return false,
                };
            }
            cand.is_scalar()
        })
    }

    pub fn name_of(&self, f: u32) -> String {
        self.fns[f as usize].name().to_string()
    }

    /// The registrations that decide how code is prepared: primitives, replacements and their ownership.
    pub(crate) fn registrations(&self) -> Vec<String> {
        let mut v = Vec::new();
        for (kind, t) in [("prim", &self.prims), ("over", &self.overrides), ("specialized", &self.specialized)] {
            for es in t.0.values() {
                for (n, _, own) in es {
                    v.push(format!("{kind} {n} {own:?}"));
                }
            }
        }
        v.sort();
        v
    }

    /// Prepare `f`'s code now ([`crate::learned`]).
    pub(crate) fn code_of(&mut self, f: u32) { self.cached_code(f); }

    fn code(&mut self, f: u32) -> Prog {
        // Preparing an IR function body on first call (decoding literals / interning names) is runtime setup, not
        // command work (ideas/heartbeats.md, rule 6): restore the heartbeat counter on every exit from the slow path.
        struct RestoreBeats(u64);
        impl Drop for RestoreBeats {
            fn drop(&mut self) { crate::obj::set_heartbeats(self.0); }
        }
        let _restore_beats = RestoreBeats(crate::obj::heartbeats());
        if self.check_ownership {
            self.check_function(f);
        }
        if self.prepared.is_some()
            && let Some(p) = self.prepared_code(f)
        {
            return p;
        }
        struct Res<'a, H: Host>(&'a mut Rt<H>, Vec<u32>);
        impl<H: Host> Resolve for Res<'_, H> {
            fn fun(&mut self, name: Ref<'_, crate::views::Name>) -> u32 {
                let g = self.0.fun_id_of(name);
                self.1.push(g);
                g
            }
        }
        let head = {
            let h = self.fns[f as usize].head.as_ref().unwrap();
            let _: &DeclHead = h;
            h.clone()
        };
        let mut res = Res(self, Vec::new());
        let mut tree = decode_code(&head, &mut res);
        let decoded = std::mem::take(&mut res.1);
        for &g in &decoded {
            let callee = &self.fns[g as usize];
            if callee.kind.is_prim() && callee.head.as_ref().is_some_and(|h| h.is_extern()) {
                self.externs_reached.insert(g);
            }
        }
        self.project_constant_folds(f, &mut tree);
        let mut inlined = Vec::new();
        if !self.trace {
            crate::inline::inline(&mut tree, &mut |g| {
                let b = self.inline_body(f, g);
                if b.is_some() { inlined.push(g); }
                b
            });
        }
        let lits = if self.prepared.is_some() { crate::prepared::literals(&tree) } else { Vec::new() };
        let bi = |g: u32| self.builtin(g);
        let p = flatten(f, tree, &bi);
        if self.prepared.is_some() {
            self.record_prepared(f, &p, &decoded, &inlined, &lits);
        }
        p
    }

    // Recognize a fold in the function that projects its accumulator, before inlining can
    // expand the fold into a call to visit. The same applies to a body used for inlining.
    fn project_constant_folds(&self, f: u32, code: &mut Code) {
        crate::ir::project_constant_folds(code, |g| {
            if !crate::ir::is_constant_fold(self.fns[g as usize].name()) { return None; }
            let result = self.find_str(crate::ir::FOLD_RESULT)?;
            // The helper's own body serves ordinary expressions and nonempty states.
            (f != result && self.fns[result as usize].host).then_some(result)
        });
    }

    fn cached_code(&mut self, f: u32) -> &'static Prog {
        if let Some(c) = self.fns[f as usize].code {
            return c;
        }
        let c: &'static Prog = Box::leak(Box::new(self.code(f)));
        self.fns.set_code(f as usize, c);
        let fun = &self.fns[f as usize];
        if matches!(fun.kind, Kind::Ir) && c.np > 0 && fun.native.is_none() && !self.has_image_native(f) {
            self.entry[f as usize] = Entry::Ir(c);
        }
        self.learn_code(f);
        c
    }

    /// The body that calls of `g` from `f` run inline: a small function run from its IR (not a constant, nor `f`
    /// itself, nor calling itself).
    fn inline_body(&mut self, f: u32, g: u32) -> Option<Rc<Code>> {
        if g == f {
            return None;
        }
        if let Some(c) = self.inline_bodies.get(&g) {
            return c.clone();
        }
        let c = self.inline_body_of(g).map(Rc::new);
        self.inline_bodies.insert(g, c.clone());
        c
    }

    fn decode_small_ir(&mut self, g: u32) -> Option<Code> {
        let fun = &self.fns[g as usize];
        if !matches!(fun.kind, Kind::Ir) {
            return None;
        }
        let h = fun.head.as_ref()?;
        if h.ext.is_some() {
            return None;
        }
        if !h.body().is_some_and(|b| crate::inline::within_budget(b, 32)) {
            return None;
        }
        struct Res<'a, H: Host>(&'a mut Rt<H>);
        impl<H: Host> Resolve for Res<'_, H> {
            fn fun(&mut self, name: Ref<'_, crate::views::Name>) -> u32 {
                self.0.fun_id_of(name)
            }
        }
        let head = self.fns[g as usize].head.as_ref().unwrap().clone();
        Some(decode_code(&head, &mut Res(self)))
    }

    fn eval_const_ir(&mut self, f: u32, param_syms: &[ConstSym], depth: u8) -> Option<ConstSym> {
        let code = self.decode_small_ir(f)?;
        if !code.jps.is_empty() || code.params.len() != param_syms.len() {
            return None;
        }
        let Term::Ret(ret_arg) = *code.body.term else {
            return None;
        };
        let mut env: Vec<Option<ConstSym>> = vec![None; code.nvars as usize];
        for (&p, sym) in code.params.iter().zip(param_syms) {
            env[p as usize] = Some(sym.clone());
        }
        let get_arg = |env: &[Option<ConstSym>], a: Arg| -> Option<ConstSym> {
            match a {
                Arg::Erased => Some(ConstSym::Erased),
                Arg::Var(v) => env.get(v as usize)?.clone(),
            }
        };
        for instr in &code.body.instrs {
            match instr {
                Instr::Inc(..) | Instr::Dec(..) | Instr::Del(..) => {}
                Instr::VDecl(x, _, expr) => {
                    let val = match expr {
                        Expr::Ctor(info, args) => {
                            if info.size == 0 && info.usize == 0 && info.ssize == 0 {
                                ConstSym::Scalar(info.cidx as u64)
                            } else if info.usize == 0 && info.ssize <= 1 {
                                let mut objs = Vec::with_capacity(args.len());
                                for &a in args {
                                    objs.push(get_arg(&env, a)?);
                                }
                                ConstSym::Ctor { cidx: info.cidx, objs, sbyte0: (info.ssize == 1).then_some(0) }
                            } else {
                                return None;
                            }
                        }
                        Expr::Lit(Lit::Num(n)) => ConstSym::Scalar(n.small()? as u64),
                        Expr::Box(_, v) => env.get(*v as usize)?.clone()?,
                        Expr::Fap(g, args) => {
                            if depth >= 3 {
                                return None;
                            }
                            let mut call_args = Vec::with_capacity(args.len());
                            for &a in args {
                                call_args.push(get_arg(&env, a)?);
                            }
                            self.eval_const_ir(*g, &call_args, depth + 1)?
                        }
                        _ => return None,
                    };
                    env[*x as usize] = Some(val);
                }
                Instr::SSet(x, n, off, y, _) => {
                    if *n != 2 || *off != 0 {
                        return None;
                    }
                    let Some(ConstSym::Scalar(v)) = env.get(*y as usize).and_then(|o| o.as_ref()) else {
                        return None;
                    };
                    let v = *v as u8;
                    let Some(Some(ConstSym::Ctor { sbyte0: Some(slot), .. })) = env.get_mut(*x as usize) else {
                        return None;
                    };
                    *slot = v;
                }
                _ => return None,
            }
        }
        get_arg(&env, ret_arg)
    }

    /// Classify a 0-capture `SimpM` method (`pre`, `post`, `dpre`, `dpost`, `discharge?`) by pure IR inspection.
    /// Recognizes side-effect-free constant defaults (`return .continue`, `return .done { expr := e }`, `return .done e`, `return none`).
    pub fn classify_simp_method(&mut self, f: u32) -> SimpMethodConst {
        if self.arity(f) != Some(9) {
            return SimpMethodConst::Custom;
        }
        let params = [
            ConstSym::Param0,
            ConstSym::Other, ConstSym::Other, ConstSym::Other, ConstSym::Other,
            ConstSym::Other, ConstSym::Other, ConstSym::Other,
            ConstSym::World,
        ];
        let Some(ConstSym::Ctor { cidx: 0, objs, sbyte0: None }) = self.eval_const_ir(f, &params, 0) else {
            return SimpMethodConst::Custom;
        };
        let ok_world = objs.len() == 1 || (objs.len() == 2 && matches!(objs[1], ConstSym::World | ConstSym::Erased));
        if !ok_world {
            return SimpMethodConst::Custom;
        }
        match &objs[0] {
            ConstSym::Ctor { cidx: 2, objs: inner, sbyte0: None }
                if inner.len() == 1 && matches!(inner[0], ConstSym::Scalar(0)) =>
            {
                SimpMethodConst::ContinueNone
            }
            ConstSym::Ctor { cidx: 1, objs: inner, sbyte0: None }
                if inner.len() == 1
                    && matches!(
                        &inner[0],
                        ConstSym::Ctor { cidx: 0, objs: r_objs, sbyte0: Some(1) }
                            if r_objs.len() == 2
                                && matches!(r_objs[0], ConstSym::Param0)
                                && matches!(r_objs[1], ConstSym::Scalar(0))
                    ) =>
            {
                SimpMethodConst::DoneResultSame
            }
            ConstSym::Ctor { cidx: 0, objs: inner, sbyte0: None }
                if inner.len() == 1 && matches!(inner[0], ConstSym::Param0) =>
            {
                SimpMethodConst::DoneExprSame
            }
            ConstSym::Scalar(0) => SimpMethodConst::OptionNone,
            _ => SimpMethodConst::Custom,
        }
    }

    fn inline_body_of(&mut self, g: u32) -> Option<Code> {
        let fun = &self.fns[g as usize];
        // A callee with native code runs faster called than interpreted inline.
        if !matches!(fun.kind, Kind::Ir) || core_builtin(fun.name()).is_some() || fun.native.is_some() || self.has_image_native(g) {
            return None;
        }
        let h = fun.head.as_ref()?;
        if h.ext.is_some() || h.params.is_empty() {
            return None;
        }
        if !h.body().is_some_and(|b| crate::inline::within_budget(b, crate::inline::MAX_OPS)) {
            return None;
        }
        struct Res<'a, H: Host>(&'a mut Rt<H>);
        impl<H: Host> Resolve for Res<'_, H> {
            fn fun(&mut self, name: Ref<'_, crate::views::Name>) -> u32 {
                self.0.fun_id_of(name)
            }
        }
        let head = self.fns[g as usize].head.as_ref().unwrap().clone();
        let mut code = decode_code(&head, &mut Res(self));
        self.project_constant_folds(g, &mut code);
        if calls(&code.body, g) || code.jps.iter().any(|j| calls(&j.body, g)) {
            return None;
        }
        Some(code)
    }

    /// The inline form of a runtime primitive or core operation with a matching ownership ABI.
    pub(crate) fn builtin(&self, f: u32) -> Option<Bi> {
        let fun = &self.fns[f as usize];
        let h = fun.head.as_ref()?;
        if matches!(fun.kind, Kind::Ir) {
            let bi = core_builtin(fun.name())?;
            let abi = match bi {
                Bi::ExprHash | Bi::ExprHas { .. } | Bi::ExprIs(_) | Bi::ExprIsAtomic | Bi::ExprAppFn { .. } | Bi::ExprAppNumArgs { .. } => h.params.len() == 1 && h.params[0].ty.is_obj() && h.params[0].borrow,
                Bi::ExprIsAppOf | Bi::NameLexCmp | Bi::NameLexLt => h.params.len() == 2 && h.params.iter().all(|p| p.ty.is_obj() && p.borrow),
                Bi::JsonString => h.params.len() == 2 && h.params.iter().all(|p| p.ty.is_obj() && !p.borrow),
                Bi::ArrayInsert => h.params.len() == 3 && h.params.iter().all(|p| p.ty.is_obj())
                    && h.params[0].borrow && !h.params[1].borrow && !h.params[2].borrow,
                _ => h.params.len() == if bi == Bi::ExprApp { 2 } else { 1 }
                    && h.params.iter().all(|p| p.ty.is_obj() && !p.borrow),
            };
            return abi.then_some(bi);
        }
        let Some((_, own)) = fun.kind.as_prim() else { return None };
        if h.params.len() > INLINE_ARGS {
            return None;
        }
        let cached = self.primitive_builtins.borrow().get(&f).copied();
        let bi = match cached {
            Some(cached) => cached?,
            None => {
                let computed = builtin(&fun.name().to_string());
                self.primitive_builtins.borrow_mut().insert(f, computed);
                computed?
            }
        };
        // These inline forms implement the corresponding host replacement with the same ownership ABI.
        if fun.host && !bi.for_host() {
            return None;
        }
        let owned = h.params.iter().any(|p| p.ty.is_obj() && !p.borrow);
        if bi.consumes() { matches!(own, Own::Decl | Own::Typed(_)).then_some(bi) } else { (!owned).then_some(bi) }
    }

    /// The typed signature of primitive `f`, when it has one.
    pub fn signature(&self, f: u32) -> Option<&'static crate::typed::Sig> {
        match &self.fns[f as usize].kind {
            Kind::PrimTyped(b) => Some(b.1),
            _ => None,
        }
    }

    /// Refuse the primitives whose typed signatures disagree with the declarations they implement, all at once.
    /// Resolve the functions the host calls ([`crate::calls`]) among those loaded: each one that is must take and give
    /// what its stub passes, or this gives the disagreements. One that is not loaded traps when called.
    pub fn resolve_calls(&mut self) -> Result<(), String> {
        let mut wrong = Vec::new();
        let calls = crate::calls::CALLS.iter().map(|(name, sig)| {
            let Some(f) = self.find_str(name) else { return UNRESOLVED };
            match self.fns.check_sig(f as usize, sig) {
                Some(Ok(())) => {}
                Some(Err(e)) => wrong.push(format!("{name}: {e}")),
                None => wrong.push(format!("{name} has no declaration")),
            }
            f
        }).collect();
        self.calls = calls;
        if wrong.is_empty() { Ok(()) } else { Err(format!("the host's calls disagree with their declarations:\n{}", wrong.join("\n"))) }
    }

    /// The functions the host calls that this runtime has not loaded.
    pub fn unresolved_calls(&self) -> Vec<&'static str> {
        crate::calls::CALLS.iter().zip(&self.calls).filter(|&(_, &f)| f == UNRESOLVED).map(|((name, _), _)| *name).collect()
    }

    pub fn refuse_signature_errors(&mut self) {
        let errors = std::mem::take(&mut self.signature_errors);
        assert!(errors.is_empty(), "primitives disagree with their declarations:\n{}", errors.join("\n"));
    }

    pub fn arity(&self, f: u32) -> Option<usize> {
        self.fns.quick_arity(f as usize)
    }

    /// Call function `f` with arguments the caller keeps: those `f` takes owned are retained for it.
    pub fn call_borrowing(&mut self, f: u32, args: &[u64]) -> R<u64> {
        #[cfg(not(feature = "rc-check"))]
        if !self.trace && self.profile.is_none()
            && let Kind::PrimBorrow(p) = self.fns[f as usize].kind
        {
            // The primitive borrows every argument. No owned IR argument crosses this boundary.
            let base = self.frames.len();
            self.frames.push(f);
            let result = if self.meter.is_none() {
                p(self, args)
            } else {
                self.call_metered_primitive(f, p, args)
            };
            self.unwind_frames(base, result.is_err());
            return result;
        }
        if let Some(h) = self.fns[f as usize].head.as_ref() {
            for (p, &a) in h.params.iter().zip(args) {
                if p.ty.is_obj() && !p.borrow {
                    // SAFETY: `a` is a live object argument borrowed by the caller and retained for `f`.
                    unsafe { Ref::from_word(a) }.retain_n(1);
                }
            }
        }
        self.call_applied(f, args)
    }

    /// Call function `f` with arguments as its declaration takes them (owned or borrowed).
    pub fn call(&mut self, f: u32, args: &[u64]) -> R<u64> {
        let metered = if self.meter.is_none() {
            0
        } else {
            let native = self.fns[f as usize].host && self.fns[f as usize].kind.is_prim();
            self.meter_switch(if native { 2 } else { 1 })
        };
        let base = self.frames.len();
        if base == 0 && let Some(p) = &mut self.profile { p.reset(); }
        #[cfg(feature = "rc-check")]
        let r = {
            self.check_borrowed(f, args, "a borrowed argument at the call");
            let r = self.call_checked(f, args);
            if r.is_ok() {
                self.check_borrowed(f, args, "a borrowed argument after the call");
            }
            r
        };
        #[cfg(not(feature = "rc-check"))]
        let r = self.call_checked(f, args);
        if base == 0 && let Some(p) = &mut self.profile { p.sample(&[f]); }
        self.unwind_frames(base, r.is_err());
        if self.meter.is_some() {
            self.meter_switch(metered);
        }
        r
    }

    #[cfg(feature = "rc-check")]
    fn check_borrowed(&self, f: u32, args: &[u64], what: &str) {
        if let Some(h) = &self.fns[f as usize].head {
            for (p, &a) in h.params.iter().zip(args) {
                if p.borrow && p.ty.is_obj() {
                    let o: O = std::ptr::with_exposed_provenance_mut(a as usize);
                    if is_freed(o) {
                        eprintln!("rc-check: {what} of {}", self.name_of(f));
                    }
                    check_live(o, what);
                }
            }
        }
    }

    /// Primitive `f`'s entry, once its arguments' ownership is known: the arguments it receives owned.
    fn resolve_primitive_entry(&mut self, f: u32) {
        let fun = &self.fns[f as usize];
        let Some((p, own)) = fun.kind.as_prim() else { return };
        if !matches!(self.entry[f as usize], Entry::Slow) { return; }
        let Some(h) = &fun.head else { return };
        if h.params.len() > 64 { return; }
        let mut owned = 0u64;
        if own == Own::Borrow {
            for (i, p) in h.params.iter().enumerate() {
                if !p.borrow && p.ty.is_obj() {
                    owned |= 1 << i;
                }
            }
        }
        self.entry[f as usize] = Entry::Prim(p, owned);
    }

    /// Release clean directory pages touched while resolving the startup functions.
    pub fn release_directory_pages(&self) {
        if let ImportedStorage::Mapped { src, .. } = &self.fns.imported.storage {
            src.release_pages();
        }
        self.imported_names.release_pages();
    }

    /// Resolve what the first call of each primitive would: its entry and its inline form. A process forks its lanes
    /// after this, so that their first calls read these instead of writing pages they share with it.
    pub fn resolve_primitives(&mut self) {
        if let Some(ids) = self.fns.mapped_primitive_candidates() {
            for f in ids {
                let fun = &self.fns[f as usize];
                if !fun.kind.is_prim() { continue; }
                let name = fun.name();
                self.primitive_builtins.borrow_mut().entry(f).or_insert_with(|| builtin(&name.to_string()));
                self.resolve_primitive_entry(f);
            }
        } else {
            for f in 0..self.fns.len() as u32 {
                let fun = &self.fns[f as usize];
                if !fun.kind.is_prim() { continue; }
                let name = fun.name();
                self.primitive_builtins.borrow_mut().entry(f).or_insert_with(|| builtin(&name.to_string()));
                self.resolve_primitive_entry(f);
            }
        }
        self.primitive_builtins.borrow_mut().shrink_to_fit();
    }

    fn call_checked(&mut self, f: u32, args: &[u64]) -> R<u64> {
        if let Some(p) = &mut self.profile { p.call(&self.frames); }
        let fun = &self.fns[f as usize];
        if let Some((p, own)) = fun.kind.as_prim() {
            if self.trace {
                eprintln!("[prim] {}", fun.name().to_string());
            }
            // A host function may run long without calls: charge what ran before it on entry, and it on return.
            if self.fns[f as usize].host
                && let Some(p) = &mut self.profile
            {
                p.enter_host(&self.frames, f);
            }
            self.resolve_primitive_entry(f);
            self.frames.push(f);
            let result = if self.meter.is_none() {
                p(self, args)
            } else {
                self.call_metered_primitive(f, p, args)
            };
            if own == Own::Borrow {
                if let Entry::Prim(_, mut owned) = self.entry[f as usize] {
                    while owned != 0 {
                        let i = owned.trailing_zeros() as usize;
                        // SAFETY: `owned` marks parameters passed owned to an `Own::Borrow` primitive.
                        if let Some(&a) = args.get(i) { drop(unsafe { Obj::from_word(a) }); }
                        owned &= owned - 1;
                    }
                } else {
                    self.release_owned(f, args);
                }
            }
            let r = result?;
            if self.fns[f as usize].host
                && let Some(p) = &mut self.profile
            {
                p.sample(&self.frames);
            }
            self.frames.pop();
            return Ok(r);
        }
        match &fun.kind {
            Kind::PrimBorrow(_) | Kind::PrimDecl(_) | Kind::PrimTyped(_) => unreachable!(),
            Kind::Alias(imp) => {
                let imp = *imp;
                // The caller passed arguments as the extern declares them. The implementation takes the relevant ones
                // (stock's `emitSimpleExternalCall` drops the erased ones), each owned or borrowed as it declares.
                let (ext, own) = (&self.fns[f as usize].head, &self.fns[imp as usize].head);
                let mut passed = Vec::with_capacity(args.len());
                let mut after = Vec::new();
                match (ext, own) {
                    (Some(e), Some(i)) => {
                        let relevant = e.params.iter().zip(args).filter(|(pe, _)| pe.ty != Ty::Erased);
                        for ((pe, &a), pi) in relevant.zip(&i.params) {
                            if pe.ty.is_obj() {
                                if pe.borrow && !pi.borrow {
                                    // SAFETY: `a` is a live borrowed object argument retained for the callee's owned parameter.
                                    unsafe { Ref::from_word(a) }.retain_n(1);
                                } else if !pe.borrow && pi.borrow {
                                    after.push(a);
                                }
                            }
                            passed.push(a);
                        }
                    }
                    _ => passed.extend_from_slice(args),
                }
                let r = self.call(imp, &passed);
                for a in after {
                    // SAFETY: `a` was received owned by the extern and borrowed by `imp`, so it is released here.
                    drop(unsafe { Obj::from_word(a) });
                }
                r
            }
            Kind::Expand(full) => {
                let full = *full;
                let (red, fh) = (self.fns[f as usize].head.as_ref().unwrap(), self.fns[full as usize].head.as_ref().unwrap());
                let mut all = Vec::with_capacity(fh.params.len());
                let mut after = Vec::new();
                let mut it = red.params.iter().zip(args);
                for p in &fh.params {
                    if p.ty == Ty::Erased {
                        all.push(bx(0) as u64);
                        continue;
                    }
                    let Some((rp, &a)) = it.next() else { return trap("reduced-arity variant with more arguments") };
                    if rp.ty.is_obj() {
                        if rp.borrow && !p.borrow {
                            // SAFETY: `a` is a live borrowed object argument retained for the full-arity callee's owned parameter.
                            unsafe { Ref::from_word(a) }.retain_n(1);
                        } else if !rp.borrow && p.borrow {
                            after.push(a);
                        }
                    }
                    all.push(a);
                }
                let r = self.call(full, &all);
                for a in after {
                    // SAFETY: `a` was received owned by the reduced variant and borrowed by `full`, so it is released here.
                    drop(unsafe { Obj::from_word(a) });
                }
                r
            }
            Kind::Foreign(p) => {
                let p = *p;
                self.call_foreign(f, p, args)
            }
            Kind::Missing => {
                // A declaration with an initializer (`[init]`, as `initialize` makes) is its initializer's value,
                // whatever its IR: the compiler makes it an `extern` without entries.
                if args.is_empty() && (self.inits.contains_key(&f) || self.uninitialized.contains_key(&f)) {
                    return self.constant(f);
                }
                if fun.head.is_none() && H::resolve(self, f)? {
                    return self.call_checked(f, args);
                }
                if let Some(p) = self.foreign_address(f) {
                    self.fns[f as usize].kind = Kind::Foreign(p);
                    return self.call_checked(f, args);
                }
                let fun = &self.fns[f as usize];
                let what = if fun.head.as_ref().is_some_and(|h| h.is_extern()) { "primitive" } else { "function" };
                trap(format!("missing {what} {}", fun.name().to_string()))
            }
            Kind::Ir => {
                if args.is_empty() && fun.head.as_ref().is_some_and(|h| h.params_is_empty()) {
                    return self.constant(f);
                }
                let native = if !self.trace {
                    let cached = fun.native;
                    // The entry keeps the native code an earlier call found. An image loaded later can add native
                    // code for a function prepared as IR, so the lookup repeats until one is found.
                    let known = match self.entry[f as usize] {
                        Entry::Native(n) => Some(n),
                        _ => None,
                    };
                    cached.or(known).or_else(|| self.resolve_image_native(f).map(|(n, _)| n))
                } else {
                    None
                };
                if let Some(n) = native {
                    if !args.is_empty() {
                        self.entry[f as usize] = Entry::Native(n);
                    }
                    return self.call_native(n, args);
                }
                if self.trace {
                    eprintln!("[ir] {} {:x?}", self.fns[f as usize].name().to_string(), args);
                }
                let code = self.cached_code(f);
                self.enter(f, code, args)
            }
        }
    }

    /// Run `f`'s IR, also when a primitive replaces it (a replacement falling back to Lean's code).
    pub fn call_ir(&mut self, f: u32, args: &[u64]) -> R<u64> {
        if self.fns[f as usize].head.is_none() {
            H::resolve(self, f)?;
        }
        if self.fns[f as usize].head.as_ref().is_none_or(|h| h.is_extern()) {
            return trap(format!("no IR for {}", self.name_of(f)));
        }
        let metered = self.meter_switch(1);
        let outer = self.frames.is_empty();
        if outer && let Some(p) = &mut self.profile { p.reset(); }
        let fallback = if !self.trace
            && !self.check_ownership
            && self.fns[f as usize].head.as_ref().is_some_and(|h| h.params_len() == args.len())
        {
            self.resolve_fallback_native(f)
        } else {
            None
        };
        let r = if let Some(n) = fallback {
            self.call_native(n, args)
        } else {
            let code = self.cached_code(f);
            self.enter(f, code, args)
        };
        if outer && let Some(p) = &mut self.profile { p.sample(&[f]); }
        self.meter_switch(metered);
        r
    }

    /// Run `f`'s flattened body on arguments `args`, in a new frame.
    fn enter(&mut self, f: u32, code: &Prog, args: &[u64]) -> R<u64> {
        let base = self.frames.len();
        let fp = self.stack.frame(code, 0)?;
        for (i, &a) in args.iter().enumerate() {
            // SAFETY: `args.len() <= code.nvars` and `fp` is the newly pushed frame of `code.nvars` words.
            unsafe { *fp.add(i) = a };
        }
        self.frames.push(f);
        let r = self.run(code, fp);
        self.stack.pop(fp);
        self.unwind_frames(base, r.is_err());
        r
    }

    /// Call one-shot initializer `f`: dispatch compiled image/native initializers directly without
    /// materializing `self.fns[f]` or allocating an `Entry` chunk, and when an initializer runs
    /// interpreted from IR with no cached code yet, execute its decoded `Prog` on the stack and drop it.
    fn call_oneshot_init(&mut self, f: u32, args: &[u64]) -> R<u64> {
        #[cfg(not(feature = "rc-check"))]
        if !self.trace && self.profile.is_none() && self.learning.is_none() {
            if !args.is_empty() && self.fns.quick_is_pure_ir(f as usize) == Some(true) {
                let native = self.fns.quick_native(f as usize).or_else(|| {
                    self.resolve_image_native(f)
                        .filter(|&(_, has_params)| has_params)
                        .map(|(n, _)| n)
                });
                if let Some(n) = native {
                    let metered = self.meter_switch(1);
                    let base = self.frames.len();
                    let r = self.call_native(n, args);
                    self.unwind_frames(base, r.is_err());
                    self.meter_switch(metered);
                    return r;
                }
            }
            let fun = &self.fns[f as usize];
            if matches!(fun.kind, Kind::Ir)
                && fun.code.is_none()
                && fun.native.is_none()
                && !self.has_image_native(f)
                && !fun.head.as_ref().is_some_and(|h| args.is_empty() && h.params_is_empty())
            {
                let metered = self.meter_switch(1);
                let prog = self.code(f);
                let r = self.enter(f, &prog, args);
                self.meter_switch(metered);
                return r;
            }
        }
        self.call(f, args)
    }

    /// The function currently running a primitive (the innermost frame).
    #[inline(always)]
    pub fn current(&self) -> u32 {
        *self.frames.last().unwrap()
    }

    /// Run the initializers, as stock Lean does at startup and import: the names of those that fail.
    pub fn run_inits(&mut self) -> Vec<String> {
        let mut failed = Vec::new();
        for f in std::mem::take(&mut self.init_order) {
            match self.run_init(f) {
                Ok(Ok(())) => self.initialized_startup.push(f),
                Ok(Err(e)) => failed.push(format!("{}: {}", self.name_of(f), Self::io_error_text(e.borrow()))),
                Err(Trap(t)) => {
                    self.trapped_frames.clear();
                    failed.push(format!("{}: {t}", self.name_of(f)));
                }
            }
        }
        failed
    }

    /// Whether nullary declaration `f` holds its value: its initializer or body ran.
    pub fn has_value(&self, f: u32) -> bool {
        matches!(self.entry[f as usize], Entry::Const(_) | Entry::ConstShared(_))
    }

    /// Run the initializer of `f`, a declaration whose module's initialization waited for an import: its value is its
    /// `[init]` initializer's from now on ([`Rt::uninitialized`]).
    pub fn run_pending_init(&mut self, f: u32) -> R<Result<(), Obj>> {
        if let Some(init) = self.uninitialized.remove(&f) {
            self.inits.insert(f, init);
        }
        self.run_init(f)
    }

    /// Run initializer `f` of the image order (`init_order`'s entries): a declaration's initializer, whose value the
    /// declaration then holds, or an `IO Unit` one. `Err`: the `IO.Error` it threw, owned.
    pub fn run_init(&mut self, f: u32) -> R<Result<(), Obj>> {
        if self.inits.contains_key(&f) {
            return Ok(self.initialized_constant(f)?.map(|v| {
                // The constant table keeps its own lifetime; initialization returns an owned token.
                if self.fns.quick_return_type(f as usize).unwrap().is_obj() {
                    // SAFETY: the initialized constant's owned return reference.
                    drop(unsafe { Obj::from_word(v) });
                }
            }));
        }
        self.initializing += 1;
        let r = self.call_oneshot_init(f, &[bx(0) as u64]);
        self.initializing -= 1;
        // SAFETY: the initializer's owned result, `EST.Out.ok ()` or `EST.Out.error e`.
        let out = unsafe { Obj::from_word(r?) };
        if out.borrow().obj_tag() == 0 {
            return Ok(Ok(()));
        }
        Ok(Err(out.borrow().field(0).to_owned()))
    }

    /// The value of a nullary declaration: its initializer's result, or its body's, computed once.
    pub(crate) fn constant(&mut self, f: u32) -> R<u64> {
        match self.initialized_constant(f)? {
            Ok(v) => Ok(v),
            Err(e) => trap(format!("initializer of {} failed: {}", self.name_of(f), Self::io_error_text(e.borrow()))),
        }
    }

    /// A constant a call computes from its code (`Kind::Ir`, nullary, without an initializer), not computed yet.
    pub(crate) fn computable(&self, f: u32) -> bool {
        let fun = &self.fns[f as usize];
        matches!(fun.kind, Kind::Ir) && !fun.host && !self.is_constant(f) && !self.inits.contains_key(&f) && !self.uninitialized.contains_key(&f)
            && fun.head.as_ref().is_some_and(|h| h.params_is_empty() && (fun.native.is_some() || self.has_image_native(f) || !h.is_extern()))
    }

    /// Release the use of constant `f`'s value `v` that [`Rt::constant`] gave.
    pub(crate) fn release_constant_use(&self, f: u32, v: u64) {
        if matches!(self.entry[f as usize], Entry::ConstShared(_)) {
            // SAFETY: the shared constant reference `Rt::constant` retained for the caller.
            drop(unsafe { Obj::from_word(v) });
        }
    }

    /// [`Rt::constant`], with the `IO.Error` its initializer threw, owned, as `Err`.
    fn initialized_constant(&mut self, f: u32) -> R<Result<u64, Obj>> {
        match self.entry[f as usize] {
            Entry::Const(v) => return Ok(Ok(v)),
            Entry::ConstShared(v) => {
                // SAFETY: the permanent shared constant, retained for the caller.
                let _ = unsafe { Ref::from_word(v) }.to_owned().into_raw();
                return Ok(Ok(v));
            }
            _ => {}
        }
        if self.absorbing && !self.pure_constants.contains(&f) {
            return trap(format!("no process computed '{}' without an effect", self.fns[f as usize].name().to_string()));
        }
        // Stock computes a module's constants when it initializes the module, at import: the computation is the
        // import's, and no command counts it, whichever first needs the constant in this process (ideas/heartbeats.md,
        // rules 5 and 6).
        self.initialize_shared(|rt| rt.compute_constant(f))
    }

    /// Initialize a module constant or force a shared thunk. The reader keeps
    /// its heartbeat count whether it initializes the value or finds it ready.
    pub(crate) fn initialize_shared<T>(&mut self, init: impl FnOnce(&mut Self) -> T) -> T {
        H::with_shared_init(self, |rt| {
            let beats = crate::obj::heartbeats();
            let result = init(rt);
            crate::obj::set_heartbeats(beats);
            result
        })
    }

    /// Thunks constructed by an import, including further lazy merges made
    /// while expanding a prefix, belong to the import. Captures keep their
    /// own owners even when a closure closes over the current environment.
    pub fn with_imported_thunks<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = std::mem::replace(&mut self.import_thunks, true);
        let result = f(self);
        self.import_thunks = saved;
        result
    }

    fn compute_constant(&mut self, f: u32) -> R<Result<u64, Obj>> {
        if self.uninitialized.contains_key(&f) {
            return trap(format!("cannot evaluate `[init]` declaration '{}' in the same module", self.fns[f as usize].name().to_string()));
        }
        let impure_before = crate::obj::impure_epoch();
        let mut v = if let Some(&init) = self.inits.get(&f) {
            self.initializing += 1;
            let r = self.call_oneshot_init(init, &[bx(0) as u64]);
            self.initializing -= 1;
            // SAFETY: the initializer's owned result, `EST.Out.ok a` or `EST.Out.error e`.
            let out = unsafe { Obj::from_word(r?) };
            let (a, failed) = (out.borrow().field(0).to_owned(), out.borrow().obj_tag() != 0);
            drop(out);
            if failed {
                return Ok(Err(a));
            }
            // The initializer's `IO α` boxes a scalar `α`; the declaration holds it unboxed, as EmitC's
            // initialization unboxes it.
            let ret = self.fns.quick_return_type(f as usize).unwrap();
            if ret.is_obj() { a.into_raw() as u64 } else { unbox_scalar_ref(&ret, a.borrow()) }
        } else if !self.trace
            && let Some(n) = self.fns.quick_native(f as usize).or_else(|| self.resolve_image_native(f).map(|(n, _)| n))
        {
            self.call_native(n, &[])?
        } else if let Some(code) = self.fns.quick_code(f as usize) {
            self.enter(f, code, &[])?
        } else {
            let prog = self.code(f);
            self.enter(f, &prog, &[])?
        };
        let ret_obj = self.fns.quick_return_type(f as usize).unwrap().is_obj();
        let mut shared = false;
        if ret_obj && v != 0 && v & 1 == 0 {
            // SAFETY: the constant's non-scalar object value, owned until marked persistent below.
            let obj = unsafe { Obj::from_word(v) };
            let obj = if self.host.can_hold_local_handles() && !obj.borrow().is_persistent() {
                H::retain_cell_value(self, 0, obj.borrow(), bx(0) as usize)?
            } else {
                obj
            };
            obj.mark_persistent();
            let touched_impure = crate::obj::impure_epoch() != impure_before;
            if touched_impure && !crate::obj::global_has_impure() && !H::check_global_constant(self, obj.borrow()) {
                crate::obj::mark_global_impure();
            }
            shared = obj.borrow().is_mt();
            v = obj.into_raw() as u64;
        }
        self.entry[f as usize] = if shared { Entry::ConstShared(v) } else { Entry::Const(v) };
        if crate::obj::impure_epoch() == impure_before {
            self.learn_constant(f);
        }
        Ok(Ok(v))
    }

    /// The message of `IO.Error` `e` (borrowed) whose first field is a string, as `userError`'s; empty otherwise.
    fn io_error_text(e: Ref<'_>) -> String {
        if !e.is_scalar() && e.num_objs() > 0 && e.field(0).object_kind() == ObjKind::String {
            e.field(0).str().to_string()
        } else {
            String::new()
        }
    }

    /// Call `g` from the frame at `fp` with arguments `a`: an IR function directly in a new frame, anything else
    /// through [`Rt::call`].
    #[inline(never)]
    fn invoke(&mut self, g: u32, fp: *mut u64, a: &[u32]) -> R<u64> {
        #[cfg(not(feature = "rc-check"))]
        match self.entry.get_copy(g as usize) {
            Entry::Prim(pf, owned) => return self.invoke_prim(g, pf, owned, fp, a),
            Entry::Native(n) => return self.invoke_native(n, g, fp, a),
            Entry::Ir(p) if !self.trace => {
                if let Some(pr) = &mut self.profile { pr.call(&self.frames); }
                let nfp = self.stack.frame(p, 0)?;
                for (i, &y) in a.iter().enumerate() {
                    rt_wr!(nfp, i, rt_fval!(fp, y));
                }
                let base = self.frames.len();
                self.frames.push(g);
                let r = self.run(p, nfp);
                self.stack.pop(nfp);
                self.unwind_frames(base, r.is_err());
                return r;
            }
            _ => {}
        }
        self.invoke_slow(g, fp, a)
    }

    #[inline(always)]
    fn expr_tag(&mut self, e: Ref<'_>) -> R<usize> {
        let t = e.tag();
        if t == EXTERNAL { H::ext_tag(self, e) } else { Ok(t as usize) }
    }

    #[inline(always)]
    fn expr_field<'a>(&mut self, e: Ref<'a>, i: usize) -> R<Ref<'a>> {
        if e.is_external() { H::ext_proj(self, e, i) } else { Ok(e.field(i)) }
    }

    fn expr_app_fn(&mut self, mut e: Ref<'_>, mdata: bool) -> R<Obj> {
        loop {
            let t = e.tag();
            if t == EXTERNAL { return H::ext_expr_app_fn(self, e, mdata); }
            match t {
                5 => e = self.expr_field(e, 0)?,
                10 if mdata => e = self.expr_field(e, 1)?,
                _ => return Ok(e.to_owned()),
            }
        }
    }

    fn expr_is_app_of(&mut self, mut e: Ref<'_>, name: Ref<'_, crate::views::Name>) -> R<bool> {
        while self.expr_tag(e)? == 5 { e = self.expr_field(e, 0)?; }
        Ok(self.expr_tag(e)? == 4 && crate::name::eq(self.expr_field(e, 0)?.downcast().expect("Expr.const name"), name))
    }

    fn expr_app_num_args(&mut self, mut e: Ref<'_>, mdata: bool) -> R<usize> {
        let mut n = 0;
        loop {
            let t = e.tag();
            if t == EXTERNAL { return Ok(n + H::ext_expr_app_num_args(self, e, mdata)?); }
            match t {
                5 => { e = self.expr_field(e, 0)?; n += 1; }
                10 if mdata => e = self.expr_field(e, 1)?,
                _ => return Ok(n),
            }
        }
    }

    fn expr_data(&mut self, e: Ref<'_>) -> R<u64> {
        if e.is_external() { H::ext_sproj(self, e, 0, 0) } else { Ok(e.scalar_field::<u64>(e.num_objs(), 0)) }
    }

    fn expr_flags(&mut self, e: Ref<'_>) -> R<u64> {
        if e.is_external() { H::ext_expr_flags(self, e) } else { self.expr_data(e) }
    }

    /// `Expr.app._override` on owned arguments, including the computed field in `Lean/Expr.lean`.
    pub fn expr_app(&mut self, f: Obj, a: Obj) -> R<Obj> {
        if f.borrow().is_external() || a.borrow().is_external() {
            return H::ext_expr_app(self, f, a);
        }
        self.expr_app_object(f, a)
    }

    pub fn expr_app_object(&mut self, f: Obj, a: Obj) -> R<Obj> {
        let data = expr_app_data(self.expr_data(f.borrow())?, self.expr_data(a.borrow())?);
        let mut r = Obj::ctor(5, [f, a], 8);
        r.set_scalar_field(2, 0, data);
        Ok(r)
    }

    /// Lean's `consumeMData.consumeTypeAnnotations`, repeated until the expression is unchanged.
    pub fn cleanup_annotations_borrowed<'a>(&mut self, root: Ref<'a>) -> R<Ref<'a>> {
        let mut e = root;
        loop {
            match self.expr_tag(e)? {
                10 => e = self.expr_field(e, 1)?,
                5 => {
                    let f = self.expr_field(e, 0)?;
                    let (head, n) = if self.expr_tag(f)? == 5 { (self.expr_field(f, 0)?, 2) } else { (f, 1) };
                    if self.expr_tag(head)? != 4 { break; }
                    let name = self.expr_field(head, 0)?;
                    if name.is_scalar() || name.tag() != 1 || !name.field(0).is_scalar() || name.field(0).unbox() != 0 { break; }
                    let s = name.field(1).bytes();
                    if n == 1 && matches!(s, b"outParam" | b"semiOutParam") {
                        e = self.expr_field(e, 1)?;
                    } else if n == 2 && matches!(s, b"optParam" | b"autoParam") {
                        e = self.expr_field(f, 1)?;
                    } else { break; }
                }
                _ => break,
            }
        }
        Ok(e)
    }

    #[cold]
    #[inline(never)]
    fn ext_proj_cold<'a>(&mut self, o: Ref<'a>, i: usize) -> R<Ref<'a>> {
        H::ext_proj(self, o, i)
    }

    #[cold]
    #[inline(never)]
    fn ext_tag_cold(&mut self, o: Ref<'_>) -> R<usize> {
        H::ext_tag(self, o)
    }

    #[inline(always)]
    fn proj_ref<'a>(&mut self, o: Ref<'a>, i: usize) -> R<Ref<'a>> {
        if let Some(fields) = o.ctor_fields() {
            Ok(fields[i])
        } else {
            self.ext_proj_cold(o, i)
        }
    }

    #[cfg(not(feature = "rc-check"))]
    #[inline(never)]
    fn invoke_prim(&mut self, g: u32, pf: Prim<H>, owned: u64, fp: *mut u64, a: &[u32]) -> R<u64> {
        if !self.trace && self.profile.is_none() {
            // SAFETY: every index in `a` lies within `fp`.
            return unsafe { with_vals(fp, a, |vs| self.call_prim_fast(g, pf, owned, vs)) };
        }
        // SAFETY: every index in `a` lies within `fp`.
        unsafe { with_vals(fp, a, |vs| self.call(g, vs)) }
    }

    #[cfg(not(feature = "rc-check"))]
    #[inline(never)]
    fn invoke_native(&mut self, n: crate::native::NativeFn, g: u32, fp: *mut u64, a: &[u32]) -> R<u64> {
        if !self.trace {
            // SAFETY: every index in `a` lies within `fp`.
            return unsafe { with_vals(fp, a, |vs| self.call_native(n, vs)) };
        }
        // SAFETY: every index in `a` lies within `fp`.
        unsafe { with_vals(fp, a, |vs| self.call(g, vs)) }
    }

    #[inline(never)]
    fn invoke_slow(&mut self, g: u32, fp: *mut u64, a: &[u32]) -> R<u64> {
        // SAFETY: every index in `a` lies within `fp`.
        unsafe { with_vals(fp, a, |vs| self.call(g, vs)) }
    }

    #[cfg(not(feature = "rc-check"))]
    #[cold]
    #[inline(never)]
    fn tail_frame_heap(&mut self, q: &Prog, fp: *mut u64, fixed: usize, a: &[u32]) -> R<*mut u64> {
        let mut heap = Vec::with_capacity(a.len());
        for &y in a {
            heap.push(rt_fval!(fp, y));
        }
        self.stack.pop(fp);
        let nfp = self.stack.frame(q, 0)?;
        for (i, v) in heap.into_iter().enumerate() {
            rt_wr!(nfp, fixed + i, v);
        }
        Ok(nfp)
    }

    #[cfg(not(feature = "rc-check"))]
    #[inline(never)]
    /// Cold/object path for [`Op::Bi2`] and [`Op::BiCase`].
    ///
    /// # Safety
    /// Words in `a` must hold valid live Lean object values (owned or borrowed as required by `bi`).
    unsafe fn eval_bi2_slow(&mut self, bi: Bi, a: [u64; 2]) -> R<Option<u64>> {
        if self.file_name_ptr != 0 {
            match bi {
                Bi::StrEq | Bi::StrAppend => {
                    self.observe_str(a[0] as usize);
                    self.observe_str(a[1] as usize);
                }
                Bi::StrPush | Bi::StrAtEnd | Bi::StrGet { .. } | Bi::StrNext { .. } | Bi::BytesSize { string: true } => {
                    self.observe_str(a[0] as usize);
                }
                Bi::NameStr => {
                    self.observe_str(a[1] as usize);
                }
                _ => {}
            }
        }
        // SAFETY: caller guarantees `a` holds valid live Lean values matching `bi`'s ABI.
        unsafe {
            Ok(match bi {
                Bi::StrAppend => Some(Obj::from_word(a[0]).cast::<crate::view::Str>().push_str(Ref::from_word(a[1]).cast()).into_raw() as u64),
                Bi::StrPush => Some(Obj::from_word(a[0]).cast::<crate::view::Str>().push_char(char::from_u32(a[1] as u32).unwrap_or('\u{fffd}')).into_raw() as u64),
                Bi::ExprApp => Some(self.expr_app(Obj::from_word(a[0]), Obj::from_word(a[1]))?.into_raw() as u64),
                Bi::ExprCleanup => Some(self.cleanup_annotations(Obj::from_word(a[0]))?.into_raw() as u64),
                Bi::ExprHash => Some(self.expr_data(Ref::from_word(a[0]))? as u32 as u64),
                Bi::ExprHas { shift, width } => Some(u64::from((self.expr_flags(Ref::from_word(a[0]))? >> shift) & ((1u64 << width) - 1) != 0)),
                Bi::ExprIs(tag) => Some(u64::from(self.expr_tag(Ref::from_word(a[0]))? == tag as usize)),
                Bi::ExprIsAtomic => Some(u64::from(matches!(self.expr_tag(Ref::from_word(a[0]))?, 0..=4 | 9))),
                Bi::ExprIsAppOf => Some(u64::from(self.expr_is_app_of(Ref::from_word(a[0]), Ref::from_word(a[1]).cast())?)),
                Bi::ExprAppFn { mdata } => Some(self.expr_app_fn(Ref::from_word(a[0]), mdata)?.into_raw() as u64),
                Bi::ExprAppNumArgs { mdata } => Some(bx(self.expr_app_num_args(Ref::from_word(a[0]), mdata)?) as u64),
                _ => eval_bi(bi, a),
            })
        }
    }

    fn cleanup_annotations(&mut self, root: Obj) -> R<Obj> {
        let e = self.cleanup_annotations_borrowed(root.borrow())?;
        Ok(if e.same(root.borrow()) { root } else { e.to_owned() })
    }

    #[cold]
    #[inline(never)]
    fn trap_case_missing(&self, tg: usize, y: u32, addr: Option<usize>) -> R<u64> {
        match addr {
            Some(a) => trap(format!("no alternative for tag {tg} of x_{y} = {a:x} in {}", self.name_of(self.current()))),
            None => trap(format!("no alternative for tag {tg} of x_{y} in {}", self.name_of(self.current()))),
        }
    }

    #[cold]
    #[inline(never)]
    fn trap_unreachable(&self) -> R<u64> {
        trap(format!("unreachable code in {}", self.name_of(self.current())))
    }

    #[inline(never)]
    fn op_ctor(&mut self, cidx: u8, scalar: usize, fp: *mut u64, fields: &[u32]) -> u64 {
        let o = Obj::ctor_of(cidx, fields.iter().map(|&y| rt_obj_at!(fp, y)), scalar);
        o.into_raw() as u64
    }

    #[inline(never)]
    fn op_ref_read(&mut self, r: Ref<'_>, take: bool, fp: *mut u64, args: &[u32], g: u32) -> R<u64> {
        #[cfg(not(feature = "rc-check"))]
        if !self.trace {
            if take {
                self.check_shared_ref_write(r)?;
                self.note_ref_before_write(r);
            }
            let value = r.read_ref_cell(take).into_raw();
            if take && (r.is_shared_cell() || r.cell_context() == crate::obj::ESCAPED_CONTEXT) {
                self.taken.insert(r.addr(), value as usize);
            }
            return Ok(value as u64);
        }
        #[cfg(feature = "rc-check")]
        let _ = (r, take);
        self.invoke(g, fp, args)
    }

    #[inline(never)]
    fn op_ref_write(&mut self, swap: bool, fp: *mut u64, args: &[u32], g: u32) -> R<u64> {
        #[cfg(not(feature = "rc-check"))]
        if !self.trace {
            let (r, v) = (rt_ref_at!(fp, args[2]), rt_obj_at!(fp, args[3]));
            if swap {
                let old = crate::prims::sys::swap_ref(self, r, v)?;
                return Ok(old.into_raw() as u64);
            } else {
                crate::prims::sys::ref_set(self, r, v)?;
                return Ok(bx(0) as u64);
            }
        }
        #[cfg(feature = "rc-check")]
        let _ = swap;
        self.invoke(g, fp, args)
    }

    #[inline(never)]
    fn op_bi(&mut self, bi: Bi, fp: *mut u64, args: &[u32], g: u32) -> R<u64> {
        #[cfg(feature = "rc-check")]
        let _ = bi;
        #[cfg(not(feature = "rc-check"))]
        if !self.trace {
            let mut v = [0u64; INLINE_ARGS];
            for (d, &y) in v.iter_mut().zip(args) {
                *d = rt_fval!(fp, y);
            }
            if self.file_name_ptr != 0
                && matches!(bi, Bi::StrGet { .. } | Bi::StrNext { .. } | Bi::ByteGet { string: true, .. })
            {
                self.observe_str(v[0] as usize);
            }
            if let Some(r) = eval_bi_obj(bi, &v) {
                return Ok(r);
            }
        }
        self.invoke(g, fp, args)
    }

    #[inline(never)]
    fn op_reset(o: Obj, n: usize) -> u64 {
        o.reset_ctor(n).into_raw() as u64
    }

    #[inline(never)]
    fn op_reuse(o: Obj, cidx: u8, scalar: usize, upd: bool, fp: *mut u64, args: &[u32]) -> u64 {
        o.reuse_ctor_of(cidx, scalar, upd, args.iter().map(|&z| rt_obj_at!(fp, z))).into_raw() as u64
    }

    #[inline(never)]
    fn op_sproj(&mut self, r: Ref<'_>, n: usize, off: usize, sc: Sc) -> R<u64> {
        if r.is_external() {
            H::ext_sproj(self, r, n, off)
        } else {
            Ok(match sc {
                Sc::U8 => r.scalar_field::<u8>(n, off) as u64,
                Sc::U16 => r.scalar_field::<u16>(n, off) as u64,
                Sc::U32 | Sc::Float32 => r.scalar_field::<u32>(n, off) as u64,
                _ => r.scalar_field::<u64>(n, off),
            })
        }
    }

    #[inline(never)]
    fn op_pap(&mut self, g: u32, fp: *mut u64, fields: &[u32]) -> R<u64> {
        // A function whose IR the runtime lacks is the host's to resolve, as for a call.
        let arity = match self.arity(g) {
            Some(arity) => arity,
            None => {
                H::resolve(self, g)?;
                self.arity(g).ok_or_else(|| Trap(format!("partial application of {} without a declaration", self.name_of(g))))?
            }
        };
        let c = Obj::closure_from_fn(g, arity as u16, fields.len() as u16, |i| rt_obj_at!(fp, fields[i]));
        Ok(c.into_raw() as u64)
    }

    #[inline(never)]
    fn op_box(sc: Sc, v: u64) -> u64 { box_sc(sc, v) }

    #[inline(never)]
    fn op_unbox(sc: Sc, r: Ref<'_>) -> u64 { unbox_sc(sc, r) }

    #[inline(never)]
    fn op_set(x: Obj, i: usize, y: Obj) {
        let mut o = std::mem::ManuallyDrop::new(x);
        o.set_field_unowned(i, y);
    }

    #[inline(never)]
    fn op_set_tag(x: Obj, c: u8) {
        let mut o = std::mem::ManuallyDrop::new(x);
        o.set_tag(c);
    }

    #[inline(never)]
    fn op_uset(x: Obj, i: usize, v: u64) {
        let mut o = std::mem::ManuallyDrop::new(x);
        o.set_usize_field(i, v as usize);
    }

    #[inline(never)]
    fn op_sset(x: Obj, n: usize, off: usize, v: u64, sc: Sc) {
        let mut o = std::mem::ManuallyDrop::new(x);
        match sc {
            Sc::U8 => o.set_scalar_field(n, off, v as u8),
            Sc::U16 => o.set_scalar_field(n, off, v as u16),
            Sc::U32 | Sc::Float32 => o.set_scalar_field(n, off, v as u32),
            _ => o.set_scalar_field(n, off, v),
        }
    }

    #[inline(never)]
    fn op_apply_slow(&mut self, c: Obj, fp: *mut u64, args: &[u32]) -> R<u64> {
        #[cfg(not(feature = "rc-check"))]
        if !self.trace
            && let Some((g, arity, fixed)) = c.borrow().closure_info()
            && fixed + args.len() == arity
        {
            let ent = self.entry.get_copy(g as usize);
            return with_closure_args(
                c,
                // SAFETY: `dst.len() == args.len()` and `args` indices lie in `fp`.
                |dst| unsafe { copy_args(dst.as_mut_ptr(), fp, args) },
                |values| self.call_applied_entry(ent, g, values),
            );
        }
        // SAFETY: `args` indices lie in `fp` and hold owned Lean values transferred to `apply_words`.
        let r = unsafe { with_vals(fp, args, |vs| self.apply_words(c, vs)) }?;
        Ok(r.into_raw() as u64)
    }

    #[cold]
    #[inline(never)]
    fn op_wide(&mut self, w: WideOp, fp: *mut u64, args_ptr: *const u32, tables_ptr: *const u32) -> R<WideFlow> {
        match w {
            WideOp::Ctor { x, cidx, size, scalar, a } => {
                let v = self.op_ctor(cidx as u8, scalar as usize, fp, rt_sl!(args_ptr, a, size));
                rt_wr!(fp, x, v);
            }
            WideOp::CtorRet { cidx, size, scalar, a } => {
                return Ok(WideFlow::Ret(self.op_ctor(cidx as u8, scalar as usize, fp, rt_sl!(args_ptr, a, size))));
            }
            WideOp::Reset { x, n, y } => rt_wr!(fp, x, Self::op_reset(rt_obj_at!(fp, y), n as usize)),
            WideOp::Reuse { x, y, cidx, size, scalar, upd, a } => {
                rt_wr!(fp, x, Self::op_reuse(rt_obj_at!(fp, y), cidx as u8, scalar as usize, upd, fp, rt_sl!(args_ptr, a, size)));
            }
            WideOp::Proj { x, i, y } => {
                let v = self.proj_ref(rt_ref_at!(fp, y), i as usize)?.addr() as u64;
                rt_wr!(fp, x, v);
            }
            WideOp::UProj { x, i, y } => rt_wr!(fp, x, rt_ref_at!(fp, y).scalar_field::<u64>(i as usize, 0)),
            WideOp::SProj { x, n, off, y, sc } => {
                let v = self.op_sproj(rt_ref_at!(fp, y), n as usize, off as usize, sc)?;
                rt_wr!(fp, x, v);
            }
            WideOp::Fap { x, f, a, n } => {
                let v = self.invoke(f, fp, rt_sl!(args_ptr, a, n))?;
                rt_wr!(fp, x, v);
            }
            WideOp::Pap { x, f, a, n } => {
                let v = self.op_pap(f, fp, rt_sl!(args_ptr, a, n))?;
                rt_wr!(fp, x, v);
            }
            WideOp::Ap { x, c, a, n } => {
                let v = self.op_apply_slow(rt_obj_at!(fp, c), fp, rt_sl!(args_ptr, a, n))?;
                rt_wr!(fp, x, v);
            }
            WideOp::Tail { f, a, n } => return Ok(WideFlow::Ret(self.invoke(f, fp, rt_sl!(args_ptr, a, n))?)),
            WideOp::TailAp { c, a, n } => return Ok(WideFlow::Ret(self.op_apply_slow(rt_obj_at!(fp, c), fp, rt_sl!(args_ptr, a, n))?)),
            WideOp::Box { x, y, sc } => rt_wr!(fp, x, Self::op_box(sc, rt_fval!(fp, y))),
            WideOp::Unbox { x, y, sc } => rt_wr!(fp, x, Self::op_unbox(sc, rt_ref_at!(fp, y))),
            WideOp::Val { x, v } => rt_wr!(fp, x, v),
            WideOp::Constant { x, f } => {
                let v = self.invoke(f, fp, &[])?;
                rt_wr!(fp, x, v);
            }
            WideOp::IsShared { x, y } => rt_wr!(fp, x, rt_ref_at!(fp, y).is_shared() as u64),
            WideOp::Set { x, i, y } => Self::op_set(rt_obj_at!(fp, x), i as usize, rt_obj_at!(fp, y)),
            WideOp::SetTag { x, c } => Self::op_set_tag(rt_obj_at!(fp, x), c as u8),
            WideOp::USet { x, i, y } => Self::op_uset(rt_obj_at!(fp, x), i as usize, rt_fval!(fp, y)),
            WideOp::SSet { x, n, off, y, sc } => Self::op_sset(rt_obj_at!(fp, x), n as usize, off as usize, rt_fval!(fp, y), sc),
            WideOp::Inc { x, n } => rt_ref_at!(fp, x).retain_n(n),
            WideOp::Incs { a, n } => {
                for pair in rt_sl!(args_ptr, a, 2 * n).chunks_exact(2) {
                    rt_ref_at!(fp, pair[0]).retain_n(pair[1]);
                }
            }
            WideOp::Dec { x } => drop(rt_obj_at!(fp, x)),
            WideOp::Decs { a, n } => {
                for &y in rt_sl!(args_ptr, a, n) { drop(rt_obj_at!(fp, y)); }
            }
            WideOp::Del { x } => rt_obj_at!(fp, x).del(),
            WideOp::Ret { y } => return Ok(WideFlow::Ret(rt_fval!(fp, y))),
            WideOp::Jmp { to, a, n } => {
                for pair in rt_sl!(args_ptr, a, 2 * n).chunks_exact(2) {
                    rt_wr!(fp, pair[0], rt_fval!(fp, pair[1]));
                }
                return Ok(WideFlow::Jump(to));
            }
            WideOp::Case { y, t, len } => {
                let r = rt_ref_at!(fp, y);
                let tg = match r.header() {
                    None => r.unbox(),
                    Some(h) if h.tag == EXTERNAL => self.ext_tag_cold(r)?,
                    Some(h) => h.tag as usize,
                };
                let e = if tg < len as usize { rt_table_at!(tables_ptr, t as usize + tg) } else { rt_table_at!(tables_ptr, t as usize + len as usize) };
                if e == NONE { return self.trap_case_missing(tg, y, Some(r.addr())).map(WideFlow::Ret); }
                return Ok(WideFlow::Jump(e));
            }
            WideOp::CaseU { y, t, len } => {
                let tg = rt_fval!(fp, y) as usize;
                let e = if tg < len as usize { rt_table_at!(tables_ptr, t as usize + tg) } else { rt_table_at!(tables_ptr, t as usize + len as usize) };
                if e == NONE { return self.trap_case_missing(tg, y, Some(tg)).map(WideFlow::Ret); }
                return Ok(WideFlow::Jump(e));
            }
            WideOp::Bi { x, bi, a, n, f } => {
                let v = self.op_bi(bi, fp, rt_sl!(args_ptr, a, n), f)?;
                rt_wr!(fp, x, v);
            }
            WideOp::TailSelf { a, n } => {
                for pair in rt_sl!(args_ptr, a, 2 * n).chunks_exact(2) {
                    rt_wr!(fp, pair[0], rt_fval!(fp, pair[1]));
                }
                return Ok(WideFlow::Jump(0));
            }
        }
        Ok(WideFlow::Next)
    }

    /// Run body `p` in the frame at `fp`. Calls to functions that run from IR continue in this loop: the
    /// callee's frame follows the words of its return ([`RET`]: the caller's body, its frame, the operation after
    /// the call, and the result variable), and `depth` counts the calls the loop is in.
    fn run<'a>(&mut self, mut p: &'a Prog, mut fp: *mut u64) -> R<u64> {
        let mut depth = 0usize;
        let (mut ops, mut args, mut tables) = (p.ops.as_ptr(), p.args.as_ptr(), p.tables.as_ptr());
        // Sampling charges inline primitives to their caller, as it does inlined IR bodies.
        let inline = !self.trace;
        macro_rules! sl { ($a:expr, $n:expr) => { rt_sl!(args, $a, $n) }; }
        macro_rules! fval { ($x:expr) => { rt_fval!(fp, $x) }; }
        macro_rules! ref_at { ($x:expr) => { rt_ref_at!(fp, $x) }; }
        macro_rules! obj_at { ($x:expr) => { rt_obj_at!(fp, $x) }; }
        macro_rules! wr { ($x:expr, $v:expr) => { rt_wr!(fp, $x, $v) }; }
        let mut pc = ops;
        macro_rules! jump {
            ($to:expr) => {{
                // SAFETY: `flatten` emits jump targets within `p.ops`.
                let target = unsafe { ops.add($to as usize) };
                pc = target;
            }};
        }
        macro_rules! table_at { ($idx:expr) => { rt_table_at!(tables, $idx) }; }
        macro_rules! entry_of {
            ($g:expr) => {{
                self.entry.get_copy($g as usize)
            }};
        }
        macro_rules! return_value {
            ($value:expr) => {{
                let v = $value;
                if depth == 0 { return Ok(v); }
                depth -= 1;
                // SAFETY: every non-root frame in this loop has `RET` saved return words immediately below `fp`.
                let (r, q, cfp, next, x) = unsafe {
                    let r = fp.sub(RET as usize);
                    (r, &*(*r as *const Prog), *r.add(1) as *mut u64, *r.add(2) as *const Op, *r.add(3) as u32)
                };
                self.stack.pop(r);
                self.frames.pop();
                (p, fp) = (q, cfp);
                (ops, args, tables) = (p.ops.as_ptr(), p.args.as_ptr(), p.tables.as_ptr());
                pc = next;
                wr!(x, v);
            }};
        }
        loop {
            // SAFETY: `pc` points to a valid `Op` inside `p.ops` (programs end with a terminator).
            let op = unsafe { &*pc };
            // SAFETY: advancing past the fetched `Op` stays within or at the end of `p.ops`.
            pc = unsafe { pc.add(1) };
            match *op {
                Op::Tail { f: g, a, n } => {
                    let ent = entry_of!(g);
                    let sl_a = sl!(a, n);
                    #[cfg(not(feature = "rc-check"))]
                    match ent {
                        Entry::Ir(q) if !self.trace => {
                            if let Some(pr) = &mut self.profile { pr.call(&self.frames); }
                            let nfp = if sl_a.len() <= INLINE {
                                let mut tmp = [0u64; INLINE];
                                for (d, &y) in tmp.iter_mut().zip(sl_a) { *d = fval!(y); }
                                self.stack.pop(fp);
                                let nfp = self.stack.frame(q, 0)?;
                                for (i, &v) in tmp[..sl_a.len()].iter().enumerate() { rt_wr!(nfp, i, v); }
                                nfp
                            } else {
                                self.tail_frame_heap(q, fp, 0, sl_a)?
                            };
                            *self.frames.last_mut().expect("IR tail caller") = g;
                            (p, fp) = (q, nfp);
                            (ops, args, tables) = (p.ops.as_ptr(), p.args.as_ptr(), p.tables.as_ptr());
                            pc = ops;
                            continue;
                        }
                        Entry::Prim(pf, owned) => {
                            let v = self.invoke_prim(g, pf, owned, fp, sl_a)?;
                            return_value!(v);
                            continue;
                        }
                        Entry::Native(nf) => {
                            let v = self.invoke_native(nf, g, fp, sl_a)?;
                            return_value!(v);
                            continue;
                        }
                        _ => {}
                    }
                    let v = self.invoke_slow(g, fp, sl_a)?;
                    return_value!(v);
                }
                Op::Fap { x, f: g, a, .. } | Op::IncFap { x, f: g, a, .. } => {
                    let n = match *op {
                        Op::IncFap { value, count, n, .. } => {
                            ref_at!(value).retain_n(count as u32);
                            n as u16
                        }
                        Op::Fap { n, .. } => n,
                        _ => unreachable!(),
                    };
                    let ent = entry_of!(g);
                    #[cfg(not(feature = "rc-check"))]
                    if let Entry::Ir(q) = ent
                        && !self.trace
                    {
                        if let Some(pr) = &mut self.profile { pr.call(&self.frames); }
                        let nfp = self.stack.frame(q, RET)?;
                        // SAFETY: `nfp` has room for `n` parameters and `sl!(a, n)` indices lie in `fp`.
                        unsafe { copy_args(nfp, fp, sl!(a, n)) };
                        self.frames.push(g);
                        // SAFETY: `self.stack.frame(q, RET)` reserved `RET` return words below `nfp`.
                        unsafe {
                            let r = nfp.sub(RET as usize);
                            *r = p as *const Prog as u64;
                            *r.add(1) = fp as u64;
                            *r.add(2) = pc as u64;
                            *r.add(3) = x as u64;
                        }
                        depth += 1;
                        (p, fp) = (q, nfp);
                        (ops, args, tables) = (p.ops.as_ptr(), p.args.as_ptr(), p.tables.as_ptr());
                        pc = ops;
                        continue;
                    }
                    let v = match ent {
                        Entry::Const(v) => v,
                        Entry::ConstShared(v) => {
                            // SAFETY: `v` is a permanent shared constant object.
                            unsafe { Ref::from_word(v) }.retain_n(1);
                            v
                        }
                        #[cfg(not(feature = "rc-check"))]
                        Entry::Prim(pf, owned) => self.invoke_prim(g, pf, owned, fp, sl!(a, n))?,
                        #[cfg(not(feature = "rc-check"))]
                        Entry::Native(nf) => self.invoke_native(nf, g, fp, sl!(a, n))?,
                        _ => self.invoke_slow(g, fp, sl!(a, n))?,
                    };
                    wr!(x, v);
                }
                Op::Constant { x, f: g } => {
                    let value = match entry_of!(g) {
                        Entry::Const(value) => value,
                        Entry::ConstShared(value) => {
                            // SAFETY: `value` is a permanent shared constant object.
                            unsafe { Ref::from_word(value) }.retain_n(1);
                            value
                        }
                        _ => self.invoke(g, fp, &[])?,
                    };
                    wr!(x, value);
                }
                Op::Proj { x, i, y } => {
                    let v = self.proj_ref(ref_at!(y), i as usize)?.addr() as u64;
                    wr!(x, v);
                }
                Op::ProjPair { first: [x, i, y], second: [next, j, z] } => {
                    let value = self.proj_ref(ref_at!(y), i as usize)?.addr() as u64;
                    wr!(x, value);
                    let value = self.proj_ref(ref_at!(z), j as usize)?.addr() as u64;
                    wr!(next, value);
                }
                Op::Inc { x, n } => ref_at!(x).retain_n(n as u32),
                Op::Inc2 { x0, n0, x1, n1 } => {
                    ref_at!(x0).retain_n(n0 as u32);
                    ref_at!(x1).retain_n(n1 as u32);
                }
                Op::Dec { x } => drop(obj_at!(x)),
                Op::Dec2 { x0, x1 } => {
                    drop(obj_at!(x0));
                    drop(obj_at!(x1));
                }
                Op::Dec3 { x0, x1, x2 } => {
                    drop(obj_at!(x0));
                    drop(obj_at!(x1));
                    drop(obj_at!(x2));
                }
                Op::Incs { a, n } => {
                    for pair in sl!(a, 2 * n as u32).chunks_exact(2) {
                        ref_at!(pair[0]).retain_n(pair[1]);
                    }
                }
                Op::Decs { a, n } => {
                    for &y in sl!(a, n) {
                        drop(obj_at!(y));
                    }
                }
                Op::ProjInc { x, i, y, n } => {
                    let v = self.proj_ref(ref_at!(y), i as usize)?;
                    v.retain_n(n as u32);
                    wr!(x, v.addr() as u64);
                }
                Op::TakeProj { x, i, y, n } => {
                    let v = match obj_at!(y).take_ctor_field(i as usize, n as u32) {
                        Ok(v) => v.into_raw() as u64,
                        Err(o) => {
                            let v = self.ext_proj_cold(o.borrow(), i as usize)?;
                            v.retain_n(n as u32);
                            let word = v.addr() as u64;
                            drop(o);
                            word
                        }
                    };
                    wr!(x, v);
                }
                Op::Case1 { y, t0, def } => {
                    let r = ref_at!(y);
                    let tg = match r.header() {
                        None => r.unbox(),
                        Some(h) if h.tag == EXTERNAL => self.ext_tag_cold(r)?,
                        Some(h) => h.tag as usize,
                    };
                    let e = if tg == 0 { t0 } else { def };
                    if e == NONE { return self.trap_case_missing(tg, y as u32, Some(r.addr())); }
                    jump!(e);
                }
                Op::Case2 { y, t0, t1 } => {
                    let r = ref_at!(y);
                    let tg = match r.header() {
                        None => r.unbox(),
                        Some(h) if h.tag == EXTERNAL => self.ext_tag_cold(r)?,
                        Some(h) => h.tag as usize,
                    };
                    let e = if tg == 0 { t0 } else if tg == 1 { t1 } else { NONE };
                    if e == NONE { return self.trap_case_missing(tg, y as u32, Some(r.addr())); }
                    jump!(e);
                }
                Op::Case { y, t, len } => {
                    let r = ref_at!(y);
                    let tg = match r.header() {
                        None => r.unbox(),
                        Some(h) if h.tag == EXTERNAL => self.ext_tag_cold(r)?,
                        Some(h) => h.tag as usize,
                    };
                    let e = if tg < len as usize { table_at!(t as usize + tg) } else { table_at!(t as usize + len as usize) };
                    if e == NONE { return self.trap_case_missing(tg, y as u32, Some(r.addr())); }
                    jump!(e);
                }
                Op::Case1U { y, t0, def } => {
                    let tg = fval!(y) as usize;
                    let e = if tg == 0 { t0 } else { def };
                    if e == NONE { return self.trap_case_missing(tg, y as u32, Some(tg)); }
                    jump!(e);
                }
                Op::Case2U { y, t0, t1 } => {
                    let tg = fval!(y) as usize;
                    let e = if tg == 0 { t0 } else if tg == 1 { t1 } else { NONE };
                    if e == NONE { return self.trap_case_missing(tg, y as u32, Some(tg)); }
                    jump!(e);
                }
                Op::CaseU { y, t, len } => {
                    let tg = fval!(y) as usize;
                    let e = if tg < len as usize { table_at!(t as usize + tg) } else { table_at!(t as usize + len as usize) };
                    if e == NONE { return self.trap_case_missing(tg, y as u32, Some(tg)); }
                    jump!(e);
                }
                Op::Ret { y } => {
                    return_value!(fval!(y));
                }
                Op::ValRet { v } => {
                    return_value!(v);
                }
                Op::Ctor1 { x, y0, cidx } => {
                    wr!(x, Obj::ctor(cidx, [obj_at!(y0)], 0).into_raw() as u64);
                }
                Op::Ctor2 { x, y0, y1, cidx } => {
                    wr!(x, Obj::ctor(cidx, [obj_at!(y0), obj_at!(y1)], 0).into_raw() as u64);
                }
                Op::CtorRet1 { y0, cidx } => {
                    return_value!(Obj::ctor(cidx, [obj_at!(y0)], 0).into_raw() as u64);
                }
                Op::CtorRet2 { y0, y1, cidx } => {
                    return_value!(Obj::ctor(cidx, [obj_at!(y0), obj_at!(y1)], 0).into_raw() as u64);
                }
                Op::CtorRet { cidx, size, scalar, a } => {
                    let v = self.op_ctor(cidx, scalar as usize, fp, sl!(a, size));
                    return_value!(v);
                }
                Op::Ctor { x, cidx, size, scalar, a } => {
                    let v = self.op_ctor(cidx, scalar as usize, fp, sl!(a, size));
                    wr!(x, v);
                }
                Op::Val { x, v } => wr!(x, v),
                Op::ValPair { x, y, first, second } => { wr!(x, first as u64); wr!(y, second as u64); }
                Op::Jump { to } => jump!(to),
                Op::MoveJump { to, x, y } => {
                    wr!(x, fval!(y));
                    jump!(to);
                }
                Op::Move2Jump { to, x0, y0, x1, y1 } => {
                    wr!(x0, fval!(y0));
                    wr!(x1, fval!(y1));
                    jump!(to);
                }
                Op::Jmp { to, a, n } => {
                    for pair in sl!(a, 2 * n as u32).chunks_exact(2) {
                        wr!(pair[0], fval!(pair[1]));
                    }
                    jump!(to);
                }
                Op::ArrayGet { x, erased, array, index, flags, f: g } => {
                    let owned = (flags & 1) != 0;
                    let usize_idx = (flags & 2) != 0;
                    #[cfg(not(feature = "rc-check"))]
                    if inline {
                        let idx = fval!(index);
                        let idx = if usize_idx { idx as usize } else { (idx >> 1) as usize };
                        let value = ref_at!(array).array_get(idx);
                        let word = if owned { value.to_owned().into_raw() as u64 } else { value.addr() as u64 };
                        wr!(x, word);
                        continue;
                    }
                    #[cfg(feature = "rc-check")]
                    let _ = (owned, usize_idx);
                    // The proof argument is erased as the type argument is.
                    let value = self.invoke(g, fp, &[erased as u32, array as u32, index as u32, erased as u32])?;
                    wr!(x, value);
                }
                Op::Bi2 { x, bi, y, z, n, f: g } => {
                    #[cfg(feature = "rc-check")]
                    let _ = bi;
                    #[cfg(not(feature = "rc-check"))]
                    if inline {
                        let r = match bi {
                            Bi::ArraySize => Some(bx(ref_at!(z).array_size()) as u64),
                            Bi::ArrayUSize => Some(ref_at!(z).array_size() as u64),
                            Bi::ExprIs(tag) if !ref_at!(y).is_external() => Some(u64::from(ref_at!(y).tag() == tag)),
                            Bi::ExprData if !ref_at!(y).is_external() => {
                                let r = ref_at!(y);
                                Some(r.scalar_field::<u64>(r.num_objs(), 0))
                            }
                            Bi::ExprHash if !ref_at!(y).is_external() => {
                                let r = ref_at!(y);
                                Some(r.scalar_field::<u64>(r.num_objs(), 0) as u32 as u64)
                            }
                            Bi::ExprHas { shift, width } if !ref_at!(y).is_external() => {
                                let r = ref_at!(y);
                                let d = r.scalar_field::<u64>(r.num_objs(), 0);
                                Some(u64::from((d >> shift) & ((1u64 << width) - 1) != 0))
                            }
                            _ => {
                                let av = [fval!(y), fval!(z)];
                                match eval_bi_scalar_fast(bi, av) {
                                    Some(res) => res,
                                    // SAFETY: frame variables `y` and `z` hold live Lean values matching `bi`'s ABI.
                                    None => unsafe { self.eval_bi2_slow(bi, av)? },
                                }
                            }
                        };
                        if let Some(r) = r {
                            wr!(x, r);
                            continue;
                        }
                    }
                    let ys = [y as u32, z as u32];
                    let v = self.invoke(g, fp, &ys[..n as usize])?;
                    wr!(x, v);
                }
                Op::BiCase { x, bi, y, z, t } => {
                    #[cfg(not(feature = "rc-check"))]
                    let value = if inline {
                        match bi {
                            Bi::ExprIs(tag) if !ref_at!(y).is_external() => Some(u64::from(ref_at!(y).tag() == tag)),
                            Bi::ExprHas { shift, width } if !ref_at!(y).is_external() => {
                                let r = ref_at!(y);
                                let d = r.scalar_field::<u64>(r.num_objs(), 0);
                                Some(u64::from((d >> shift) & ((1u64 << width) - 1) != 0))
                            }
                            _ => {
                                let av = [fval!(y), fval!(z)];
                                match eval_bi_bool_fast(bi, av) {
                                    Some(res) => res,
                                    // SAFETY: frame variables `y` and `z` hold live Lean values matching `bi`'s ABI.
                                    None => unsafe { self.eval_bi2_slow(bi, av)? },
                                }
                            }
                        }
                    } else { None };
                    #[cfg(feature = "rc-check")]
                    let value = None;
                    let value = match value {
                        Some(value) => value,
                        None => {
                            let g = table_at!(t as usize + 2);
                            let ys = [y as u32, z as u32];
                            self.invoke(g, fp, &ys[..bi.bool_args().expect("Boolean operation")])?
                        }
                    };
                    wr!(x, value);
                    let next = if value <= 1 { table_at!(t as usize + value as usize) } else { NONE };
                    if next == NONE { return self.trap_case_missing(value as usize, x as u32, None); }
                    jump!(next);
                }
                Op::TailSelf { a, .. } | Op::TailAdd { a, .. } => {
                    let n = match *op {
                        Op::TailAdd { x, y, z, step, n, .. } => {
                            wr!(z, u64::from(step));
                            let sum = if inline && !cfg!(feature = "rc-check") {
                                fval!(y).wrapping_add(u64::from(step))
                            } else {
                                let f = sl!(a, 2 * n as u32 + 1)[2 * n as usize];
                                self.invoke(f, fp, &[y as u32, z as u32])?
                            };
                            wr!(x, sum);
                            n as u16
                        }
                        Op::TailSelf { n, .. } => n,
                        _ => unreachable!(),
                    };
                    for pair in sl!(a, 2 * n as u32).chunks_exact(2) {
                        wr!(pair[0], fval!(pair[1]));
                    }
                    pc = ops;
                }
                Op::Ap { c, a, n, .. } | Op::TailAp { c, a, n } => {
                    let tail = matches!(*op, Op::TailAp { .. });
                    let x = match *op { Op::Ap { x, .. } => x, _ => 0 };
                    #[cfg(not(feature = "rc-check"))]
                    if !self.trace
                        && let Some((g, arity, fixed)) = ref_at!(c).closure_info()
                        && fixed + n as usize == arity
                        && let Entry::Ir(q) = entry_of!(g)
                    {
                        if let Some(pr) = &mut self.profile { pr.call(&self.frames); }
                        let co = obj_at!(c);
                        let nfp = if tail {
                            let sl_a = sl!(a, n);
                            if sl_a.len() <= INLINE {
                                let mut tmp = [0u64; INLINE];
                                for (d, &y) in tmp.iter_mut().zip(sl_a) { *d = fval!(y); }
                                self.stack.pop(fp);
                                let nfp = self.stack.frame(q, 0)?;
                                for (i, &v) in tmp[..sl_a.len()].iter().enumerate() { rt_wr!(nfp, fixed + i, v); }
                                nfp
                            } else {
                                self.tail_frame_heap(q, fp, fixed, sl_a)?
                            }
                        } else { self.stack.frame(q, RET)? };
                        // SAFETY: `nfp` has room for `fixed` captured arguments at `0..fixed`.
                        let cap_dst = unsafe { std::slice::from_raw_parts_mut(nfp, fixed) };
                        co.take_closure_captures(cap_dst);
                        if !tail {
                            // SAFETY: `nfp.add(fixed)` has room for `n` new arguments; `sl!(a, n)` indices lie in `fp`.
                            unsafe { copy_args(nfp.add(fixed), fp, sl!(a, n)); }
                            self.frames.push(g);
                            // SAFETY: `self.stack.frame(q, RET)` reserved `RET` return words below `nfp`.
                            unsafe {
                                let r = nfp.sub(RET as usize);
                                *r = p as *const Prog as u64;
                                *r.add(1) = fp as u64;
                                *r.add(2) = pc as u64;
                                *r.add(3) = x as u64;
                            }
                            depth += 1;
                        } else {
                            *self.frames.last_mut().expect("IR tail caller") = g;
                        }
                        (p, fp) = (q, nfp);
                        (ops, args, tables) = (p.ops.as_ptr(), p.args.as_ptr(), p.tables.as_ptr());
                        pc = ops;
                        continue;
                    }
                    let v = self.op_apply_slow(obj_at!(c), fp, sl!(a, n))?;
                    if tail { return_value!(v); } else { wr!(x, v); }
                }
                Op::RefRead { x, reference, take, a, n, f: g } => {
                    let v = self.op_ref_read(ref_at!(reference), take, fp, sl!(a, n), g)?;
                    wr!(x, v);
                }
                Op::RefWrite { x, swap, a, f: g } => {
                    let v = self.op_ref_write(swap, fp, sl!(a, 5), g)?;
                    wr!(x, v);
                }
                Op::Bi { x, bi, a, n, f: g } => {
                    let v = self.op_bi(bi, fp, sl!(a, n), g)?;
                    wr!(x, v);
                }
                Op::Reset { x, n, y } => wr!(x, Self::op_reset(obj_at!(y), n as usize)),
                Op::Reuse { x, y, cidx, size, scalar, upd, a } => {
                    wr!(x, Self::op_reuse(obj_at!(y), cidx, scalar as usize, upd, fp, sl!(a, size)));
                }
                Op::UProj { x, i, y } => wr!(x, ref_at!(y).scalar_field::<u64>(i as usize, 0)),
                Op::SProj { x, n, off, y, sc } => wr!(x, self.op_sproj(ref_at!(y), n as usize, off as usize, sc)?),
                Op::Pap { x, f: g, a, n } => wr!(x, self.op_pap(g, fp, sl!(a, n))?),
                Op::Box { x, y, sc } => wr!(x, Self::op_box(sc, fval!(y))),
                Op::Unbox { x, y, sc } => wr!(x, Self::op_unbox(sc, ref_at!(y))),
                Op::IsShared { x, y } => wr!(x, ref_at!(y).is_shared() as u64),
                Op::SharedCase { x, y, t0, t1 } => {
                    let value = ref_at!(y).is_shared() as u64;
                    wr!(x, value);
                    let next = if value == 0 { t0 } else { t1 };
                    if next == NONE { return self.trap_case_missing(value as usize, x as u32, None); }
                    jump!(next);
                }
                Op::Set { x, i, y } => Self::op_set(obj_at!(x), i as usize, obj_at!(y)),
                Op::SetTag { x, c } => Self::op_set_tag(obj_at!(x), c),
                Op::USet { x, i, y } => Self::op_uset(obj_at!(x), i as usize, fval!(y)),
                Op::SSet { x, n, off, y, sc } => Self::op_sset(obj_at!(x), n as usize, off as usize, fval!(y), sc),
                Op::Del { x } => obj_at!(x).del(),
                Op::Wide { idx } => match self.op_wide(p.wide[idx as usize], fp, args, tables)? {
                    WideFlow::Next => {}
                    WideFlow::Jump(to) => jump!(to),
                    WideFlow::Ret(v) => return_value!(v),
                },
                Op::Unreachable => return self.trap_unreachable(),
            }
        }
    }

    /// A saturated closure's arguments follow its declaration's ownership. Resolved primitives need no IR decoding
    /// or ownership scan, but retain their frame for native re-entry and trap attribution.
    #[inline]
    fn call_applied(&mut self, f: u32, args: &[u64]) -> R<u64> {
        #[cfg(not(feature = "rc-check"))]
        if !self.trace && self.profile.is_none() {
            let ent = self.entry.get_copy(f as usize);
            return self.call_applied_entry(ent, f, args);
        }
        self.call(f, args)
    }

    #[cfg(not(feature = "rc-check"))]
    #[inline]
    fn call_applied_entry(&mut self, ent: Entry<H>, f: u32, args: &[u64]) -> R<u64> {
        if !self.trace && self.profile.is_none() {
            match ent {
                Entry::Ir(code) => return self.call_ir_fast(f, code, args),
                Entry::Prim(p, owned) => return self.call_prim_fast(f, p, owned, args),
                Entry::Native(n) => return self.call_native(n, args),
                _ => {}
            }
        }
        self.call(f, args)
    }

    /// Apply closure `c` (consumed) to owned arguments `args`.
    pub fn apply_objs(&mut self, c: Obj, args: impl IntoIterator<Item = Obj>) -> R<Obj> {
        let words: smallvec::SmallVec<[u64; 4]> = args.into_iter().map(|o| o.into_raw() as u64).collect();
        // SAFETY: every word in `words` is an owned `Obj` transferred from `args`.
        unsafe { self.apply_words(c, &words) }
    }

    /// `lean_apply_n`: apply closure `c` (consumed) to owned argument words `args`. A scalar `c` is an erased proof,
    /// which applied to anything is itself.
    ///
    /// # Safety
    /// Every word in `args` must be an owned Lean object value (boxed scalar or live heap object) transferred to this call.
    pub(crate) unsafe fn apply_words(&mut self, c: Obj, args: &[u64]) -> R<Obj> {
        if c.borrow().is_scalar() {
            // SAFETY: caller transferred ownership of every word in `args`.
            for &a in args { drop(unsafe { Obj::from_word(a) }); }
            return Ok(c);
        }
        let Some((fun, arity, fixed)) = c.borrow().closure_info() else {
            return trap("application of a value that is not a closure");
        };
        let n = args.len();
        if fixed + n < arity {
            // SAFETY: caller transferred ownership of every word in `args`.
            return Ok(c.extend_closure(args.iter().map(|&a| unsafe { Obj::from_word(a) })));
        }
        let take = arity - fixed;
        let result = if fixed == 0 {
            drop(c);
            self.call_applied(fun, &args[..take])?
        } else {
            with_closure_args(
                c,
                |dst| dst.copy_from_slice(&args[..take]),
                |values| self.call_applied(fun, values),
            )?
        };
        // SAFETY: `call_applied` returns an owned Lean value.
        let r = unsafe { Obj::from_word(result) };
        if take < n {
            // SAFETY: remaining `args[take..]` are owned Lean values from the caller.
            unsafe { self.apply_words(r, &args[take..]) }
        } else {
            Ok(r)
        }
    }
}

pub fn box_scalar(ty: &Ty, v: u64) -> O {
    std::ptr::with_exposed_provenance_mut(box_sc(sc(ty), v) as usize)
}

/// `box` of a scalar of width `sc`.
#[inline(always)]
pub fn box_sc(sc: Sc, v: u64) -> u64 {
    match sc {
        Sc::U8 | Sc::U16 | Sc::U32 => bx(v as usize) as u64,
        Sc::U64 | Sc::USize | Sc::Float => {
            let mut o = Obj::ctor::<0>(0, [], 8);
            o.set_scalar_field(0, 0, v);
            o.into_raw() as u64
        }
        Sc::Float32 => {
            let mut o = Obj::ctor::<0>(0, [], 4);
            o.set_scalar_field(0, 0, v as u32);
            o.into_raw() as u64
        }
        Sc::Obj => v,
    }
}

/// `unbox` to a scalar of width `sc`.
#[inline(always)]
pub fn unbox_sc(sc: Sc, o: Ref<'_>) -> u64 {
    match sc {
        Sc::U8 | Sc::U16 | Sc::U32 => o.unbox() as u64,
        Sc::U64 | Sc::USize | Sc::Float => o.scalar_field::<u64>(0, 0),
        Sc::Float32 => o.scalar_field::<u32>(0, 0) as u64,
        Sc::Obj => o.addr() as u64,
    }
}

pub fn unbox_scalar_ref(ty: &Ty, o: Ref<'_>) -> u64 {
    match ty {
        Ty::U8 | Ty::U16 | Ty::U32 => o.unbox() as u64,
        Ty::U64 | Ty::USize | Ty::Float => o.scalar_field::<u64>(0, 0),
        Ty::Float32 => o.scalar_field::<u32>(0, 0) as u64,
        _ => o.addr() as u64,
    }
}

impl<H: Host> Rt<H> {
    /// Report a segmentation fault on this thread with its running IR functions, a stack overflow as stock Lean does,
    /// and let any other take its default action ([`crate::segv`]); `self` must stay in place.
    pub fn install_segv_handler(&self) {
        fn names<H: Host>(p: *const ()) -> String {
            // SAFETY: `p` is the pinned `&Rt<H>` registered with `crate::segv::install` on this thread.
            let rt = unsafe { &*(p as *const Rt<H>) };
            rt.frames.iter().rev().take(12).map(|&f| rt.name_of(f)).collect::<Vec<_>>().join(" < ")
        }
        #[cfg(feature = "rc-check")]
        if let Ok(w) = std::env::var("LEAN_RT_WATCH") {
            WATCH.store(usize::from_str_radix(w.trim_start_matches("0x"), 16).unwrap(), std::sync::atomic::Ordering::Relaxed);
        }
        crate::segv::install(self as *const Self as *const (), names::<H>);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct TestHost;
    impl Host for TestHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
        fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
        fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
    }

    fn obj_word(w: u64) -> Obj {
        // SAFETY: test helper wrapping an owned Lean value word returned by `Rt::call`.
        unsafe { Obj::from_word(w) }
    }

    #[test]
    fn learned_flags_follow_names_into_the_runtime_directory() {
        let mut rt = Rt::new(TestHost);
        let mut set = crate::learned::LearnedSet::default();
        let name = |s| Obj::<crate::views::Name>::of_str(s).persist();
        let [f, g, h, imported] = ["Test.f", "Test.g", "Test.h", "Test.imported"].map(name);
        rt.fun_id_of(name("Test.unreported"));
        rt.fun_id_of(imported);
        rt.finish_imports();
        rt.compact_imported_index();
        let [f_bytes, g_bytes, h_bytes, imported] = [f, g, h, imported].map(crate::native::encode_name);
        let mut first = vec![
            (f_bytes.clone(), 0, true), (f_bytes.clone(), 0, false), (g_bytes.clone(), 0, false),
            (h_bytes.clone(), 1, false), (imported.clone(), 0, true),
        ];
        set.retain_new(&rt, &mut first);
        assert_eq!(first, [
            (f_bytes.clone(), 0, true), (g_bytes.clone(), 0, false),
            (h_bytes.clone(), 1, false), (imported.clone(), 0, true),
        ]);
        rt.fun_id_of(f);
        rt.fun_id_of(h);
        let mut next = vec![
            (f_bytes.clone(), 0, false), (f_bytes.clone(), 1, false), (f_bytes.clone(), 1, true),
            (imported.clone(), 0, false),
        ];
        set.retain_new(&rt, &mut next);
        assert_eq!(next, [(f_bytes.clone(), 1, true)]);
        assert_eq!(set.unresolved_len(), 1, "only Test.g is still unknown");
        let mut saved = set.persisted(&rt);
        saved.sort();
        let mut expected = [(f_bytes, true), (g_bytes, false), (h_bytes, false), (imported, true)];
        expected.sort();
        assert_eq!(saved, expected);
    }

    #[test]
    fn a_learned_constant_waits_for_one_no_process_learned() {
        use crate::views::{IrArg, IrDecl, IrDeclInfo, IrExpr, IrFnBody, IrParam, IrType, Name};
        fn message(rt: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { crate::prims::io::eprintln(rt, "message").map(|()| bx(0) as u64) }
        fn fail(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { trap("another failure") }
        let mut rt = Rt::new(TestHost);
        let id = Obj::<crate::view::Nat>::small;
        // `name := callee`, or `()` without one.
        let constant = |rt: &mut Rt<TestHost>, name, callee: Option<&str>| {
            let body = match callee {
                None => Obj::<IrFnBody>::ret(Obj::<IrArg>::erased()),
                Some(g) => Obj::<IrFnBody>::vdecl(id(0), Obj::<IrType>::object(),
                    Obj::<IrExpr>::fap(Obj::<Name>::of_str(g), Obj::array_of(std::iter::empty())),
                    Obj::<IrFnBody>::ret(Obj::<IrArg>::var(id(0)))),
            };
            let info = Obj::<IrDeclInfo>::new(Obj::none(), id(0), id(1));
            let params = Obj::array_of(std::iter::empty::<Obj<IrParam>>());
            rt.add_ir_decl(Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), params, Obj::<IrType>::object(), body, info).borrow());
            rt.find_str(name).unwrap()
        };
        let learned = |name| (crate::native::encode_name(Obj::<Name>::of_str(name).borrow()), 0, true);
        let inner = constant(&mut rt, "inner", None);
        let outer = constant(&mut rt, "outer", Some("inner"));
        rt.absorb(&[learned("outer")]);
        assert!(!rt.has_value(inner) && !rt.has_value(outer), "no process learned `inner`");
        // The refusal leaves nothing for the next trap to report.
        assert!(rt.trapped_frames.is_empty());
        let failing = ir(&mut rt, "failing", 1, vec![], vec![]);
        rt.fns[failing as usize].kind = Kind::prim(fail, Own::Borrow);
        rt.fns[failing as usize].host = true;
        assert_eq!(rt.call(failing, &[bx(0) as u64]).unwrap_err().0, "another failure");
        assert_eq!(rt.trap_frames(), "failing");
        // The process that needs `outer` computes it, and a report in either order gives both.
        assert!(rt.constant(outer).is_ok() && rt.has_value(inner));
        let first = constant(&mut rt, "first", None);
        let second = constant(&mut rt, "second", Some("first"));
        rt.absorb(&[learned("second"), learned("first")]);
        assert!(rt.has_value(first) && rt.has_value(second));
        // One learned wrongly prints nothing here.
        let printing = constant(&mut rt, "printing", Some("message"));
        let print = rt.fun_id_of(Obj::<Name>::of_str("message").borrow());
        rt.fns[print as usize].kind = Kind::prim(message, Own::Decl);
        rt.fns[print as usize].host = true;
        rt.absorb(&[learned("printing"), learned("message")]);
        assert!(!rt.has_value(printing) && rt.fns[printing as usize].const_failed);
        rt.absorbing = true;
        assert_eq!(rt.call(print, &[]).unwrap_err().0, "a constant computed ahead uses a standard stream");
    }

    #[test]
    fn file_name_observation_tracks_only_active_string_addr() {
        let mut rt = Rt::new(TestHost);
        let file = Obj::<crate::view::Str>::string_of("/checkout-a/Foo.lean");
        let other = Obj::<crate::view::Str>::string_of("/checkout-a/Foo.lean");
        rt.track_file_name(file.borrow().addr());
        assert!(!rt.file_name_observed());
        rt.observe_str(other.borrow().addr());
        assert!(!rt.file_name_observed(), "unrelated string with same text must not trigger");
        rt.observe_str(file.borrow().addr());
        assert!(rt.file_name_observed());
        rt.set_file_name_observed(false);
        assert!(!rt.file_name_observed());
        observe_str_capi(file.borrow().addr());
        assert!(rt.file_name_observed(), "C-ABI observer must report into file_name_observed");
        assert!(rt.clear_file_name());
        assert!(!rt.file_name_observed());
        rt.observe_str(file.borrow().addr());
        assert!(!rt.file_name_observed(), "cleared tracker must ignore later accesses");
    }

    #[test]
    fn add_ir_decl_links_extern_against_export_symbols() {
        let mut rt = Rt::new(TestHost);
        let anon = Obj::<crate::views::Name>::anonymous_impl();
        let target_name = crate::name::mk_str(anon.clone(), "exportedTarget");
        let target_id = rt.fun_id_of(target_name.borrow());
        let mut syms = FxHashMap::default();
        syms.insert("my_exported_sym".to_string(), target_id);
        rt.export_symbols = std::sync::Arc::new(syms);

        let ext_name = crate::name::mk_str(anon.clone(), "dynamicExtern");
        let entry = Obj::ctor(
            2,
            [
                crate::name::mk_str(anon, "all").erase(),
                Obj::<crate::view::Str>::string_of("my_exported_sym").erase(),
            ],
            0,
        );
        let ext_list = Obj::ctor(1, [entry, Obj::scalar(0)], 0);
        let decl = Obj::ctor(
            1,
            [ext_name.clone().erase(), Obj::array_of(std::iter::empty::<Obj>()).erase(), Obj::scalar(7), ext_list],
            0,
        )
        .downcast::<crate::views::IrDecl>()
        .unwrap();

        rt.add_ir_decl(decl.borrow());
        let ext_id = rt.fun_id_of(ext_name.borrow());
        assert!(matches!(rt.fns[ext_id as usize].kind, Kind::Alias(id) if id == target_id));
    }

    fn ref_word<'a>(w: u64) -> Ref<'a> {
        // SAFETY: test helper borrowing a live Lean value word.
        unsafe { Ref::from_word(w) }
    }

    /// A child process of [`segmentation_faults_other_than_stack_overflows_take_their_default_action`] runs the scenario
    /// `LEAN_RT_SEGV` names on a runtime with the handler installed.
    fn segv_scenario(scenario: &str) -> ! {
        fn deep(n: u64) -> u64 {
            let frame = [n; 512];
            std::hint::black_box(&frame);
            deep(n + 1) + std::hint::black_box(frame[0])
        }
        let run = |scenario: String| {
            let rt = Rt::new(TestHost);
            rt.install_segv_handler();
            match scenario.as_str() {
                // SAFETY: isolated child process intentionally triggering a null-dereference SIGSEGV to test the handler.
                "null" => unsafe { std::ptr::write_volatile(std::ptr::null_mut::<u64>(), 1) },
                // SAFETY: isolated child process sending SIGSEGV to itself to test signal dispatch.
                "kill" => unsafe { libc::kill(libc::getpid(), libc::SIGSEGV); },
                "overflow" => { deep(0); }
                "fiber guard" => {
                    let stack = crate::tasks::fiber::Stack::new();
                    crate::segv::run_on(Some(stack.guard()));
                    // SAFETY: isolated child process intentionally faulting on the fiber stack guard page.
                    unsafe { std::ptr::write_volatile((stack.guard().1 - 8) as *mut u64, 1) };
                }
                s => panic!("no scenario {s}"),
            }
            std::thread::sleep(std::time::Duration::from_secs(5));
        };
        let scenario = scenario.to_string();
        std::thread::Builder::new().stack_size(8 << 20).spawn(move || run(scenario)).unwrap().join().unwrap();
        std::process::exit(0)
    }

    #[test]
    fn segmentation_faults_other_than_stack_overflows_take_their_default_action() {
        use std::os::unix::process::ExitStatusExt;
        if let Ok(s) = std::env::var("LEAN_RT_SEGV") { segv_scenario(&s); }
        // Each scenario: whether it is an overflow, and whether the kernel raised it (and the handler reports it).
        for (scenario, overflow, reported) in [("null", false, true), ("kill", false, false), ("overflow", true, true), ("fiber guard", true, true)] {
            let out = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", "interp::tests::segmentation_faults_other_than_stack_overflows_take_their_default_action", "--nocapture"])
                .env("LEAN_RT_SEGV", scenario).output().unwrap();
            let stderr = String::from_utf8_lossy(&out.stderr);
            let signal = if overflow { libc::SIGABRT } else { libc::SIGSEGV };
            assert_eq!(out.status.signal(), Some(signal), "{scenario}: {} {stderr}", out.status);
            assert_eq!(stderr.contains("Stack overflow detected. Aborting."), overflow, "{scenario}: {stderr}");
            for line in ["[segv] fault at ", "[segv] ip 0x", "[segv] Lean frames: ", "[segv] backtrace:"] {
                assert_eq!(stderr.contains(line), reported, "{scenario}: {line}: {stderr}");
            }
            if scenario == "null" { assert!(stderr.contains("[segv] fault at 0x0 (si_code 1)"), "{stderr}"); }
        }
    }

    #[test]
    fn profile_charges_recursive_functions_once_and_handles_clock_resets() {
        thread_local! { static CLOCK: std::cell::Cell<u64> = const { std::cell::Cell::new(0) }; }
        fn clock() -> u64 { CLOCK.get() }
        CLOCK.set(100);
        let mut p = Profile::new(1, clock);
        CLOCK.set(140);
        p.call(&[2, 5, 2]);
        assert_eq!(p.incl[2], 40);
        assert_eq!(p.incl[5], 40);
        assert_eq!(p.own[2], 40);
        assert_eq!(p.own[5], 0);
        CLOCK.set(200);
        p.call(&[5, 1001]);
        assert_eq!(p.incl[5], 100);
        assert_eq!(p.incl[1001], 60);
        assert_eq!(p.own[1001], 60);
        // Excluding a completed span may move the clock back. Charge only subsequent work.
        CLOCK.set(150);
        p.call(&[1001]);
        CLOCK.set(170);
        p.call(&[1001]);
        assert_eq!(p.own[1001], 80);
        CLOCK.set(250);
        p.reset();
        CLOCK.set(260);
        p.call(&[2]);
        assert_eq!(p.own[2], 50);
    }

    #[test]
    fn task_heartbeats_are_isolated_and_restored_on_errors() {
        use crate::tasks::with_task;
        let original = crate::obj::heartbeats();
        crate::obj::set_heartbeats(123);
        let mut rt = Rt::new(TestHost);
        let result: R<()> = with_task(&mut rt, true, |rt| {
            assert_eq!(crate::obj::heartbeats(), 0);
            crate::obj::add_heartbeats(10);
            with_task(rt, true, |_| {
                assert_eq!(crate::obj::heartbeats(), 0);
                crate::obj::add_heartbeats(1000);
                Ok(())
            })?;
            assert_eq!(crate::obj::heartbeats(), 10);
            trap("task error")
        });
        assert!(result.is_err());
        assert_eq!(crate::obj::heartbeats(), 123);
        with_task(&mut rt, false, |_| {
            assert_eq!(crate::obj::heartbeats(), 123);
            crate::obj::add_heartbeats(7);
            Ok(())
        }).unwrap();
        assert_eq!(crate::obj::heartbeats(), 130);
        crate::obj::set_heartbeats(original);
    }

    #[test]
    fn task_scheduler_orders_ready_tasks_by_priority() {
        use crate::tasks::{io_as_task, io_wait};
        use std::cell::RefCell;

        thread_local! { static ORDER: RefCell<Vec<usize>> = const { RefCell::new(Vec::new()) }; }

        fn record(_: &mut Rt<TestHost>, args: &[u64]) -> R<u64> {
            let id = ref_word(args[0]).unbox();
            ORDER.with(|order| order.borrow_mut().push(id));
            Ok(bx(id) as u64)
        }

        let mut rt = Rt::new(TestHost);
        rt.prim("record_task_order", record, Own::Decl);
        let f = named(&mut rt, "record_task_order");
        rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name(), (0..2).map(|x| Param { x, borrow: false, ty: Ty::TObject }).collect(), Ty::TObject, None).into());
        let tasks = [1, 8, 3, 8, 9].into_iter().enumerate().map(|(id, priority)| {
            let closure = Obj::closure_of(f, 2, vec![Obj::scalar(id)]);
            (io_as_task().imp)(&mut rt, &[0, closure.into_raw() as u64, bx(priority) as u64, 0]).unwrap()
        }).collect::<Vec<_>>();

        // The dedicated action ran without a scheduling point in the creator.
        ORDER.with(|order| assert_eq!(*order.borrow(), [4]));
        for (id, task) in tasks.into_iter().enumerate() {
            assert_eq!((io_wait().imp)(&mut rt, &[0, task, 0]).unwrap(), bx(id) as u64);
        }
        // Waiting on the low-priority task does not make it jump the queue.
        ORDER.with(|order| assert_eq!(*order.borrow(), [4, 1, 3, 2, 0]));
    }

    static TASK_UV_TEST: std::sync::Mutex<()> = std::sync::Mutex::new(());

    #[test]
    fn background_result_starts_before_the_runtime_waits() {
        use std::sync::mpsc::channel;
        use std::time::Duration;

        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(TestHost);
        let (sender, result) = crate::tasks::background_work::<u32>().unwrap();
        let (started, running) = channel();
        let (finish, release) = channel();
        let worker = std::thread::spawn(move || {
            started.send(()).unwrap();
            sender.finish(release.recv().unwrap());
        });
        running.recv_timeout(Duration::from_secs(2)).unwrap();
        finish.send(41).unwrap();
        assert_eq!(result.wait(&mut rt).unwrap(), 41);
        worker.join().unwrap();
        while crate::prims::uv::run_once(&mut rt).unwrap() {}
    }

    #[test]
    fn a_background_notice_can_arrive_while_another_runtime_polls() {
        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let (send, result) = crate::tasks::background_work::<u32>().unwrap();
        std::thread::spawn(move || send.finish(41)).join().unwrap();
        let mut other = Rt::new(TestHost);
        while crate::prims::uv::run_once(&mut other).unwrap() {}
        let mut rt = Rt::new(TestHost);
        assert_eq!(result.wait(&mut rt).unwrap(), 41);
    }

    #[test]
    fn a_lean_task_waits_for_work_already_running_on_another_thread() {
        use std::sync::mpsc::channel;
        use std::time::Duration;

        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(TestHost);
        let (sender, task) = crate::tasks::background_task(&mut rt, |_, value: PublishedObj| Ok(value.into_obj())).unwrap();
        let (started, running) = channel();
        let (finish, release) = channel::<PublishedObj>();
        let worker = std::thread::spawn(move || {
            started.send(()).unwrap();
            let input = release.recv().unwrap().into_obj();
            sender.finish(PublishedObj::pure(Obj::ctor(0, [input, Obj::scalar(41)], 0)).unwrap());
        });
        running.recv_timeout(Duration::from_secs(2)).unwrap();
        let text = Obj::string("worker input");
        finish.send(PublishedObj::pure(text.clone()).unwrap()).unwrap();
        let value = obj_word((crate::tasks::io_wait().imp)(&mut rt, &[0, task.into_raw() as u64, 0]).unwrap());
        assert!(value.borrow().field(0).same(text.borrow()));
        assert_eq!(value.borrow().field(1).unbox(), 41);
        drop(value);
        worker.join().unwrap();
        while crate::prims::uv::run_once(&mut rt).unwrap() {}
    }

    #[test]
    fn pending_promise_tasks_cross_runtimes() {
        use std::sync::mpsc::channel;
        use std::time::Duration;

        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let mut owner = Rt::new(TestHost);
        let promise = crate::tasks::new_promise(&mut owner);
        // SAFETY: pending promise task carries no thread-local host handles and is marked shared by `PublishedObj::new`.
        let task = unsafe { PublishedObj::new(promise.borrow().task().to_owned()) };
        let (ready, waiting) = channel();
        let worker = std::thread::spawn(move || {
            let mut foreign = Rt::new(TestHost);
            ready.send(()).unwrap();
            let task = task.into_obj();
            let result = obj_word((crate::tasks::io_wait().imp)(&mut foreign, &[0, task.into_raw() as u64, 0]).unwrap());
            assert_eq!(result.borrow().field(0).unbox(), 41);
            drop(result);
        });
        waiting.recv_timeout(Duration::from_secs(2)).unwrap();
        std::thread::sleep(Duration::from_millis(20));
        crate::tasks::resolve(&mut owner, promise.borrow(), Obj::scalar(41)).unwrap();
        worker.join().unwrap();

        let promise = crate::tasks::new_promise(&mut owner);
        let task = promise.borrow().task().to_owned();
        // SAFETY: promise carries no thread-local host handles and is marked shared by `PublishedObj::new`.
        let promise = unsafe { PublishedObj::new(promise) };
        let worker = std::thread::spawn(move || {
            let mut foreign = Rt::new(TestHost);
            let promise = promise.into_obj();
            std::thread::sleep(Duration::from_millis(20));
            crate::tasks::resolve(&mut foreign, promise.borrow(), Obj::scalar(42)).unwrap();
        });
        let result = obj_word((crate::tasks::io_wait().imp)(&mut owner, &[0, task.into_raw() as u64, 0]).unwrap());
        assert_eq!(result.borrow().field(0).unbox(), 42);
        drop(result);
        worker.join().unwrap();
    }

    #[test]
    fn local_unresolved_promise_reports_deadlock() {
        let mut rt = Rt::new(TestHost);
        let promise = crate::tasks::new_promise(&mut rt);
        let task = promise.borrow().task().to_owned();
        let error = (crate::tasks::io_wait().imp)(&mut rt, &[0, task.into_raw() as u64, 0]).unwrap_err();
        assert!(error.0.contains("waiting on something no running task"), "{}", error.0);
    }

    #[test]
    fn task_scheduler_polls_uv_during_blocking_io_with_no_other_fiber() {
        use crate::prims::uv::{self, UvHandle};
        use leap_sys::uv::uv_handle_t;
        use std::sync::mpsc::{Sender, channel};
        use std::time::Duration;

        static PENDING: std::sync::Mutex<Option<Sender<()>>> = std::sync::Mutex::new(None);

        extern "C" fn signal(handle: *mut uv_handle_t) {
            let handle = UvHandle::of_callback(handle);
            if let Some(sender) = PENDING.lock().unwrap().take() {
                let _ = sender.send(());
            }
            handle.close();
        }

        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(TestHost);
        let (sender, receiver) = channel::<()>();
        *PENDING.lock().unwrap() = Some(sender);
        let timer = UvHandle::timer().unwrap();
        assert_eq!(timer.timer_start(signal, 1, 0), 0);
        let result = crate::tasks::blocking(&mut rt, move || receiver.recv_timeout(Duration::from_secs(2)));
        while uv::run_once(&mut rt).unwrap() {}
        assert!(result.unwrap().is_ok());
    }

    #[test]
    fn task_scheduler_can_block_in_a_synchronous_timer_continuation() {
        use crate::prims::uv::{self, UvHandle};
        use leap_sys::uv::uv_handle_t;
        use crate::tasks::{io_map_task, io_wait, new_promise, promise_result_opt, resolve, sleep};

        thread_local! {
            static PENDING_PROMISE: std::cell::RefCell<Option<Obj<crate::tasks::Promise>>> = const { std::cell::RefCell::new(None) };
        }

        extern "C" fn signal(handle: *mut uv_handle_t) {
            let handle = UvHandle::of_callback(handle);
            let promise = PENDING_PROMISE.with(|p| p.borrow_mut().take()).expect("pending promise");
            handle.close();
            uv::in_callback::<TestHost>(|rt| resolve(rt, promise.borrow(), Obj::scalar(41)));
        }

        fn delay(rt: &mut Rt<TestHost>, args: &[u64]) -> R<u64> {
            let result = obj_word(args[0]);
            sleep(rt, 1)?;
            Ok(bx(result.borrow().field(0).unbox() + 1) as u64)
        }

        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(TestHost);
        rt.prim("delay_timer_result", delay, Own::Decl);
        let f = named(&mut rt, "delay_timer_result");
        rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name(), (0..2).map(|x| Param { x, borrow: false, ty: Ty::TObject }).collect(), Ty::TObject, None).into());
        let promise = new_promise(&mut rt);
        let source = (promise_result_opt().imp)(&mut rt, &[0, promise.borrow().addr() as u64]).unwrap();
        let closure = Obj::closure(f, 2);
        let task = (io_map_task().imp)(&mut rt, &[0, 0, closure.into_raw() as u64, source, bx(0) as u64, 1, 0]).unwrap();
        PENDING_PROMISE.with(|p| *p.borrow_mut() = Some(promise));
        let timer = UvHandle::timer().unwrap();
        assert_eq!(timer.timer_start(signal, 1, 0), 0);
        assert_eq!((io_wait().imp)(&mut rt, &[0, task, 0]).unwrap(), bx(42) as u64);
        while uv::run_once(&mut rt).unwrap() {}
    }

    #[test]
    fn task_scheduler_sleeps_from_the_current_time() {
        use crate::prims::uv;
        use std::time::{Duration, Instant};

        let _event_loop = TASK_UV_TEST.lock().unwrap();
        let mut rt = Rt::new(TestHost);
        // Leave the cached loop clock behind the current time before starting a new sleep.
        leap_sys::uv::update_time();
        std::thread::sleep(Duration::from_millis(40));
        let start = Instant::now();
        crate::tasks::sleep(&mut rt, 25).unwrap();
        assert!(start.elapsed() >= Duration::from_millis(20));
        while uv::run_once(&mut rt).unwrap() {}
    }

    fn named<H: Host>(rt: &mut Rt<H>, s: &str) -> u32 {
        rt.fun_id_of(crate::name::mk_str(Obj::<crate::views::Name>::anonymous_impl(), s).borrow())
    }

    fn ir<H: Host>(rt: &mut Rt<H>, name: &str, np: u32, ops: Vec<Op>, args: Vec<u32>) -> u32 {
        let f = named(rt, name);
        let nvars = ops.iter().map(|op| match *op {
            Op::Ctor { x, .. } | Op::Fap { x, .. } | Op::Val { x, .. } | Op::Bi2 { x, .. } | Op::Pap { x, .. } => x as u32 + 1,
            Op::Ret { y } => y as u32 + 1,
            _ => 0,
        }).max().unwrap_or(0).max(np).max(2);
        let p = Box::leak(Box::new(Prog { ops, args, tables: Vec::new(), wide: Vec::new(), nvars, np, erased: false }));
        rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name(), (0..np).map(|x| Param { x, borrow: true, ty: Ty::U64 }).collect(), Ty::U64, None).into());
        rt.fns[f as usize].kind = Kind::Ir;
        rt.fns[f as usize].code = Some(p);
        if np > 0 { rt.entry[f as usize] = Entry::Ir(p); }
        f
    }

    #[test]
    fn discarded_fold_state_is_recognized_before_inlining() {
        use crate::ir::{Expr, Instr, FOLD_RESULT};
        use crate::views::{IrArg, IrDecl, IrDeclInfo, IrExpr, IrFnBody, IrParam, IrType, Name};
        let mut rt = Rt::new(TestHost);
        let id = Obj::<crate::view::Nat>::small;
        let decl = |name, body| {
            let params = Obj::array_of((0..4).map(|x| Obj::<IrParam>::new(id(x), false, Obj::<IrType>::object())));
            let info = Obj::<IrDeclInfo>::new(Obj::none(), id(0), id(1));
            Obj::<IrDecl>::fdecl(Obj::<Name>::of_str(name), params, Obj::<IrType>::object(), body, info)
        };
        let call = |name| Obj::<IrExpr>::fap(name, Obj::array_of((0..4).map(|x| Obj::<IrArg>::var(id(x)))));
        let ret = |x| Obj::<IrFnBody>::ret(Obj::<IrArg>::var(id(x)));
        let name = "Lean.Expr.FoldConstsImpl.fold._redArg";
        // An inlineable wrapper around the recursive visit, as in Lean's fold.
        let fold = decl(name, Obj::<IrFnBody>::vdecl(id(4), Obj::<IrType>::object(),
            call(Obj::<Name>::of_str("visit")), ret(4)));
        rt.add_ir_decl(fold.borrow());
        let project = |f| {
            let done = Obj::<IrFnBody>::dec(id(4), id(1), true, false, ret(5));
            let keep = Obj::<IrFnBody>::inc(id(5), id(1), false, false, done);
            let fst = Obj::<IrFnBody>::vdecl(id(5), Obj::<IrType>::object(), Obj::<IrExpr>::proj(id(0), id(4)), keep);
            Obj::<IrFnBody>::vdecl(id(4), Obj::<IrType>::object(), call(f), fst)
        };
        rt.add_ir_decl(decl("caller", project(Obj::<Name>::of_str(name))).borrow());
        let caller = rt.find_str("caller").unwrap();
        let wrapper = rt.find_str(name).unwrap();
        assert!(rt.inline_body_of(wrapper).is_some());
        assert_eq!(rt.inline_body_of(caller).unwrap().body.instrs.len(), 4);
        let result = rt.fun_id_of(Obj::<Name>::of_str(FOLD_RESULT).borrow());
        rt.fns[result as usize].host = true;
        let body = rt.inline_body_of(caller).unwrap();
        assert!(matches!(&body.body.instrs[..], [Instr::VDecl(_, _, Expr::Fap(g, _))] if *g == result));
        assert!(matches!(rt.code(caller).ops[0], Op::Tail { f, .. } if f == result));

        let other = crate::name::mk_str(Obj::<Name>::anonymous_impl(), name);
        rt.add_ir_decl(decl("other", project(other)).borrow());
        let other = rt.find_str("other").unwrap();
        assert_eq!(rt.inline_body_of(other).unwrap().body.instrs.len(), 4);
    }

    #[test]
    fn join_transfers_preserve_values_on_every_branch() {
        for arity in 0..=3 {
            for branch in 0..=1 {
                let mut rt = Rt::new(TestHost);
                let f = ir(&mut rt, "join_transfers", 4, vec![], vec![]);
                let params = (0..arity).map(|i| Param { x: 4 + i, borrow: true, ty: Ty::U64 }).collect();
                let alts = (0..=1).map(|tag| (Some(tag), false, Block {
                    instrs: vec![],
                    term: Box::new(Term::Jmp(0, (0..arity).map(|i| Arg::Var(if tag == 0 { i + 1 } else { 3 - i })).collect())),
                })).collect();
                let returned = if arity == 0 { 0 } else { 4 };
                let code = Code { params: vec![0, 1, 2, 3], nvars: 9, jps: vec![JoinPoint {
                    params, body: Block {
                        instrs: vec![
                            Instr::VDecl(7, Ty::Object, Expr::Box(Ty::U64, returned)),
                            Instr::VDecl(8, Ty::U64, Expr::Unbox(7)),
                            Instr::Dec(7, 1, false),
                        ],
                        term: Box::new(Term::Ret(Arg::Var(8))),
                    },
                }], body: Block { instrs: vec![], term: Box::new(Term::Case(Obj::<crate::views::Name>::anonymous_impl(), 0, Ty::U64, alts)) } };
                let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
                match arity {
                    0 => assert!(p.ops.iter().any(|op| matches!(op, Op::Jump { .. }))),
                    1 => assert!(p.ops.iter().any(|op| matches!(op, Op::MoveJump { .. }))),
                    _ => assert!(p.ops.iter().any(|op| matches!(op, Op::Jmp { .. } | Op::Move2Jump { .. }))),
                }
                rt.fns[f as usize].code = Some(p);
                rt.entry[f as usize] = Entry::Ir(p);
                let value = rt.call(f, &[branch, 11, 22, 33]).unwrap();
                assert_eq!(value, if arity == 0 { branch } else if branch == 0 { 11 } else { 33 });
            }
        }
    }

    #[test]
    fn imported_thunk_restores_a_trapping_initializer_and_keeps_captures_local() {
        use crate::prims::sys::thunk_force;
        use std::sync::atomic::{AtomicUsize, Ordering};
        static ATTEMPTS: AtomicUsize = AtomicUsize::new(0);

        fn evaluate(rt: &mut Rt<TestHost>, args: &[u64]) -> R<u64> {
            let capture = obj_word(args[0]);
            assert!(rt.import_thunks);
            assert!(!capture.borrow().is_imported_thunk());
            assert!(!capture.borrow().is_task_shared_cell());
            let value = Obj::ctor(0, [Obj::scalar(37)], 0);
            if ATTEMPTS.fetch_add(1, Ordering::Relaxed) == 0 { return trap("initialization"); }
            Ok(value.into_raw() as u64)
        }
        let mut rt = Rt::new(TestHost);
        rt.prim("imported_thunk_fixture", evaluate, Own::Decl);
        let f = named(&mut rt, "imported_thunk_fixture");
        let params = (0..2).map(|x| Param { x, borrow: false, ty: Ty::Object }).collect();
        rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name(), params, Ty::Object, None).into());
        let local = Obj::new_thunk_in(Obj::closure(0, 1), 7);
        let thunk = Obj::new_imported_thunk(Obj::closure_of(f, 2, vec![local.clone()]), 7);
        let t = thunk.borrow();
        assert_eq!(t.cell_context(), 7);
        t.set_cell_context(crate::obj::ESCAPED_CONTEXT);
        assert!(t.is_imported_thunk());
        let start = crate::obj::heartbeats();
        assert_eq!(thunk_force(&mut rt, t).err().unwrap().0, "initialization");
        assert!(!rt.import_thunks);
        assert_eq!(crate::obj::heartbeats(), start);
        for _ in 0..2 {
            assert_eq!(thunk_force(&mut rt, t).unwrap().borrow().field(0).unbox(), 37);
            assert_eq!(crate::obj::heartbeats(), start);
            assert!(!rt.import_thunks);
        }
        assert_eq!(ATTEMPTS.load(Ordering::Relaxed), 2);
        assert_eq!(local.borrow().cell_context(), 7);
        assert!(!local.borrow().is_task_shared_cell());

        let pending = Obj::new_imported_thunk(Obj::closure(0, 1), 7);
        pending.borrow().mark_task_shared();
        assert!(pending.borrow().is_imported_thunk());
        assert!(pending.borrow().is_task_shared_cell());
        assert_eq!(pending.borrow().cell_context(), crate::obj::ESCAPED_CONTEXT);
        pending.mark_mt();
        assert!(pending.borrow().is_imported_thunk());
    }

    #[test]
    fn shared_thunk_publishes_one_success_after_an_evaluation_trap() {
        use std::sync::{Barrier, atomic::{AtomicUsize, Ordering}};
        static EVALUATIONS: AtomicUsize = AtomicUsize::new(0);

        fn evaluate(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> {
            if EVALUATIONS.fetch_add(1, Ordering::Relaxed) == 0 { return trap("thunk evaluation"); }
            Ok(Obj::string("evaluated").into_raw() as u64)
        }
        fn runtime() -> (Rt<TestHost>, u32) {
            let mut rt = Rt::new(TestHost);
            rt.prim("shared_thunk_fixture", evaluate, Own::Decl);
            let f = named(&mut rt, "shared_thunk_fixture");
            rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name(), vec![Param { x: 0, borrow: false, ty: Ty::Object }], Ty::Object, None).into());
            (rt, f)
        }
        let (mut rt, f) = runtime();
        let thunk = Obj::new_thunk_in(Obj::closure(f, 1), 0);
        thunk.mark_mt();
        let address = thunk.borrow().addr();
        let barrier = Barrier::new(2);
        std::thread::scope(|scope| {
            let run = || {
                let (mut rt, entry) = runtime();
                assert_eq!(f, entry);
                barrier.wait();
                let t = ref_word(address as u64);
                crate::prims::sys::thunk_force(&mut rt, t)
                    .map(|value| value.borrow().str() == "evaluated")
            };
            let first = scope.spawn(run);
            let second = scope.spawn(run);
            let results = [first.join().unwrap(), second.join().unwrap()];
            assert_eq!(results.iter().filter(|r| matches!(r, Ok(true))).count(), 1);
            assert_eq!(results.iter().filter_map(|r| r.as_ref().err()).next().unwrap().0, "thunk evaluation");
        });
        let result = crate::prims::sys::thunk_force(&mut rt, thunk.borrow()).unwrap();
        assert_eq!(result.borrow().str(), "evaluated");
        assert_eq!(EVALUATIONS.load(Ordering::Relaxed), 2);
        drop(thunk);
    }

    #[test]
    fn reference_reads_and_takes_preserve_cell_ownership() {
        for trace in [false, true] {
            for take in [false, true] {
                let mut rt = Rt::new(TestHost);
                rt.trace = trace;
                let name = if take { "ST.Prim.Ref.take" } else { "ST.Prim.Ref.get" };
                let read = if take { crate::prims::sys::ref_take::<TestHost>() } else { crate::prims::sys::ref_get::<TestHost>() };
                rt.prim(name, read.imp, Own::Typed(read.sig));
                let g = named(&mut rt, name);
                rt.fns[g as usize].head = Some(DeclHead::new(rt.fns[g as usize].name(), (0..4).map(|x| Param { x, borrow: true, ty: if x == 2 { Ty::Object } else { Ty::Erased } }).collect(), Ty::Object, None).into());
                let f = ir(&mut rt, "read_reference", 1, vec![], vec![]);
                let code = Code { params: vec![0], nvars: 2, jps: vec![], body: Block {
                    instrs: vec![Instr::VDecl(1, Ty::Object, Expr::Fap(g, vec![Arg::Erased, Arg::Erased, Arg::Var(0), Arg::Erased]))],
                    term: Box::new(Term::Ret(Arg::Var(1))),
                }};
                let p = Box::leak(Box::new(flatten(f, code, &|g| rt.builtin(g))));
                assert!(matches!(p.ops[0], Op::RefRead { .. }));
                rt.fns[f as usize].code = Some(p);
                rt.entry[f as usize] = Entry::Ir(p);
                let value = Obj::string("cell value");
                let value_addr = value.borrow().addr();
                let cell = Obj::new_cell(value);
                let result = obj_word(rt.call(f, &[cell.borrow().addr() as u64]).unwrap());
                assert_eq!(result.borrow().addr(), value_addr);
                assert_eq!(cell.borrow().cell_value_addr(), if take { 0 } else { value_addr });
                assert_eq!(result.borrow().ref_count(), if take { 1 } else { 2 });
                if take {
                    let put = crate::prims::sys::ref_put::<TestHost>();
                    (put.imp)(&mut rt, &[0, 0, cell.borrow().addr() as u64, bx(41) as u64, 0]).unwrap();
                    assert_eq!(cell.borrow().cell_value_addr(), bx(41) as usize);
                }
                drop((result, cell));
            }
        }
    }

    #[test]
    fn inlined_ref_take_checks_shared_ref_write() {
        let mk_take_fn = |rt: &mut Rt<TestHost>| {
            let take = crate::prims::sys::ref_take::<TestHost>();
            rt.prim("ST.Prim.Ref.take", take.imp, Own::Typed(take.sig));
            let g = named(rt, "ST.Prim.Ref.take");
            rt.fns[g as usize].head = Some(DeclHead::new(
                rt.fns[g as usize].name(),
                (0..4).map(|x| Param { x, borrow: true, ty: if x == 2 { Ty::Object } else { Ty::Erased } }).collect(),
                Ty::Object,
                None,
            ).into());
            let f = ir(rt, "take_reference", 1, vec![], vec![]);
            let code = Code {
                params: vec![0],
                nvars: 2,
                jps: vec![],
                body: Block {
                    instrs: vec![Instr::VDecl(1, Ty::Object, Expr::Fap(g, vec![Arg::Erased, Arg::Erased, Arg::Var(0), Arg::Erased]))],
                    term: Box::new(Term::Ret(Arg::Var(1))),
                },
            };
            let p = Box::leak(Box::new(flatten(f, code, &|g| rt.builtin(g))));
            assert!(matches!(p.ops[0], Op::RefRead { take: true, .. }));
            rt.fns[f as usize].code = Some(p);
            rt.entry[f as usize] = Entry::Ir(p);
            f
        };

        let value = Obj::string("shared cell value");
        let value_addr = value.borrow().addr();
        let cell = Obj::new_cell(value);
        cell.mark_mt();
        let mut cells = rustc_hash::FxHashSet::default();
        cells.insert(cell.borrow().addr());
        let state = SharedRefState::new(cells, 0);

        let mut reader_rt = Rt::new(TestHost);
        let reader_f = mk_take_fn(&mut reader_rt);
        reader_rt.set_shared_refs(std::sync::Arc::clone(&state), SharedRefRole::Reader);
        let reader_job = state.begin_job().unwrap();
        assert!(reader_rt.call(reader_f, &[cell.borrow().addr() as u64]).is_err());
        assert_eq!(cell.borrow().cell_value_addr(), value_addr);
        reader_job.finish(false);
        reader_rt.clear_shared_refs();

        let mut owner_cells = rustc_hash::FxHashSet::default();
        owner_cells.insert(cell.borrow().addr());
        let state = SharedRefState::new(owner_cells, 0);
        let mut owner = Rt::new(TestHost);
        let owner_f = mk_take_fn(&mut owner);
        owner.set_shared_refs(std::sync::Arc::clone(&state), SharedRefRole::Owner);
        let (ready_tx, ready_rx) = std::sync::mpsc::channel();
        let (release_tx, release_rx) = std::sync::mpsc::channel();
        let reader_state = std::sync::Arc::clone(&state);
        let reader = std::thread::spawn(move || {
            let job = reader_state.begin_job().unwrap();
            ready_tx.send(()).unwrap();
            release_rx.recv().unwrap();
            assert!(!reader_state.interrupted());
            assert!(reader_state.begin_job().is_none());
            job.finish(true);
        });
        ready_rx.recv().unwrap();
        let release_state = std::sync::Arc::clone(&state);
        let releaser = std::thread::spawn(move || {
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
            while !release_state.paused() && std::time::Instant::now() < deadline {
                std::thread::yield_now();
            }
            let paused = release_state.paused();
            release_tx.send(()).unwrap();
            paused
        });
        let taken = obj_word(owner.call(owner_f, &[cell.borrow().addr() as u64]).unwrap());
        assert!(releaser.join().unwrap(), "inlined ref take did not pause reader before writing");
        reader.join().unwrap();
        assert!(state.quiesced());
        assert_eq!(taken.borrow().addr(), value_addr);
        assert_eq!(cell.borrow().cell_value_addr(), 0);
        let put = crate::prims::sys::ref_put::<TestHost>();
        (put.imp)(&mut owner, &[0, 0, cell.borrow().addr() as u64, bx(41) as u64, 0]).unwrap();
        owner.clear_shared_refs();
        drop((taken, cell));
    }

    #[test]
    fn reference_equality_uses_cell_identity() {
        let mut rt = Rt::new(TestHost);
        let left = Obj::new_cell(Obj::scalar(1));
        let right = Obj::new_cell(Obj::scalar(1));
        let equal = crate::prims::sys::ref_ptr_eq::<TestHost>().imp;
        let left = left.borrow().addr() as u64;
        let right = right.borrow().addr() as u64;
        assert_eq!(equal(&mut rt, &[0, 0, left, left, 0]).unwrap(), 1);
        assert_eq!(equal(&mut rt, &[0, 0, left, right, 0]).unwrap(), 0);
    }

    #[test]
    fn ref_swap_inline_and_nat_bitwise_builtins() {
        let mut rt = Rt::new(TestHost);
        let swap = crate::prims::sys::ref_swap::<TestHost>();
        rt.prim("ST.Prim.Ref.swap", swap.imp, Own::Typed(swap.sig));
        let swap_id = named(&mut rt, "ST.Prim.Ref.swap");
        rt.fns[swap_id as usize].head = Some(DeclHead::new(
            rt.fns[swap_id as usize].name(),
            (0..5).map(|x| Param {
                x,
                borrow: x != 3,
                ty: if matches!(x, 2 | 3) { Ty::Object } else { Ty::Erased },
            }).collect(),
            Ty::Object,
            None,
        ).into());
        let f = ir(&mut rt, "swap_reference", 2, vec![], vec![]);
        rt.fns[f as usize].head.as_mut().unwrap().params[0].borrow = true;
        rt.fns[f as usize].head.as_mut().unwrap().params[0].ty = Ty::Object;
        rt.fns[f as usize].head.as_mut().unwrap().params[1].borrow = false;
        rt.fns[f as usize].head.as_mut().unwrap().params[1].ty = Ty::Object;
        rt.fns[f as usize].head.as_mut().unwrap().ret = Ty::Object;
        let code = Code {
            params: vec![0, 1],
            nvars: 3,
            jps: vec![],
            body: Block {
                instrs: vec![Instr::VDecl(
                    2,
                    Ty::Object,
                    Expr::Fap(swap_id, vec![Arg::Erased, Arg::Erased, Arg::Var(0), Arg::Var(1), Arg::Erased]),
                )],
                term: Box::new(Term::Ret(Arg::Var(2))),
            },
        };
        let p = Box::leak(Box::new(flatten(f, code, &|g| rt.builtin(g))));
        assert!(matches!(p.ops[0], Op::RefWrite { swap: true, .. }));
        rt.fns[f as usize].code = Some(p);
        rt.entry[f as usize] = Entry::Ir(p);

        let old = Obj::string("old");
        let next = Obj::string("new");
        let (old_addr, next_addr) = (old.borrow().addr(), next.borrow().addr());
        let cell = Obj::new_cell_in(REF, old.clone(), Obj::scalar(0), 0);
        let got = rt.call_objs(f, vec![cell.clone(), next.clone()]).unwrap();
        assert_eq!(got.borrow().addr(), old_addr);
        assert_eq!(cell.borrow().cell_value_addr(), next_addr);
        drop(got);
        drop(cell);
        assert!(old.borrow().is_sole_reference() && next.borrow().is_sole_reference());
        drop((old, next));

        // Verify scalar Nat bitwise/shiftRight builtins in eval_bi.
        assert_eq!(eval_bi(Bi::NatLand, [bx(0b1101) as u64, bx(0b1011) as u64]), Some(bx(0b1001) as u64));
        assert_eq!(eval_bi(Bi::NatLor, [bx(0b1100) as u64, bx(0b0011) as u64]), Some(bx(0b1111) as u64));
        assert_eq!(eval_bi(Bi::NatXor, [bx(0b1101) as u64, bx(0b1011) as u64]), Some(bx(0b0110) as u64));
        assert_eq!(eval_bi(Bi::NatShr, [bx(0b10110) as u64, bx(2) as u64]), Some(bx(0b101) as u64));
        assert_eq!(eval_bi(Bi::NatShr, [bx(12345) as u64, bx(64) as u64]), Some(bx(0) as u64));
    }


    #[test]
    fn reference_writes_retain_escaped_values_and_propagate_retention_errors() {
        struct Retaining { calls: usize, fail: bool }
        impl Host for Retaining {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
            fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
            fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
            fn cell_context(_: &Rt<Self>) -> &usize { &7 }
            fn retain_cell_value(rt: &mut Rt<Self>, _target: usize, value: Ref<'_>, _previous: usize) -> R<Obj> {
                rt.host.calls += 1;
                if rt.host.fail { return trap("retaining escaped value"); }
                Ok(value.to_owned())
            }
        }
        for trace in [false, true] {
            for (context, persistent) in [(7, false), (ESCAPED_CONTEXT, false), (7, true)] {
                let escaped = context == ESCAPED_CONTEXT || persistent;
                for fail in [false, true] {
                    let mut rt = Rt::new(Retaining { calls: 0, fail });
                    rt.trace = trace;
                    let put = crate::prims::sys::ref_put::<Retaining>();
                    rt.prim("ST.Prim.Ref.put", put.imp, Own::Typed(put.sig));
                    let put = named(&mut rt, "ST.Prim.Ref.put");
                    rt.fns[put as usize].head = Some(DeclHead::new(rt.fns[put as usize].name(), (0..5).map(|x| Param { x, borrow: x != 3,
                            ty: if matches!(x, 2 | 3) { Ty::Object } else { Ty::Erased } }).collect(), Ty::Object, None).into());
                    let f = ir(&mut rt, "write_reference", 2, vec![], vec![]);
                    rt.fns[f as usize].head.as_mut().unwrap().params[1].borrow = false;
                    rt.fns[f as usize].head.as_mut().unwrap().params[1].ty = Ty::Object;
                    let code = Code { params: vec![0, 1], nvars: 3, jps: vec![], body: Block {
                        instrs: vec![Instr::VDecl(2, Ty::Object, Expr::Fap(put,
                            vec![Arg::Erased, Arg::Erased, Arg::Var(0), Arg::Var(1), Arg::Erased]))],
                        term: Box::new(Term::Ret(Arg::Var(2))),
                    }};
                    let p = Box::leak(Box::new(flatten(f, code, &|g| rt.builtin(g))));
                    assert!(matches!(p.ops[0], Op::RefWrite { .. }));
                    rt.fns[f as usize].code = Some(p);
                    rt.entry[f as usize] = Entry::Ir(p);
                    let (old, value) = (Obj::string("old"), Obj::string("new"));
                    let (old_addr, value_addr) = (old.borrow().addr(), value.borrow().addr());
                    let cell = Obj::new_cell_in(REF, old.clone(), Obj::scalar(0), context);
                    if persistent {
                        cell.borrow().header().unwrap().rc.store(0, std::sync::atomic::Ordering::Relaxed);
                        if !fail {
                            old.mark_mt();
                            drop(cell.borrow().read_ref_cell(true));
                        }
                    }
                    let result = rt.call(f, &[cell.borrow().addr() as u64, value.clone().into_raw() as u64]);
                    assert_eq!(result.is_err(), escaped && fail);
                    if let Ok(result) = result { assert_eq!(result, bx(0) as u64); }
                    assert_eq!(rt.host.calls, usize::from(escaped));
                    assert_eq!(cell.borrow().cell_value_addr(), if escaped && fail { old_addr } else { value_addr });
                    assert_eq!(cell.borrow().cell_context(), if escaped && !persistent { ESCAPED_CONTEXT } else { context });
                    if persistent { cell.borrow().header().unwrap().rc.store(1, std::sync::atomic::Ordering::Relaxed); }
                    drop(cell);
                    assert!(old.borrow().is_sole_reference() && value.borrow().is_sole_reference());
                    drop((old, value));
                    assert!(rt.frames.is_empty());
                    assert_eq!(rt.stack.top, 0);
                }
            }
        }
    }

    #[test]
    fn literal_returns_preserve_values_and_caller_continuations() {
        for trace in [false, true] {
            for through_join in [false, true] {
                for case in 0..3 {
                    let (ty, literal, value) = match case {
                        0 => (Ty::U64, Lit::number(u64::MAX), u64::MAX),
                        1 => (Ty::Object, Lit::number(7), bx(7) as u64),
                        _ => {
                            let s = Lit::string("literal");
                            (Ty::Object, s, s.object().addr() as u64)
                        }
                    };
                    let mut rt = Rt::new(TestHost);
                    rt.trace = trace;
                    let leaf = ir(&mut rt, "literal_return", 1, vec![], vec![]);
                    let code = Code { params: vec![0], nvars: 3,
                        body: Block { instrs: vec![Instr::VDecl(1, ty.clone(), Expr::Lit(literal))],
                            term: Box::new(if through_join { Term::Jmp(0, vec![Arg::Var(1)]) }
                                else { Term::Ret(Arg::Var(1)) }) },
                        jps: vec![JoinPoint { params: vec![Param { x: 2, borrow: false, ty: ty.clone() }],
                            body: Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(2))) } }] };
                    let p = Box::leak(Box::new(flatten(leaf, code, &|_| None)));
                    assert_eq!(p.ops.len(), 1);
                    assert!(matches!(p.ops[0], Op::ValRet { v } if v == value));
                    rt.fns[leaf as usize].code = Some(p);
                    rt.entry[leaf as usize] = Entry::Ir(p);
                    let caller = ir(&mut rt, "literal_caller", 1, vec![
                        Op::Fap { x: 1, f: leaf, a: 0, n: 1 }, Op::Ret { y: 1 }], vec![0]);
                    for f in [leaf, caller] { rt.fns[f as usize].head.as_mut().unwrap().ret = ty.clone(); }
                    for f in [leaf, caller] {
                        assert_eq!(rt.call_borrowing(f, &[0]).unwrap(), value);
                        assert!(rt.frames.is_empty());
                        assert_eq!(rt.stack.top, 0);
                    }
                }
            }
        }
    }

    #[test]
    fn constructor_returns_preserve_owned_fields_and_nested_return_frames() {
        for fields in [1u32, 2, 3, 8, 9, 12] {
            for fused in [false, true] {
                for nested in [false, true] {
                    for through_join in [false, true] {
                        let mut rt = Rt::new(TestHost);
                        let leaf = ir(&mut rt, "constructor_return", 1, vec![Op::Inc { x: 0, n: fields as u16 },
                            Op::Ctor { x: 1, cidx: 7, size: fields as u8, scalar: 0, a: 0 }, Op::Ret { y: 1 }], vec![0; fields as usize]);
                        if fused {
                            let code = Code { params: vec![0], nvars: 3,
                                body: Block { instrs: vec![Instr::Inc(0, fields, false),
                                    Instr::VDecl(1, Ty::Object, Expr::Ctor(CtorInfo { cidx: 7,
                                        size: fields, usize: 0, ssize: 0 }, vec![Arg::Var(0); fields as usize]))],
                                    term: Box::new(if through_join { Term::Jmp(0, vec![Arg::Var(1)]) }
                                        else { Term::Ret(Arg::Var(1)) }) },
                                jps: vec![JoinPoint { params: vec![Param { x: 2, borrow: false, ty: Ty::Object }],
                                    body: Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(2))) } }] };
                            let p = Box::leak(Box::new(flatten(leaf, code, &|_| None)));
                            assert_eq!(p.ops.len(), 2);
                            assert!(matches!(p.ops[1], Op::CtorRet { cidx: 7, size, .. } if size as u32 == fields as u32) || matches!(p.ops[1], Op::CtorRet1 { cidx: 7, .. } if fields == 1) || matches!(p.ops[1], Op::CtorRet2 { cidx: 7, .. } if fields == 2));
                            rt.fns[leaf as usize].code = Some(p);
                            rt.entry[leaf as usize] = Entry::Ir(p);
                        }
                        let caller = ir(&mut rt, "constructor_caller", 1, vec![
                            Op::Fap { x: 1, f: leaf, a: 0, n: 1 }, Op::Ret { y: 1 }], vec![0]);
                        for f in [leaf, caller] {
                            let head = rt.fns[f as usize].head.as_mut().unwrap();
                            head.ret = Ty::Object; head.params[0].ty = Ty::Object;
                        }
                        let input = Obj::string("shared child");
                        let result = obj_word(rt.call_borrowing(if nested { caller } else { leaf }, &[input.borrow().addr() as u64]).unwrap());
                        assert_eq!(result.borrow().tag(), 7);
                        for i in 0..fields as usize { assert!(result.borrow().field(i).same(input.borrow())); }
                        assert_eq!(input.borrow().ref_count(), fields as i32 + 1);
                        assert!(rt.frames.is_empty());
                        assert_eq!(rt.stack.top, 0);
                        drop(result);
                        assert_eq!(input.borrow().ref_count(), 1);
                        drop(input);
                    }
                }
            }
        }
    }

    #[test]
    fn primitive_tail_returns_preserve_ownership_and_caller_continuations() {
        fn identity(_: &mut Rt<TestHost>, a: &[u64]) -> R<u64> { Ok(a[0]) }
        for trace in [false, true] {
            for nested in [false, true] {
                let mut rt = Rt::new(TestHost);
                rt.trace = trace;
                let native = ir(&mut rt, "tail_identity", 1, vec![Op::Ret { y: 0 }], vec![]);
                rt.fns[native as usize].kind = Kind::prim(identity, Own::Decl);
                rt.entry[native as usize] = Entry::Slow;
                let tail = ir(&mut rt, "primitive_tail", 1, vec![
                    Op::Tail { f: native, a: 0, n: 1 }, Op::Unreachable], vec![0]);
                let caller = ir(&mut rt, "primitive_tail_caller", 1, vec![
                    Op::Fap { x: 1, f: tail, a: 0, n: 1 }, Op::Ret { y: 1 }], vec![0]);
                for f in [native, tail, caller] {
                    let head = rt.fns[f as usize].head.as_mut().unwrap();
                    head.ret = Ty::Object;
                    head.params[0].ty = Ty::Object;
                    head.params[0].borrow = false;
                }
                for _ in 0..2 {
                    let input = Obj::string("tail result");
                    let result = obj_word(rt.call_borrowing(if nested { caller } else { tail }, &[input.borrow().addr() as u64]).unwrap());
                    assert!(result.borrow().same(input.borrow()));
                    assert_eq!(input.borrow().ref_count(), 2);
                    drop((result, input));
                    assert!(rt.frames.is_empty());
                    assert_eq!(rt.stack.top, 0);
                }
            }
        }
    }

    #[test]
    fn resolution_hashes_match_printed_prefixes_and_preserve_override_precedence() {
        use crate::name::{mk_num, mk_str};
        fn outer(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { Ok(1) }
        fn inner(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { Ok(2) }
        fn exact(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { Ok(3) }
        let mut rt = Rt::new(TestHost);
        rt.over("λ.17.with.dots", exact, Own::Borrow);
        rt.over_specialized("Map.contains", outer, Own::Borrow);
        rt.over_specialized("Map.contains._at_.Env.realizeValue", inner, Own::Borrow);
        rt.over("Map.contains._at_.Env.realizeValue.spec_0", exact, Own::Borrow);
        let (of, anonymous) = (Obj::<crate::views::Name>::of_str, Obj::<crate::views::Name>::anonymous_impl);
        let numeric = mk_str(mk_num(mk_str(anonymous(), "λ"), 17), "with.dots");
        for (n, expected) in [
            (numeric, Some(3)),
            (of("λ.17.with.dots"), Some(3)),
            (of("Map.contains._at_.Other.spec_0"), Some(1)),
            (of("Map.contains._at_.Env.realizeValue.spec_0._redArg"), Some(2)),
            (of("Map.contains._at_.Env.realizeValue.spec_0"), Some(3)),
            (of("Map.contains.spec_0._at_.Other.spec_1"), Some(1)),
            (mk_str(anonymous(), ""), None),
            (mk_str(mk_str(anonymous(), ""), "tail"), None),
            (anonymous(), None),
        ] {
            let mut prefixes = smallvec::SmallVec::new();
            let h = text_hashes(n.borrow(), &mut prefixes);
            for &(prefix, hash) in &prefixes {
                let mut bytes = Vec::new();
                rev_text(prefix, |b| bytes.push(b));
                assert_eq!(hash, hash_bytes(bytes.into_iter().rev()));
            }
            let selected = rt.override_of(n.borrow(), h, &prefixes).map(|(f, _)| f(&mut rt, &[]).unwrap());
            assert_eq!(selected, expected);
        }
    }

    #[test]
    fn a_restored_prefix_directory_finds_its_names_while_the_rest_of_the_imports_load() {
        use crate::views::Name;
        // The state a prefix restore leaves: the directory's functions installed and its name index set, the imports
        // not finished, more declarations still to register.
        let names = ["Prefix.first", "Prefix.second"].map(|s| Obj::<Name>::of_str(s).persist());
        let mut rt = Rt::new(TestHost);
        rt.install_imports(names.iter().map(|&n| Fun::new(n, None, Kind::Ir, false)).collect());
        rt.imported_names = crate::load::FunctionIndex::new_prefix(&rt.fns, names.len());
        assert_eq!(rt.find_name(names[1]), Some(1));
        let third = Obj::<Name>::of_str("Prefix.third").persist();
        let id = rt.fun_id_of(third);
        assert_eq!(id, 2);
        assert_eq!(rt.find_name(names[0]), Some(0));
        rt.fns.finish_imports();
        assert_eq!(rt.find_name(names[1]), Some(1));
        assert_eq!(rt.find_name(third), Some(2));
    }

    #[test]
    fn colliding_image_names_keep_distinct_ids_after_linking_dynamic_functions() {
        use crate::views::Name;
        let a = Obj::<Name>::of_str("Cache.first").persist();
        let mut b = Obj::<Name>::of_str("Cache.second").erase();
        b.set_scalar_field(2, 0, crate::name::hash(a));
        let b = b.downcast::<Name>().unwrap().persist();
        let mut rt = Rt::new(TestHost);
        let first = rt.fun_id_of(a);
        let second = rt.fun_id_of(b);
        assert_ne!(first, second);
        let mut linked = Rt::new(TestHost);
        for name in [a, b] { linked.install_head(name, None, Kind::Ir, false); }
        linked.fns.finish_imports();
        let imported = &linked.fns[first as usize] as *const _;
        linked.imported_names = crate::load::FunctionIndex::new_prefix(&linked.fns, linked.fns.len());
        assert_eq!(linked.fun_id_of(a), first);
        assert_eq!(linked.fun_id_of(b), second);
        let c = Obj::<Name>::of_str("Cache.third").persist();
        assert_eq!(linked.fun_id_of(c), 2);
        assert_eq!(linked.find_name(c), Some(2));
        assert!(std::ptr::eq(imported, &linked.fns[first as usize]));
        assert!(linked.fns[2].name().same(c));
    }

    #[test]
    fn initialized_local_references_join_the_reader_gate() {
        let cell = Obj::new_cell(Obj::scalar(7));
        let root = Obj::ctor(0, [cell.clone()], 0);
        root.mark_mt();
        let mut owner = Rt::new(TestHost);
        let state = SharedRefState::new(rustc_hash::FxHashSet::default(), 0);
        let local = LocalDecls { initialized_roots: vec![root], ..LocalDecls::default() };
        assert!(owner.register_local_initialized(&local).is_err());
        owner.set_shared_refs(std::sync::Arc::clone(&state), SharedRefRole::Owner);
        owner.register_local_initialized(&local).unwrap();
        assert!(state.contains(cell.borrow().addr()));
        owner.register_local_initialized(&local).unwrap();
        owner.check_shared_ref_write(cell.borrow()).unwrap();
        assert!(state.paused() && state.quiesced());
        assert!(state.begin_job().is_none());
        owner.prepare_shared_refs().unwrap();
        state.begin_job().unwrap().finish(true);
    }

    #[test]
    fn a_local_initialized_cell_quiesces_an_active_reader_before_owner_write() {
        let cell = Obj::new_cell(Obj::scalar(7));
        let root = Obj::ctor(0, [cell.clone()], 0);
        root.mark_mt();
        let mut owner = Rt::new(TestHost);
        let state = SharedRefState::new(rustc_hash::FxHashSet::default(), 0);
        owner.set_shared_refs(std::sync::Arc::clone(&state), SharedRefRole::Owner);
        owner.register_local_initialized(&LocalDecls {
            initialized_roots: vec![root], ..LocalDecls::default()
        }).unwrap();
        let (started, ready) = std::sync::mpsc::channel();
        let (release, proceed) = std::sync::mpsc::channel();
        let reader_state = std::sync::Arc::clone(&state);
        let reader = std::thread::spawn(move || {
            let job = reader_state.begin_job().expect("reader starts");
            started.send(()).unwrap();
            proceed.recv().unwrap();
            assert!(reader_state.paused());
            assert!(!reader_state.interrupted());
            assert!(reader_state.begin_job().is_none());
            job.finish(true);
        });
        ready.recv().unwrap();
        let release_state = std::sync::Arc::clone(&state);
        let releaser = std::thread::spawn(move || {
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(2);
            while !release_state.paused() && std::time::Instant::now() < deadline {
                std::thread::yield_now();
            }
            let paused = release_state.paused();
            release.send(()).unwrap();
            paused
        });
        owner.check_shared_ref_write(cell.borrow()).unwrap();
        assert!(releaser.join().unwrap(), "the owner did not pause the reader before the write");
        reader.join().unwrap();
        assert!(state.quiesced());
    }

    #[test]
    fn owner_writes_are_validated_together_before_admission_resumes() {
        let a = Obj::new_cell(Obj::scalar(1));
        let b = Obj::new_cell(Obj::scalar(2));
        let nested = Obj::new_cell(Obj::scalar(3));
        a.mark_mt();
        b.mark_mt();
        let mut rt = Rt::new(TestHost);
        let cells = rt.inspect_initialized_roots(&[a.clone(), b.clone()]).unwrap();
        let state = SharedRefState::new(cells, 0);
        rt.set_shared_refs(state.clone(), SharedRefRole::Owner);
        crate::prims::sys::swap_ref(&mut rt, a.borrow(), Obj::scalar(4)).unwrap();
        crate::prims::sys::swap_ref(&mut rt, b.borrow(), nested.clone()).unwrap();
        assert!(state.begin_job().is_none());
        rt.prepare_shared_refs().unwrap();
        assert!(state.contains(nested.borrow().addr()));
        state.begin_job().unwrap().finish(true);
        crate::prims::sys::swap_ref(&mut rt, nested.borrow(), Obj::new_thunk_in(Obj::scalar(0), 0)).unwrap();
        assert!(rt.prepare_shared_refs().is_err());
        assert!(state.retired());
        assert!(state.begin_job().is_none());
        rt.clear_shared_refs();
    }

    #[test]
    fn a_forced_initializer_thunk_exposes_its_nested_references() {
        let cell = Obj::new_cell(Obj::scalar(7));
        let root = crate::prims::sys::pure_thunk(cell.clone());
        root.mark_mt();
        let rt = Rt::new(TestHost);
        let cells = rt.inspect_initialized_roots(&[root]).unwrap();
        assert!(cells.contains(&cell.borrow().addr()));
        let lazy = Obj::new_thunk_in(Obj::scalar(0), 0);
        assert!(matches!(rt.inspect_initialized_roots(&[lazy]), Err((_, ObjKind::Thunk))));
    }

    #[test]
    fn an_initialized_thunk_keeps_its_closure_until_owner_publication() {
        let cell = Obj::new_cell(Obj::scalar(7));
        let mut rt = Rt::new(TestHost);
        let id = ir(&mut rt, "return_thunk_cell", 2, vec![Op::Ret { y: 0 }], vec![]);
        let head = rt.fns[id as usize].head.as_mut().unwrap();
        head.ret = Ty::Object;
        head.params[0].ty = Ty::Object;
        head.params[0].borrow = false;
        head.params[1].ty = Ty::Object;
        let f = Obj::closure_of(id, 2, vec![cell.clone()]);
        let thunk = Obj::new_thunk_in(f, 0);
        thunk.mark_mt();
        let cells = rt.inspect_initialized_roots(std::slice::from_ref(&thunk)).unwrap();
        assert!(cells.contains(&cell.borrow().addr()));
        let state = SharedRefState::new(cells, 0);
        rt.set_shared_refs(state.clone(), SharedRefRole::Reader);
        for _ in 0..2 {
            let job = state.begin_job().unwrap();
            let local = crate::prims::sys::thunk_force(&mut rt, thunk.borrow()).unwrap();
            assert!(local.borrow().same(cell.borrow()));
            assert!(thunk.borrow().thunk_value_ref().is_none());
            job.finish(true);
        }
        // An unrelated job can retire the pool while a primitive is
        // running. Its sibling must still be able to read the graph.
        let running = state.begin_job().unwrap();
        let other = state.begin_job().unwrap();
        other.interrupt("interrupted test reader");
        other.finish(false);
        assert!(state.begin_job().is_none());
        let local = crate::prims::sys::thunk_force(&mut rt, thunk.borrow()).unwrap();
        assert!(local.borrow().same(cell.borrow()));
        assert!(thunk.borrow().thunk_value_ref().is_none());
        assert!(rt.check_shared_ref_write(cell.borrow()).is_err());
        running.finish(false);
        rt.clear_shared_refs();
        rt.set_shared_refs(state.clone(), SharedRefRole::Owner);
        let published = crate::prims::sys::thunk_force(&mut rt, thunk.borrow()).unwrap();
        assert!(published.borrow().same(cell.borrow()));
        assert!(thunk.borrow().thunk_value_ref().unwrap().same(cell.borrow()));
        assert!(state.quiesced());
        rt.clear_shared_refs();
    }

    #[test]
    fn retiring_a_reader_waits_for_all_readers() {
        let state = SharedRefState::new(rustc_hash::FxHashSet::default(), 0);
        let first = state.begin_job().unwrap();
        let second = state.begin_job().unwrap();
        first.finish(false);
        assert!(state.retired());
        assert!(!state.quiesced());
        assert!(state.begin_job().is_none());
        second.finish(true);
        assert!(state.quiesced());
        state.retire_and_wait();
    }

    #[test]
    fn an_unwound_reader_job_releases_the_owner_gate() {
        let state = SharedRefState::new(rustc_hash::FxHashSet::default(), 0);
        let reader = std::sync::Arc::clone(&state);
        let thread = std::thread::spawn(move || {
            let _job = reader.begin_job().expect("reader starts");
            panic!("reader job failed");
        });
        assert!(thread.join().is_err());
        state.retire_and_wait();
        assert!(state.retired() && state.quiesced());
    }

    #[test]
    fn shared_import_base_keeps_runtime_changes_local() {
        let mut owner = Rt::new(TestHost);
        let name = Obj::<crate::views::Name>::of_str("Shared.import").persist();
        owner.install_head(name, None, Kind::Ir, false);
        owner.fns.finish_imports();
        let imported = &owner.fns[0] as *const _ as usize;
        let shared = owner.shared_functions();
        let copied = std::thread::spawn(move || {
            let mut worker = Rt::new(TestHost);
            let worker_name = Obj::<crate::views::Name>::of_str("Shared.import").persist();
            worker.install_head(worker_name, None, Kind::Ir, false);
            worker.fns.finish_imports();
            worker.install_shared_functions(shared);
            let base = &worker.fns[0] as *const _ as usize;
            worker.fns[0].kind = Kind::Missing;
            assert!(matches!(worker.fns[0].kind, Kind::Missing));
            base
        }).join().unwrap();
        assert_eq!(imported, copied);
        assert!(matches!(owner.fns[0].kind, Kind::Ir));
    }

    // `Decl.extern name params type entries`, no parameters, an object result, no extern entries.
    fn extern_decl(name: &str) -> Obj<crate::views::IrDecl> {
        Obj::ctor(1, [Obj::<crate::views::Name>::of_str(name).erase(), Obj::array(std::iter::empty()), Obj::scalar(7), Obj::scalar(0)], 0)
            .downcast().unwrap()
    }

    #[test]
    fn shared_registries_use_one_numbering_for_functions_linked_after_import() {
        let mut owner = Rt::new(TestHost);
        owner.add_ir_decl(extern_decl("Global.imported").borrow());
        owner.fns.finish_imports();
        let intern = |rt: &mut Rt<TestHost>, s| rt.fun_id_of(Obj::<crate::views::Name>::of_str(s).borrow());
        let missing = intern(&mut owner, "Global.referenced");
        let mut worker = Rt::new(TestHost);
        worker.install_shared_imports(owner.shared_imports());
        let first = intern(&mut worker, "Worker.first");
        let callback = intern(&mut owner, "Local.callback");
        assert_ne!(first, callback);
        assert_ne!(first, missing);
        owner.add_ir_decl(extern_decl("Local.callback").borrow());
        let local = owner.local_decls();
        let numbers = worker.install_local_decls(&local);
        assert_eq!(numbers[&callback], callback);
        assert_eq!(worker.name_of(callback), "Local.callback");
        assert_eq!(intern(&mut worker, "Global.referenced"), missing);
        assert_eq!(intern(&mut owner, "Worker.first"), first);
        let mut later = Rt::new(TestHost);
        later.install_shared_imports(owner.shared_imports());
        assert_eq!(intern(&mut later, "Local.callback"), callback);
        assert_eq!(intern(&mut later, "Worker.first"), first);
    }

    #[test]
    fn initialized_artifact_values_follow_their_declarations() {
        let mut owner = Rt::new(TestHost);
        owner.fns.finish_imports();
        let mut reader = Rt::new(TestHost);
        reader.install_shared_imports(owner.shared_imports());
        owner.add_ir_decl(extern_decl("Imported.cell").borrow());
        owner.add_ir_decl(extern_decl("Imported.init").borrow());
        let cell = owner.find_str("Imported.cell").unwrap();
        let init = owner.find_str("Imported.init").unwrap();
        owner.inits.insert(cell, init);
        owner.entry[cell as usize] = Entry::Const(bx(37) as u64);
        let decls = owner.local_decls();
        reader.install_local_decls(&decls);
        assert_eq!(reader.inits[&cell], init);
        assert_eq!(reader.constant(cell).unwrap(), bx(37) as u64);
    }

    /// Another runtime over the same imports installs a runtime's own declarations and its replacement of an imported
    /// one by name, under its own IDs; a name only referenced is refused.
    #[test]
    fn local_decls_install_by_name_in_another_runtime() {
        let source = |rt: &Rt<TestHost>, f: u32| rt.fns[f as usize].head.as_ref().unwrap().source().unwrap().addr();
        let mut owner = Rt::new(TestHost);
        owner.add_ir_decl(extern_decl("Local.imported").borrow());
        owner.fns.finish_imports();
        let replacement = extern_decl("Local.imported");
        owner.replace_ir_decl(replacement.borrow());
        let local = extern_decl("Local.f");
        owner.add_ir_decl(local.borrow());
        let referenced = owner.fun_id_of(Obj::<crate::views::Name>::of_str("Local.referenced").borrow());
        let decls = owner.local_decls();
        let (imported, f) = (owner.find_name(Obj::<crate::views::Name>::of_str("Local.imported").borrow()).unwrap(), owner.find_name(Obj::<crate::views::Name>::of_str("Local.f").borrow()).unwrap());
        // The owner replaces its declaration after the snapshot: the packet keeps the one it took alive.
        owner.replace_ir_decl(extern_decl("Local.f").borrow());
        assert!(local.borrow().ref_count() < 0, "the packet's declaration is shared between threads");

        let mut worker = Rt::new(TestHost);
        worker.add_ir_decl(extern_decl("Local.imported").borrow());
        worker.fns.finish_imports();
        worker.fun_id_of(Obj::<crate::views::Name>::of_str("Worker.first").borrow());
        let ids = worker.install_local_decls(&decls);
        assert_eq!(ids[&imported], imported);
        assert_eq!(source(&worker, imported), replacement.borrow().addr());
        assert_eq!(ids[&f], worker.find_name(Obj::<crate::views::Name>::of_str("Local.f").borrow()).unwrap());
        assert_ne!(ids[&f], f, "the worker's own name took the next ID first");
        assert_eq!(source(&worker, ids[&f]), local.borrow().addr());
        assert_eq!(decls.refused().iter().map(|&(id, _)| id).collect::<Vec<_>>(), [referenced]);
        assert!(!ids.contains_key(&referenced));
    }

    #[test]
    fn shared_imports_index_cold_directory_and_exclude_runtime_declarations() {
        let mut owner = Rt::new(TestHost);
        let imported = Obj::<crate::views::Name>::of_str("Shared.imported").persist();
        owner.install_head(imported, None, Kind::Ir, false);
        owner.fns.finish_imports();
        owner.by_name.insert(NameKey::of(imported), 0);
        let local = Obj::<crate::views::Name>::of_str("Shared.local").persist();
        owner.install_head(local, None, Kind::Ir, false);
        owner.by_name.insert(NameKey::of(local), 1);
        owner.inits.insert(0, 1);
        owner.reduced_original.insert(1, 0);
        let shared = owner.shared_imports();
        let mut worker = Rt::new(TestHost);
        worker.install_shared_imports(shared);
        assert_eq!(worker.find_name(imported), Some(0));
        assert_eq!(worker.find_name(local), None);
        assert!(worker.inits.is_empty());
        assert!(worker.init_order.is_empty());
        assert!(worker.reduced_original.is_empty());
    }

    #[test]
    fn specialization_overrides_can_target_one_owner() {
        fn native(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { Ok(0) }
        let mut rt = Rt::new(TestHost);
        rt.over("Map.contains", native, Own::Borrow);
        rt.over_specialized("Map.contains._at_.Env.realizeValue", native, Own::Borrow);
        for name in ["Map.contains", "Map.contains._at_.Env.realizeValue.spec_0",
            "Map.contains._at_.Env.realizeValue.spec_0._redArg",
            "Map.contains._at_.Env.realizeValue._at_.Meta.funInfo.spec_1.spec_2"] {
            let n = Obj::<crate::views::Name>::of_str(name);
            let mut prefixes = smallvec::SmallVec::new();
            let h = text_hashes(n.borrow(), &mut prefixes);
            assert!(rt.override_of(n.borrow(), h, &prefixes).is_some(), "{name}");
        }
        let n = Obj::<crate::views::Name>::of_str("Map.contains._at_.Meta.dependsOn.spec_0");
        let mut prefixes = smallvec::SmallVec::new();
        let h = text_hashes(n.borrow(), &mut prefixes);
        assert!(rt.override_of(n.borrow(), h, &prefixes).is_none());
    }

    #[test]
    fn native_fallback_runs_the_original_reduced_body_with_its_ownership() {
        fn fallback(rt: &mut Rt<TestHost>, args: &[u64]) -> R<u64> { rt.fallback(args) }
        let mut rt = Rt::new(TestHost);
        let red = ir(&mut rt, "fallback._redArg", 1, vec![Op::Inc { x: 0, n: 1 }, Op::Ret { y: 0 }], vec![]);
        let full = ir(&mut rt, "fallback", 2, vec![Op::Fap { x: 0, f: red, a: 0, n: 1 }, Op::Ret { y: 0 }], vec![1]);
        let name = rt.fns[full as usize].name();
        rt.fns[red as usize].set_name(crate::name::mk_str(name.to_owned(), "_redArg").persist());
        rt.by_name.insert(NameKey::of(rt.fns[red as usize].name()), red);
        for f in [red, full] {
            let name = rt.fns[f as usize].name();
            let h = rt.fns[f as usize].head.as_mut().unwrap();
            h.set_name(name);
            h.ret = Ty::Object;
            for p in &mut h.params { p.ty = Ty::Object; p.borrow = true; }
        }
        rt.fns[full as usize].head.as_mut().unwrap().params[0].ty = Ty::Erased;
        rt.fns[full as usize].kind = Kind::prim(fallback, Own::Borrow);
        rt.entry[full as usize] = Entry::Slow;
        rt.link_reduced();
        let value = Obj::string("retained");
        for f in [full, red] {
            let args = if f == full { vec![bx(0) as u64, value.borrow().addr() as u64] } else { vec![value.borrow().addr() as u64] };
            let out = obj_word(rt.call_borrowing(f, &args).unwrap());
            assert!(out.borrow().same(value.borrow()));
            assert_eq!(value.borrow().ref_count(), 2);
            drop(out);
        }
        drop(value);
    }

    #[test]
    fn override_can_call_the_lean_export_of_an_extern() {
        fn fallback(rt: &mut Rt<TestHost>, args: &[u64]) -> R<u64> { rt.fallback(args) }
        let mut rt = Rt::new(TestHost);
        rt.over("opaque", fallback, Own::Borrow);
        let f = named(&mut rt, "opaque");
        rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name(), vec![Param { x: 0, borrow: true, ty: Ty::Object }], Ty::Object, Some(vec!["exported".into()])).into());
        let imp = ir(&mut rt, "implementation", 1, vec![Op::Ret { y: 0 }], vec![]);
        let head = rt.fns[imp as usize].head.as_mut().unwrap();
        head.params[0].ty = Ty::Object;
        head.params[0].borrow = false;
        head.ret = Ty::Object;
        rt.export(f, imp);

        let value = Obj::string("borrowed by the extern");
        let result = obj_word(rt.call_borrowing(f, &[value.borrow().addr() as u64]).unwrap());
        assert!(result.borrow().same(value.borrow()));
        assert_eq!(value.borrow().ref_count(), 2);
        drop((result, value));
    }

    #[test]
    fn borrowed_native_calls_keep_arguments_results_and_error_frames_alive() {
        fn project(rt: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            assert_eq!(rt.name_of(rt.current()), "borrowed_project");
            Ok(ref_word(a[0]).field(0).to_owned().into_raw() as u64)
        }
        fn fail(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { trap("borrowed failure") }
        fn clock() -> u64 { 0 }
        for profiled in [false, true] {
            let mut rt = Rt::new(TestHost);
            if profiled { rt.profile = Some(Profile::new(1, clock)); }
            let f = ir(&mut rt, "borrowed_project", 1, vec![], vec![]);
            let param = &mut rt.fns[f as usize].head.as_mut().unwrap().params[0];
            param.ty = Ty::Object; param.borrow = false;
            rt.fns[f as usize].kind = Kind::prim(project, Own::Borrow);
            rt.fns[f as usize].host = true;
            let child = Obj::string("child");
            let child_addr = child.borrow().addr();
            let parent = Obj::ctor(0, [child], 0);
            for _ in 0..3 {
                let out = obj_word(rt.call_borrowing(f, &[parent.borrow().addr() as u64]).unwrap());
                assert_eq!(out.borrow().addr(), child_addr);
                assert_eq!(parent.borrow().ref_count(), 1);
                assert_eq!(out.borrow().ref_count(), 2);
                drop(out);
                assert!(rt.frames.is_empty());
            }
            rt.fns[f as usize].kind = Kind::prim(fail, Own::Borrow);
            rt.entry[f as usize] = Entry::Slow;
            for _ in 0..3 {
                assert_eq!(rt.call(f, &[parent.clone().into_raw() as u64]).unwrap_err().0, "borrowed failure");
                assert_eq!(parent.borrow().ref_count(), 1);
            }
            drop(parent);
            assert!(rt.frames.is_empty());
            assert_eq!(rt.trapped_frames, [f]);
        }
    }

    #[test]
    fn failed_native_calls_release_owned_arguments_through_ir_and_abi_adapters() {
        fn fail(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { trap("native failure") }
        fn clock() -> u64 { 0 }
        for profiled in [false, true] {
            for adapter in 0..3 {
                let mut rt = Rt::new(TestHost);
                if profiled { rt.profile = Some(Profile::new(1, clock)); }
                let target = ir(&mut rt, "failed_native", 1, vec![], vec![]);
                rt.fns[target as usize].kind = Kind::prim(fail, Own::Borrow);
                rt.fns[target as usize].host = true;
                rt.entry[target as usize] = Entry::Slow;
                let param = &mut rt.fns[target as usize].head.as_mut().unwrap().params[0];
                param.ty = Ty::Object;
                param.borrow = adapter != 0;
                let callee = if adapter == 0 { target } else {
                    let f = ir(&mut rt, "owned_adapter", 1, vec![], vec![]);
                    let param = &mut rt.fns[f as usize].head.as_mut().unwrap().params[0];
                    param.ty = Ty::Object;
                    param.borrow = false;
                    rt.fns[f as usize].kind = if adapter == 1 { Kind::Alias(target) } else { Kind::Expand(target) };
                    rt.entry[f as usize] = Entry::Slow;
                    f
                };
                let caller = ir(&mut rt, "failed_ir_caller", 1, vec![
                    Op::Fap { x: 1, f: callee, a: 0, n: 1 }, Op::Ret { y: 1 },
                ], vec![0]);
                // The first call resolves the primitive; subsequent calls take its cached entry.
                for f in [callee, caller, caller] {
                    let value = Obj::string("owned argument");
                    assert_eq!(rt.call(f, &[value.clone().into_raw() as u64]).unwrap_err().0, "native failure");
                    assert_eq!(value.borrow().ref_count(), 1);
                    drop(value);
                    assert!(rt.frames.is_empty());
                    assert!(rt.trap_frames().starts_with("failed_native"));
                    assert_eq!(rt.stack.top, 0);
                }
            }
        }
    }

    #[test]
    fn owned_projection_transfers_unique_fields_and_preserves_shared_aliases() {
        for index in 0..2 {
            for count in 1..=3 {
                for shared in [false, true] {
                    for fused in [false, true] {
                        let mut rt = Rt::new(TestHost);
                        let f = ir(&mut rt, "owned_projection", 1, vec![
                            Op::ProjInc { x: 1, i: index as u16, y: 0, n: count as u16 },
                            Op::Dec { x: 0 }, Op::Ret { y: 1 },
                        ], vec![]);
                        if fused {
                            let code = Code {
                                params: vec![0], nvars: 2, jps: vec![],
                                body: Block {
                                    instrs: vec![Instr::VDecl(1, Ty::Object, Expr::Proj(index, 0)), Instr::Inc(1, count, false), Instr::Dec(0, 1, false)],
                                    term: Box::new(Term::Ret(Arg::Var(1))),
                                },
                            };
                            let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
                            assert!(matches!(p.ops[0], Op::TakeProj { .. }));
                            assert_eq!(p.ops.len(), 2);
                            rt.fns[f as usize].code = Some(p);
                            rt.entry[f as usize] = Entry::Ir(p);
                        }
                        let value = Obj::string("field");
                        // Both fields alias `value`, whose caller also keeps a reference.
                        let parent = Obj::ctor(0, [value.clone(), value.clone()], 0);
                        let held = shared.then(|| parent.clone());
                        let result = rt.call(f, &[parent.into_raw() as u64]).unwrap();
                        assert_eq!(result as usize, value.borrow().addr());
                        assert_eq!(value.borrow().ref_count(), 1 + count as i32 + if shared { 2 } else { 0 });
                        if let Some(parent) = held {
                            assert!(parent.borrow().field(0).same(value.borrow()));
                            assert!(parent.borrow().field(1).same(value.borrow()));
                            drop(parent);
                        }
                        for _ in 0..count { drop(obj_word(result)); }
                        assert_eq!(value.borrow().ref_count(), 1);
                        drop(value);
                    }
                }
            }
        }
    }

    #[test]
    fn resolved_native_closures_release_owned_arguments_and_unwind_errors() {
        fn fields(rt: &mut Rt<TestHost>, args: &[u64]) -> R<u64> {
            assert_eq!(rt.name_of(rt.current()), "closure_fields");
            let out = Obj::ctor_of(0, args.iter().map(|&w| ref_word(w).to_owned()), 0);
            Ok(out.into_raw() as u64)
        }
        fn fail(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> { trap("closure failure") }
        fn clock() -> u64 { 0 }
        for profiled in [false, true] {
            for fixed in [0, 2, INLINE + 1] {
                for shared in [false, true] {
                    let mut rt = Rt::new(TestHost);
                    if profiled { rt.profile = Some(Profile::new(1, clock)); }
                    rt.prim("closure_fields", fields, Own::Borrow);
                    rt.prim("closure_failure", fail, Own::Borrow);
                    let f = named(&mut rt, "closure_fields");
                    let n = fixed + 2;
                    rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name(), (0..n as u32).map(|x| Param { x, borrow: false, ty: [Ty::Object, Ty::Struct, Ty::Union][x as usize % 3] }).collect(), Ty::Object, None).into());
                    // Exercise both initial resolution and the cached primitive entry.
                    for _ in 0..2 {
                        let values: Vec<_> = (0..n).map(|i| Obj::string(&format!("argument {i}"))).collect();
                        let closure = Obj::closure_of(f, n, values[..fixed].to_vec());
                        let held = shared.then(|| closure.clone());
                        let result: Obj = rt.apply_obj(closure, values[fixed..].iter().cloned()).unwrap();
                        for (i, value) in values.iter().enumerate() { assert!(result.borrow().field(i).same(value.borrow())); }
                        drop((result, held));
                        for value in values { assert_eq!(value.borrow().ref_count(), 1); }
                        assert!(rt.frames.is_empty());
                    }
                    let fail = named(&mut rt, "closure_failure");
                    rt.fns[fail as usize].head = Some(DeclHead::new(rt.fns[fail as usize].name(), (0..n as u32).map(|x| Param { x, borrow: false, ty: [Ty::Object, Ty::Struct, Ty::Union][x as usize % 3] }).collect(), Ty::Object, None).into());
                    for _ in 0..2 {
                        let values: Vec<_> = (0..n).map(|i| Obj::string(&format!("failed argument {i}"))).collect();
                        let closure = Obj::closure_of(fail, n, values[..fixed].to_vec());
                        let held = shared.then(|| closure.clone());
                        assert_eq!(rt.apply_obj::<Obj>(closure, values[fixed..].iter().cloned()).err().unwrap().0, "closure failure");
                        drop(held);
                        for value in values { assert_eq!(value.borrow().ref_count(), 1); }
                        assert!(rt.frames.is_empty());
                        assert_eq!(rt.trap_frames(), "closure_failure");
                    }
                }
            }
        }
    }

    #[test]
    fn closure_application_transfers_unique_captures_and_keeps_shared_captures_alive() {
        fn capture(_: &mut Rt<TestHost>, args: &[u64]) -> R<u64> {
            let value = ref_word(args[0]);
            assert_eq!(value.is_sole_reference(), ref_word(args[1]).unbox() == 1);
            assert_eq!(value.field(0).unbox(), 19);
            Ok(args[0])
        }
        let mut rt = Rt::new(TestHost);
        rt.prim("capture", capture, Own::Decl);
        let f = named(&mut rt, "capture");
        rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name(), (0..3).map(|x| Param { x, borrow: false, ty: Ty::TObject }).collect(), Ty::TObject, None).into());
        for fixed in 0..=1 {
            for shared in [false, true] {
                for partial in [false, true] {
                    let value = Obj::ctor(0, [Obj::scalar(19)], 0);
                    let value_addr = value.borrow().addr();
                    let (closure, mut args) = if fixed != 0 {
                        (Obj::closure_of(f, 3, vec![value]), Vec::new())
                    } else {
                        (Obj::closure(f, 3), vec![value])
                    };
                    let held = shared.then(|| closure.clone());
                    args.extend([Obj::scalar(usize::from(!(shared && fixed != 0))), Obj::scalar(0)]);
                    let result: Obj = if partial {
                        let rest = args.split_off(1);
                        let next: Obj = rt.apply_obj(closure, args).unwrap();
                        rt.apply_obj(next, rest).unwrap()
                    } else { rt.apply_obj(closure, args).unwrap() };
                    assert_eq!(result.borrow().addr(), value_addr);
                    drop((result, held));
                }
            }
        }
    }

    #[test]
    fn tail_add_preserves_wrapping_and_parallel_argument_moves() {
        fn add(_: &mut Rt<TestHost>, args: &[u64]) -> R<u64> {
            assert_eq!(args[1], 1);
            Ok(args[0].wrapping_add(args[1]))
        }
        let mut rt = Rt::new(TestHost);
        rt.prim("word_add", add, Own::Decl);
        let plus = named(&mut rt, "word_add");
        let f = ir(&mut rt, "advance", 4, vec![], vec![]);
        for result in [1, 3] {
            let code = Code { params: vec![0, 1, 2, 3], nvars: 7, jps: vec![], body: Block {
                instrs: vec![],
                term: Box::new(Term::Case(Obj::<crate::views::Name>::anonymous_impl(), 0, Ty::U64, vec![
                    (Some(0), false, Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(result))) }),
                    (None, false, Block {
                        instrs: vec![
                            Instr::VDecl(4, Ty::U64, Expr::Lit(Lit::number(1))),
                            Instr::VDecl(5, Ty::U64, Expr::Fap(plus, vec![Arg::Var(0), Arg::Var(4)])),
                            Instr::VDecl(6, Ty::U64, Expr::Fap(f, vec![Arg::Var(5), Arg::Var(2), Arg::Var(1), Arg::Var(4)])),
                        ],
                        term: Box::new(Term::Ret(Arg::Var(6))),
                    }),
                ])),
            }};
            let narrow = flatten(f, code.clone(), &|_| Some(Bi::Add(32)));
            assert!(matches!(narrow.ops.last(), Some(Op::TailSelf { .. })));
            let p = Box::leak(Box::new(flatten(f, code, &|_| Some(Bi::Add(64)))));
            assert!(matches!(p.ops.last(), Some(Op::TailAdd { step: 1, .. })));
            rt.fns[f as usize].code = Some(p);
            rt.entry[f as usize] = Entry::Ir(p);
            for trace in [false, true] {
                rt.trace = trace;
                for (start, swapped) in [(u64::MAX, 29), (u64::MAX - 1, 17)] {
                    assert_eq!(rt.call(f, &[start, 17, 29, 0]).unwrap(), if result == 1 { swapped } else { 1 });
                }
            }
        }
    }

    #[test]
    fn retain_before_call_preserves_counts_and_argument_order() {
        fn check(_: &mut Rt<TestHost>, args: &[u64]) -> R<u64> {
            assert_eq!(args[0], 17);
            assert_eq!(ref_word(args[1]).ref_count(), 3);
            Ok(23)
        }
        let mut rt = Rt::new(TestHost);
        rt.prim("check_count", check, Own::Decl);
        let check = named(&mut rt, "check_count");
        let f = ir(&mut rt, "retain_call", 2, vec![], vec![]);
        rt.fns[f as usize].head.as_mut().unwrap().params[0].ty = Ty::Object;
        let code = Code { params: vec![0, 1], nvars: 3, jps: vec![], body: Block {
            instrs: vec![
                Instr::Inc(0, 2, false),
                Instr::VDecl(2, Ty::U64, Expr::Fap(check, vec![Arg::Var(1), Arg::Var(0)])),
                Instr::Dec(0, 1, false),
                Instr::Dec(0, 1, false),
            ],
            term: Box::new(Term::Ret(Arg::Var(2))),
        }};
        let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
        assert!(matches!(p.ops[0], Op::IncFap { count: 2, .. }));
        rt.fns[f as usize].code = Some(p);
        rt.entry[f as usize] = Entry::Ir(p);
        let held = Obj::string("borrowed");
        for trace in [false, true] {
            rt.trace = trace;
            assert_eq!(rt.call(f, &[held.borrow().addr() as u64, 17]).unwrap(), 23);
            assert_eq!(held.borrow().ref_count(), 1);
        }
    }

    #[test]
    fn literal_pairs_preserve_scalar_object_and_branch_values() {
        fn check(_: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            assert_eq!(a[0], u64::MAX);
            assert_eq!(ref_word(a[1]).str(), "literal pair");
            assert_eq!(a[2], bx(7) as u64);
            Ok(a[3])
        }
        let mut rt = Rt::new(TestHost);
        rt.prim("check_literals", check, Own::Borrow);
        let check = named(&mut rt, "check_literals");
        let (number, text) = (Lit::number(u64::MAX), Lit::string("literal pair"));
        let alts = (0..2).map(|branch| (Some(branch), false, Block {
            instrs: vec![
                Instr::VDecl(1, Ty::U64, Expr::Lit(number)),
                Instr::VDecl(2, Ty::Object, Expr::Lit(text)),
                Instr::VDecl(3, Ty::Object, Expr::Ctor(CtorInfo {
                    cidx: 7, size: 0, usize: 0, ssize: 0,
                }, vec![])),
                Instr::VDecl(4, Ty::U8, Expr::Lit(Lit::number(branch as u64))),
                Instr::VDecl(5, Ty::U8, Expr::Fap(check, (1..=4).map(Arg::Var).collect())),
            ],
            term: Box::new(Term::Ret(Arg::Var(5))),
        })).collect();
        let f = named(&mut rt, "literal_branches");
        let code = Code { params: vec![0], nvars: 6, jps: vec![], body: Block {
            instrs: vec![], term: Box::new(Term::Case(Obj::<crate::views::Name>::anonymous_impl(), 0, Ty::U8, alts)),
        }};
        let p = flatten(f, code, &|_| None);
        assert_eq!(std::mem::size_of::<Op>(), 16);
        assert_eq!(p.ops.iter().filter(|op| matches!(op, Op::ValPair { .. })).count(), 2);
        let p = Box::leak(Box::new(p));
        rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name(), vec![Param { x: 0, borrow: false, ty: Ty::U8 }], Ty::U8, None).into());
        rt.fns[f as usize].kind = Kind::Ir;
        rt.fns[f as usize].code = Some(p);
        rt.entry[f as usize] = Entry::Ir(p);
        for branch in [0, 1, 0, 1] { assert_eq!(rt.call(f, &[branch]).unwrap(), branch); }
    }

    #[test]
    fn projection_pairs_preserve_dependencies_external_views_and_ownership_fusion() {
        struct ProjectionHost(Vec<usize>);
        impl Host for ProjectionHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
            fn ext_proj<'a>(rt: &mut Rt<Self>, o: Ref<'a>, i: usize) -> R<Ref<'a>> {
                rt.host.0.push(i);
                Ok(ref_word(o.external_word().expect("external").1 as u64).field(i))
            }
            fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
        }
        for dependent in [false, true] {
            for incremented in [false, true] {
                let mut rt = Rt::new(ProjectionHost(Vec::new()));
                let child = Obj::ctor(0, [Obj::scalar(5), Obj::scalar(7)], 0);
                let root = Obj::ctor(0, [child, Obj::scalar(9)], 0);
                let external = Obj::external_word(73, root.borrow().addr());
                let mut instrs = vec![
                    Instr::VDecl(1, Ty::TObject, Expr::Proj(0, 0)),
                    Instr::VDecl(2, Ty::TObject, Expr::Proj(1, if dependent { 1 } else { 0 })),
                ];
                if incremented { instrs.push(Instr::Inc(2, 1, false)); }
                instrs.push(Instr::VDecl(3, Ty::U32, Expr::Unbox(2)));
                let code = Code { params: vec![0], nvars: 4, jps: vec![],
                    body: Block { instrs, term: Box::new(Term::Ret(Arg::Var(3))) } };
                for fused in [false, true] {
                    let f = rt.fun_id_of(Obj::<crate::views::Name>::of_str(if fused { "paired" } else { "separate" }).borrow());
                    let mut p = flatten(f, code.clone(), &|_| None);
                    assert_eq!(matches!(p.ops[0], Op::ProjPair { .. }), !incremented);
                    if incremented { assert!(matches!(p.ops[1], Op::ProjInc { .. })); }
                    if !fused {
                        p.ops = p.ops.into_iter().flat_map(|op| match op {
                            Op::ProjPair { first: [x, i, y], second: [next, j, z] } => vec![
                                Op::Proj { x, i, y }, Op::Proj { x: next, i: j, y: z }],
                            op => vec![op],
                        }).collect();
                    }
                    let p = Box::leak(Box::new(p));
                    rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name(), vec![Param { x: 0, borrow: true, ty: Ty::TObject }], Ty::U32, None).into());
                    rt.fns[f as usize].kind = Kind::Ir;
                    rt.fns[f as usize].code = Some(p);
                    rt.entry[f as usize] = Entry::Ir(p);
                    for (is_ext, input) in [(false, root.borrow()), (true, external.borrow())] {
                        rt.host.0.clear();
                        assert_eq!(rt.call_borrowing(f, &[input.addr() as u64]).unwrap(), if dependent { 7 } else { 9 });
                        if is_ext { assert_eq!(rt.host.0, if dependent { vec![0] } else { vec![0, 1] }); }
                        else { assert!(rt.host.0.is_empty()); }
                        assert_eq!(root.borrow().ref_count(), 1);
                        assert_eq!(root.borrow().field(0).ref_count(), 1);
                    }
                }
                drop((external, root));
            }
        }
    }

    #[test]
    fn sharing_branches_preserve_results_default_order_and_reference_counts() {
        let mut rt = Rt::new(TestHost);
        for default_first in [false, true] {
            for explicit in 0..=1 {
                let f = ir(&mut rt, "sharing_branch", 1, vec![], vec![]);
                let selected = Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(1))) };
                let default = Block { instrs: vec![Instr::VDecl(2, Ty::U64, Expr::Lit(Lit::number(17)))],
                    term: Box::new(Term::Ret(Arg::Var(2))) };
                let mut alts = vec![(Some(explicit), false, selected), (None, false, default)];
                if default_first { alts.reverse(); }
                let code = Code { params: vec![0], nvars: 3, jps: vec![], body: Block {
                    instrs: vec![Instr::VDecl(1, Ty::U8, Expr::IsShared(0))],
                    term: Box::new(Term::Case(Obj::<crate::views::Name>::anonymous_impl(), 1, Ty::U8, alts)),
                } };
                let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
                assert!(matches!(p.ops[0], Op::SharedCase { .. }));
                rt.fns[f as usize].code = Some(p);
                rt.entry[f as usize] = Entry::Ir(p);
                let value = Obj::string("shared input");
                for shared in [false, true] {
                    let held = shared.then(|| value.clone());
                    let result = rt.call(f, &[value.borrow().addr() as u64]).unwrap();
                    assert_eq!(result, if !default_first && u32::from(shared) == explicit { u64::from(shared) } else { 17 });
                    assert_eq!(value.borrow().ref_count(), if shared { 2 } else { 1 });
                    drop(held);
                }
                drop(value);
            }
        }
    }

    #[test]
    fn boolean_branch_fusion_preserves_live_results_defaults_and_large_numbers() {
        let mut rt = Rt::new(TestHost);
        let lt = crate::prims::num::nat_lt::<TestHost>();
        rt.prim("test_nat_lt", lt.imp, Own::Typed(lt.sig));
        let cmp = named(&mut rt, "test_nat_lt");
        rt.fns[cmp as usize].head = Some(DeclHead::new(rt.fns[cmp as usize].name(), (0..2).map(|x| Param { x, borrow: true, ty: Ty::TObject }).collect(), Ty::U8, None).into());
        let big = Obj::<crate::view::Nat>::of_u64(u64::MAX).erase();
        for explicit in 0..=1 {
            let f = named(&mut rt, &format!("branch{explicit}"));
            rt.fns[f as usize].kind = Kind::Ir;
            rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name(), (0..2).map(|x| Param { x, borrow: true, ty: Ty::TObject }).collect(), Ty::U64, None).into());
            let code = Code {
                params: vec![0, 1], nvars: 3,
                body: Block {
                    instrs: vec![Instr::VDecl(2, Ty::U8, Expr::Fap(cmp, vec![Arg::Var(0), Arg::Var(1)]))],
                    term: Box::new(Term::Case(Obj::<crate::views::Name>::anonymous_impl(), 2, Ty::U8, vec![
                        (Some(explicit), false, Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(2))) }),
                        (None, false, Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(0))) }),
                    ])),
                },
                jps: vec![],
            };
            let p = Box::leak(Box::new(flatten(f, code, &|g| (g == cmp).then_some(Bi::NatLt))));
            assert!(matches!(p.ops[0], Op::BiCase { .. }));
            rt.fns[f as usize].code = Some(p);
            rt.entry[f as usize] = Entry::Ir(p);
            let inputs = [Ref::scalar(0), Ref::scalar(1), Ref::scalar(2), big.borrow()];
            for a in inputs {
                for b in inputs {
                    let value = |r: Ref<'_>| if r.is_scalar() { r.unbox() as u64 } else { u64::MAX };
                    let less = value(a) < value(b);
                    let expected = if u32::from(less) == explicit { u64::from(less) } else { a.addr() as u64 };
                    assert_eq!(rt.call(f, &[a.addr() as u64, b.addr() as u64]).unwrap(), expected);
                }
            }
        }
        drop(big);
    }

    #[test]
    fn run_meter_separates_reentrant_ir_callbacks_and_caught_errors_on_fast_calls() {
        use std::sync::atomic::{AtomicU64, Ordering};
        static CLOCK: AtomicU64 = AtomicU64::new(0);
        static CLOCK_READS: AtomicU64 = AtomicU64::new(0);
        fn clock() -> u64 { CLOCK_READS.fetch_add(1, Ordering::Relaxed); CLOCK.load(Ordering::Relaxed) }
        fn step(_: &mut Rt<TestHost>, _: &[u64]) -> R<u64> {
            CLOCK.fetch_add(7, Ordering::Relaxed);
            Ok(42)
        }
        fn callback(rt: &mut Rt<TestHost>, _: &[u64]) -> R<u64> {
            CLOCK.fetch_add(10, Ordering::Relaxed);
            let native = named(rt, "meter_native_step");
            let reads = CLOCK_READS.load(Ordering::Relaxed);
            rt.call(native, &[])?;
            assert_eq!(CLOCK_READS.load(Ordering::Relaxed), reads, "native calls stay in the native span");
            let worker = named(rt, "meter_worker");
            let value = rt.call_ir(worker, &[0])?;
            assert_eq!(rt.call_applied(worker, &[0])?, value);
            CLOCK.fetch_add(20, Ordering::Relaxed);
            let missing = named(rt, "meter_missing");
            assert!(rt.call(missing, &[]).is_err());
            CLOCK.fetch_add(3, Ordering::Relaxed);
            Ok(value)
        }
        let mut rt = Rt::new(TestHost);
        let prim = ir(&mut rt, "meter_step", 0, vec![Op::Ret { y: 0 }], vec![]);
        rt.fns[prim as usize].kind = Kind::prim(step, Own::Borrow);
        let native = ir(&mut rt, "meter_native_step", 0, vec![Op::Ret { y: 0 }], vec![]);
        rt.fns[native as usize].kind = Kind::prim(step, Own::Borrow);
        rt.fns[native as usize].host = true;
        ir(&mut rt, "meter_worker", 1, vec![Op::Fap { x: 0, f: prim, a: 0, n: 0 }, Op::Ret { y: 0 }], vec![]);
        let host = ir(&mut rt, "meter_callback", 0, vec![Op::Ret { y: 0 }], vec![]);
        rt.fns[host as usize].kind = Kind::prim(callback, Own::Borrow);
        rt.fns[host as usize].host = true;
        let root = ir(&mut rt, "meter_root", 1, vec![Op::Fap { x: 0, f: host, a: 0, n: 0 }, Op::Ret { y: 0 }], vec![]);
        rt.meter = Some(RunMeter::new(clock));
        for _ in 0..2 {
            CLOCK.fetch_add(1000, Ordering::Relaxed);
            assert_eq!(rt.call(root, &[0]).unwrap(), 42);
            assert!(rt.frames.is_empty());
            assert_eq!(rt.meter.as_ref().unwrap().kind, 0);
        }
        assert_eq!(rt.meter.as_ref().unwrap().totals(), [28, 80]);
        assert!(matches!(rt.entry[host as usize], Entry::Prim(..)));
        assert!(rt.profile.is_none());
    }

    #[test]
    fn category_profile_counts_native_callbacks_and_errors() {
        use std::sync::atomic::{AtomicU64, Ordering};
        static CLOCK: AtomicU64 = AtomicU64::new(0);
        fn clock() -> u64 { CLOCK.load(Ordering::Relaxed) }
        fn work(_: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            CLOCK.fetch_add(200, Ordering::Relaxed);
            if a[0] == bx(0) as u64 { Ok(bx(7) as u64) } else { trap("profiled error") }
        }
        let mut rt = Rt::new(TestHost);
        let profileit = crate::prims::sys::profileit::<TestHost>();
        rt.prim("category", profileit.imp, Own::Typed(profileit.sig));
        let profile = named(&mut rt, "category");
        let work_id = named(&mut rt, "work");
        rt.fns[work_id as usize].kind = Kind::prim(work, Own::Decl);
        rt.fns[work_id as usize].host = true;
        rt.categories = Some(CategoryProfile::new(clock));
        rt.meter = Some(RunMeter::new(clock));
        let category = Obj::string("compiler phase");
        for fail in [false, true] {
            let action = Obj::closure_of(work_id, 2, vec![Obj::scalar(usize::from(fail))]);
            let result = rt.call(profile, &[bx(0) as u64, category.borrow().addr() as u64, bx(0) as u64, action.into_raw() as u64, bx(0) as u64]);
            if fail { assert_eq!(result.unwrap_err().0, "profiled error"); }
            else { assert_eq!(result.unwrap(), bx(7) as u64); }
        }
        assert_eq!(rt.categories.as_ref().unwrap().totals["compiler phase"], [2, 400, 0, 400]);
        drop(category);
    }

    #[test]
    fn closure_tail_calls_preserve_shared_captures_and_parent_return_words() {
        for trace in [false, true] {
            for shared in [false, true] {
                let mut rt = Rt::new(TestHost);
                rt.trace = trace;
                let target = ir(&mut rt, "captured_tail_target", 2, vec![], vec![]);
                let p = Box::leak(Box::new(Prog { ops: vec![Op::Ret { y: 0 }], args: vec![], tables: vec![], wide: vec![], nvars: 8, np: 2, erased: false }));
                rt.fns[target as usize].code = Some(p);
                rt.entry[target as usize] = Entry::Ir(p);
                let tail = ir(&mut rt, "captured_tail_apply", 2, vec![], vec![]);
                let code = Code { params: vec![0, 1], nvars: 3, jps: vec![], body: Block {
                    instrs: vec![Instr::VDecl(2, Ty::Object, Expr::Ap(0, vec![Arg::Var(1)]))],
                    term: Box::new(Term::Ret(Arg::Var(2))),
                }};
                let p = Box::leak(Box::new(flatten(tail, code, &|_| None)));
                assert!(matches!(p.ops[0], Op::TailAp { .. }));
                rt.fns[tail as usize].code = Some(p);
                rt.entry[tail as usize] = Entry::Ir(p);
                let parent = ir(&mut rt, "captured_tail_parent", 2, vec![
                    Op::Fap { x: 0, f: tail, a: 0, n: 2 }, Op::Ret { y: 0 },
                ], vec![0, 1]);
                for id in [target, tail, parent] {
                    let head = rt.fns[id as usize].head.as_mut().unwrap();
                    head.ret = Ty::Object;
                    for p in &mut head.params { p.ty = Ty::Object; p.borrow = false; }
                }
                let capture = Obj::string("shared tail capture");
                let capture_addr = capture.borrow().addr();
                let closure = Obj::closure_of(target, 2, vec![capture]);
                let held = shared.then(|| closure.clone());
                let result = obj_word(rt.call(parent, &[closure.into_raw() as u64, bx(0) as u64]).unwrap());
                assert_eq!(result.borrow().addr(), capture_addr);
                assert_eq!(result.borrow().ref_count(), if shared { 2 } else { 1 });
                if let Some(closure) = held {
                    assert_eq!(closure.borrow().closure().unwrap().arg(0).unwrap().addr(), capture_addr);
                    drop(closure);
                }
                drop(result);
                assert_eq!(rt.stack.top, 0);
                assert!(rt.frames.is_empty());
            }
        }
    }

    #[test]
    fn closure_tail_calls_transfer_captures_and_bound_the_stack() {
        fn check(rt: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            #[cfg(not(feature = "rc-check"))]
            { assert!(rt.frames.len() <= 3); assert!(rt.stack.top <= 10); }
            let r = ref_word(a[0]);
            assert_eq!(r.str().as_bytes(), b"tail capture");
            assert!(r.is_sole_reference());
            Ok(a[0])
        }
        for nested in [false, true] {
            let mut rt = Rt::new(TestHost);
            rt.prim("tail_closure_check", check, Own::Decl);
            let sub = crate::prims::num::nat_sub::<TestHost>();
            rt.prim("Nat.sub", sub.imp, Own::Typed(sub.sig));
            let leaf = named(&mut rt, "tail_closure_check");
            let subtract = named(&mut rt, "Nat.sub");
            let f = named(&mut rt, "tail_closure_loop");
            ir(&mut rt, "tail_closure_loop", 2, vec![], vec![]);
            let mut program = Prog { ops: vec![
                Op::Case { y: 1, t: 0, len: 1 },
                Op::Val { x: 2, v: bx(1) as u64 },
                Op::Bi2 { x: 1, bi: Bi::NatSub, y: 1, z: 2, n: 2, f: subtract },
                Op::Pap { x: 3, f, a: 0, n: 1 },
                Op::TailAp { c: 3, a: 1, n: 1 },
                Op::Fap { x: 0, f: leaf, a: 0, n: 1 },
                Op::Ret { y: 0 },
            ], args: vec![0, 1], tables: vec![], wide: vec![], nvars: 4, np: 2, erased: false };
            program.tables = vec![5, 1];
            let p = Box::leak(Box::new(program));
            rt.fns[f as usize].code = Some(p);
            rt.entry[f as usize] = Entry::Ir(p);
            let parent = ir(&mut rt, "tail_closure_parent", 2, vec![
                Op::Fap { x: 0, f, a: 0, n: 2 }, Op::Ret { y: 0 },
            ], vec![0, 1]);
            for id in [f, parent] {
                let head = rt.fns[id as usize].head.as_mut().unwrap();
                head.ret = Ty::Object;
                for p in &mut head.params { p.ty = Ty::Object; p.borrow = false; }
            }
            let count = if cfg!(feature = "rc-check") { 10 } else { 100_000 };
            let capture = Obj::string("tail capture");
            let capture_addr = capture.borrow().addr();
            let result = obj_word(rt.call(if nested { parent } else { f }, &[capture.into_raw() as u64, bx(count) as u64]).unwrap());
            assert_eq!(result.borrow().addr(), capture_addr);
            assert_eq!(result.borrow().ref_count(), 1);
            drop(result);
            assert_eq!(rt.stack.top, 0);
            assert!(rt.frames.is_empty());
        }
    }

    #[test]
    fn native_closure_calls_transfer_shared_captures_and_frame_arguments_once() {
        fn collect(_: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            Ok(Obj::array(a.iter().map(|&w| obj_word(w))).into_raw() as u64)
        }
        fn collect_borrowed(_: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            Ok(Obj::array(a.iter().map(|&w| ref_word(w).to_owned())).into_raw() as u64)
        }
        for fixed in [0, 1, 8, 13] {
            for count in [0, 1, 6, 13] {
                for (shared, tail, trace, borrowed) in (0..16).map(|bits| (bits & 1 != 0, bits & 2 != 0, bits & 4 != 0, bits & 8 != 0)) {
                    let mut rt = Rt::new(TestHost);
                    rt.trace = trace;
                    let target = ir(&mut rt, "collect_closure", fixed + count, vec![], vec![]);
                    let head = rt.fns[target as usize].head.as_mut().unwrap();
                    head.ret = Ty::Object;
                    for param in &mut head.params { param.ty = Ty::Object; param.borrow = false; }
                    rt.fns[target as usize].kind = Kind::prim(if borrowed { collect_borrowed } else { collect }, if borrowed { Own::Borrow } else { Own::Decl });
                    rt.entry[target as usize] = Entry::Slow;
                    let caller = ir(&mut rt, "apply_native_closure", count + 1, vec![], vec![]);
                    let caller_head = rt.fns[caller as usize].head.as_mut().unwrap();
                    caller_head.ret = Ty::Object;
                    for param in &mut caller_head.params { param.ty = Ty::Object; param.borrow = false; }
                    let op = if tail { Op::TailAp { c: 0, a: 0, n: count as u16 } }
                        else { Op::Ap { x: (count + 1) as u16, c: 0, a: 0, n: count as u16 } };
                    let code = Box::leak(Box::new(Prog { ops: vec![op, Op::Ret { y: (count + 1) as u16 }], args: (1..=count).collect(), tables: vec![], wide: vec![], nvars: count + 2, np: count + 1, erased: false }));
                    rt.fns[caller as usize].code = Some(code);
                    rt.entry[caller as usize] = Entry::Ir(code);
                    for _ in 0..2 {
                        let values: Vec<Obj> = (0..fixed + count).map(|i| Obj::string(&format!("value {i}"))).collect();
                        let closure = if count == 0 {
                            Obj::closure_from_fn(target, fixed as u16, fixed as u16, |i| values[i].clone())
                        } else {
                            Obj::closure_of(target, (fixed + count) as usize, values[..fixed as usize].to_vec())
                        };
                        let held = shared.then(|| closure.clone());
                        let mut args = vec![crate::typed::Value::Obj(closure)];
                        args.extend(values[fixed as usize..].iter().map(|value| crate::typed::Value::Obj(value.clone())));
                        let result = rt.call_values(caller, args).unwrap();
                        assert_eq!(result.borrow().array_size(), values.len());
                        for (i, value) in values.iter().enumerate() {
                            assert!(result.borrow().array_get(i).same(value.borrow()));
                        }
                        drop((result, held));
                        for value in values { assert!(value.is_exclusive()); }
                        assert!(rt.frames.is_empty());
                        assert_eq!(rt.stack.top, 0);
                    }
                }
            }
        }
    }

    #[test]
    fn partial_applications_transfer_captures_and_read_the_current_signature() {
        for n in 0..=16u32 {
            for trace in [false, true] {
                let mut rt = Rt::new(TestHost);
                rt.trace = trace;
                let target = ir(&mut rt, "capture_target", n + 1, vec![], vec![]);
                let caller = ir(&mut rt, "capture_caller", n + 1, vec![], vec![]);
                let head = rt.fns[caller as usize].head.as_mut().unwrap();
                head.ret = Ty::Object;
                for param in head.params.iter_mut().take(n as usize) {
                    param.ty = Ty::Object;
                    param.borrow = false;
                }
                let p = Box::leak(Box::new(Prog {
                    ops: vec![Op::Pap { x: (n + 1) as u16, f: target, a: 0, n: n as u16 }, Op::Ret { y: (n + 1) as u16 }],
                    args: (0..n).collect(), tables: vec![], wide: vec![], nvars: n + 2, np: n + 1, erased: false,
                }));
                rt.fns[caller as usize].code = Some(p);
                rt.entry[caller as usize] = Entry::Ir(p);
                for extra in [1, 3] {
                    let target_head = rt.fns[target as usize].head.as_mut().unwrap();
                    target_head.params.resize((n + extra) as usize, Param { x: 0, borrow: false, ty: Ty::Object });
                    let captures: Vec<Obj> = (0..n).map(|i| Obj::string(&format!("capture {i}"))).collect();
                    let mut values: Vec<_> = captures.iter().map(|o| crate::typed::Value::Obj(o.clone())).collect();
                    values.push(crate::typed::Value::Scalar(0));
                    let closure = rt.call_values(caller, values).unwrap();
                    let view = closure.borrow().closure().unwrap();
                    assert_eq!(view.arity(), (n + extra) as usize);
                    assert_eq!(view.fixed(), n as usize);
                    for (i, capture) in captures.iter().enumerate() {
                        assert!(view.arg(i).unwrap().same(capture.borrow()));
                    }
                    drop(closure);
                    for capture in captures { assert!(capture.is_exclusive()); }
                }
            }
        }
    }

    #[test]
    fn mutual_tail_calls_reuse_frames_and_preserve_the_callers_return() {
        let mut rt = Rt::new(TestHost);
        let (sub, mul) = (crate::prims::num::u64_::sub::<TestHost>(), crate::prims::num::u64_::mul::<TestHost>());
        rt.prim("UInt64.sub", sub.imp, Own::Typed(sub.sig));
        rt.prim("UInt64.mul", mul.imp, Own::Typed(mul.sig));
        let subtract = named(&mut rt, "UInt64.sub");
        let multiply = named(&mut rt, "UInt64.mul");
        fn check(rt: &mut Rt<TestHost>, _: &[u64]) -> R<u64> {
            #[cfg(not(feature = "rc-check"))]
            { assert!(rt.frames.len() <= 3); assert!(rt.stack.top <= 4 + RET as usize); }
            Ok(42)
        }
        let leaf = ir(&mut rt, "tail_leaf", 0, vec![Op::Ret { y: 0 }], vec![]);
        rt.fns[leaf as usize].kind = Kind::prim(check, Own::Borrow);
        let a = named(&mut rt, "tail_a");
        let b = named(&mut rt, "tail_b");
        for (name, other) in [("tail_a", b), ("tail_b", a)] {
            let f = ir(&mut rt, name, 1, vec![
                Op::CaseU { y: 0, t: 0, len: 1 },
                Op::Val { x: 1, v: 1 },
                Op::Bi2 { x: 0, bi: Bi::Sub(64), y: 0, z: 1, n: 2, f: subtract },
                Op::Tail { f: other, a: 0, n: 1 },
                Op::Ret { y: 0 },
                Op::Fap { x: 0, f: leaf, a: 0, n: 0 },
                Op::Ret { y: 0 },
            ], vec![0]);
            let old = rt.fns[f as usize].code.unwrap();
            let mut program = Prog { tables: vec![], wide: old.wide.clone(), ops: old.ops.clone(), args: old.args.clone(), nvars: old.nvars, np: old.np, erased: old.erased };
            program.tables = vec![5, 1];
            let p = Box::leak(Box::new(program));
            rt.fns[f as usize].code = Some(p);
            rt.entry[f as usize] = Entry::Ir(p);
        }
        let root = ir(&mut rt, "tail_root", 1, vec![
            Op::Fap { x: 0, f: a, a: 0, n: 1 },
            Op::Val { x: 1, v: 2 },
            Op::Bi2 { x: 0, bi: Bi::Mul(64), y: 0, z: 1, n: 2, f: multiply },
            Op::Ret { y: 0 },
        ], vec![0]);
        let count = if cfg!(feature = "rc-check") { 10 } else { 100_000 };
        assert_eq!(rt.call(root, &[count]).unwrap(), 84);
        assert!(rt.frames.is_empty());
        assert_eq!(rt.stack.top, 0);
    }

    #[test]
    fn tail_calls_replace_different_frames_with_reordered_owned_and_erased_arguments() {
        let mut rt = Rt::new(TestHost);
        fn check(_: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            assert_eq!(a[0], 17);
            assert_eq!(a[2], bx(0) as u64);
            let o = obj_word(a[1]);
            assert_eq!(o.borrow().field(0).unbox(), 42);
            drop(o);
            Ok(42)
        }
        let leaf = ir(&mut rt, "tail_owned_check", 3, vec![], vec![]);
        rt.fns[leaf as usize].kind = Kind::prim(check, Own::Borrow);
        rt.entry[leaf as usize] = Entry::Slow;
        let b = ir(&mut rt, "tail_owned_b", 3, vec![
            Op::Fap { x: 6, f: leaf, a: 0, n: 3 },
            Op::Ret { y: 6 },
        ], vec![0, 1, 2]);
        let old = rt.fns[b as usize].code.unwrap();
        let p = Box::leak(Box::new(Prog { nvars: 7, erased: true, ops: old.ops.clone(), args: old.args.clone(), tables: vec![], wide: old.wide.clone(), np: 3 }));
        rt.fns[b as usize].code = Some(p);
        rt.entry[b as usize] = Entry::Ir(p);
        let a = ir(&mut rt, "tail_owned_a", 1, vec![
            Op::Val { x: 1, v: 17 },
            Op::Tail { f: b, a: 0, n: 3 },
            Op::Ret { y: 0 },
        ], vec![1, 0, 2]);
        let old = rt.fns[a as usize].code.unwrap();
        let p = Box::leak(Box::new(Prog { erased: true, ops: old.ops.clone(), args: old.args.clone(), tables: vec![], wide: old.wide.clone(), nvars: 3, np: 1 }));
        rt.fns[a as usize].code = Some(p);
        rt.entry[a as usize] = Entry::Ir(p);
        let root = ir(&mut rt, "tail_owned_root", 1, vec![
            Op::Fap { x: 0, f: a, a: 0, n: 1 },
            Op::Ret { y: 0 },
        ], vec![0]);
        let object = Obj::ctor(0, [Obj::scalar(42)], 0);
        assert_eq!(rt.call(root, &[object.clone().into_raw() as u64]).unwrap(), 42);
        assert!(object.is_exclusive());
        drop(object);
        assert!(rt.frames.is_empty());
        assert_eq!(rt.stack.top, 0);
    }

    #[test]
    fn constant_nested_call_keeps_caller_frame() {
        let mut rt = Rt::new(TestHost);
        let id = ir(&mut rt, "identity", 1, vec![Op::Ret { y: 0 }], vec![]);
        let root = ir(&mut rt, "constant", 0, vec![
            Op::Val { x: 0, v: 42 }, Op::Fap { x: 1, f: id, a: 0, n: 1 }, Op::Ret { y: 1 },
        ], vec![0]);
        assert_eq!(rt.call(root, &[]).unwrap(), 42);
        assert_eq!(rt.call(root, &[]).unwrap(), 42);
        assert!(rt.frames.is_empty());
        assert_eq!(rt.stack.top, 0);
    }

    #[test]
    fn shared_constant_returns_an_owned_reference_on_every_call_path() {
        let mut rt = Rt::new(TestHost);
        let value = Obj::ctor::<0>(0, [], 0);
        value.mark_mt();
        let value_addr = value.borrow().addr() as u64;
        let constant = ir(&mut rt, "shared_constant", 0, vec![Op::ValRet { v: value.into_raw() as u64 }], vec![]);
        rt.fns[constant as usize].head.as_mut().unwrap().ret = Ty::Object;
        let via_constant = ir(&mut rt, "via_constant", 1, vec![
            Op::Constant { x: 1, f: constant }, Op::Ret { y: 1 },
        ], vec![]);
        rt.fns[via_constant as usize].head.as_mut().unwrap().ret = Ty::Object;
        let via_call = ir(&mut rt, "via_call", 1, vec![
            Op::Fap { x: 1, f: constant, a: 0, n: 0 }, Op::Ret { y: 1 },
        ], vec![]);
        rt.fns[via_call as usize].head.as_mut().unwrap().ret = Ty::Object;

        let first = obj_word(rt.call(constant, &[]).unwrap());
        assert_eq!(first.borrow().addr() as u64, value_addr);
        drop(first);
        assert_eq!(ref_word(value_addr).ref_count(), -1);
        for _ in 0..3 {
            for f in [constant, via_constant, via_call] {
                let result = obj_word(rt.call(f, if f == constant { &[] } else { &[0] }).unwrap());
                assert_eq!(result.borrow().addr() as u64, value_addr);
                drop(result);
                assert_eq!(ref_word(value_addr).ref_count(), -1);
            }
        }
    }

    #[test]
    fn shared_initialized_constant_keeps_one_permanent_reference() {
        let mut rt = Rt::new(TestHost);
        let value = Obj::ctor::<0>(0, [], 0);
        value.mark_mt();
        let value_addr = value.borrow().addr() as u64;
        let output = Obj::ctor(0, [value], 0);
        let initializer = ir(&mut rt, "shared_initializer", 1, vec![Op::ValRet { v: output.into_raw() as u64 }], vec![]);
        rt.fns[initializer as usize].head.as_mut().unwrap().ret = Ty::Object;
        let constant = ir(&mut rt, "initialized_shared_constant", 0, vec![Op::Unreachable], vec![]);
        rt.fns[constant as usize].head.as_mut().unwrap().ret = Ty::Object;
        rt.inits.insert(constant, initializer);
        rt.init_order.push(constant);

        assert!(rt.run_inits().is_empty());
        assert!(matches!(rt.entry[constant as usize], Entry::ConstShared(_)));
        assert_eq!(ref_word(value_addr).ref_count(), -1);
        let result = obj_word(rt.call(constant, &[]).unwrap());
        assert_eq!(result.borrow().addr() as u64, value_addr);
        drop(result);
        assert_eq!(ref_word(value_addr).ref_count(), -1);
    }

    /// A constant's first evaluation is its module's initialization, which no command counts (ideas/heartbeats.md,
    /// rules 5 and 6): reading it counts nothing, whether or not the process computed it before.
    #[test]
    fn computing_a_constant_counts_no_heartbeats() {
        let mut rt = Rt::new(TestHost);
        // `fun w => EStateM.Result.ok (C w) w`: two constructors.
        let initializer = ir(&mut rt, "allocating_initializer", 1, vec![
            Op::Ctor { x: 1, cidx: 0, size: 1, scalar: 0, a: 0 },
            Op::Ctor { x: 2, cidx: 0, size: 2, scalar: 0, a: 1 },
            Op::Ret { y: 2 }], vec![0, 1, 0]);
        rt.fns[initializer as usize].head.as_mut().unwrap().ret = Ty::Object;
        let start = heartbeats();
        let out = obj_word(rt.call(initializer, &[bx(0) as u64]).unwrap());
        assert_eq!(heartbeats() - start, 2, "the initializer allocates two constructors");
        drop(out);
        let constant = ir(&mut rt, "allocated_constant", 0, vec![Op::Unreachable], vec![]);
        rt.fns[constant as usize].head.as_mut().unwrap().ret = Ty::Object;
        rt.inits.insert(constant, initializer);
        // The constant's value is persistent: reading it takes no reference to release.
        for _ in 0..2 {
            let start = heartbeats();
            rt.call(constant, &[]).unwrap();
            assert_eq!(heartbeats(), start);
        }
    }

    /// The `IO.Error` an initializer throws, an `IO Unit` one's or a declaration's, is what `run_init` returns, and the
    /// declaration stays uninitialized.
    #[test]
    fn initializer_error_is_returned() {
        let mut rt = Rt::new(TestHost);
        let throwing = |rt: &mut Rt<TestHost>, name: &str| {
            let e = Obj::ctor::<0>(18, [], 0);
            let e_addr = e.borrow().addr();
            let out = Obj::ctor(1, [e], 0);
            let f = ir(rt, name, 1, vec![Op::ValRet { v: out.into_raw() as u64 }], vec![]);
            rt.fns[f as usize].head.as_mut().unwrap().ret = Ty::Object;
            (f, e_addr)
        };
        let (action, e) = throwing(&mut rt, "throwing_action");
        assert_eq!(rt.run_init(action).unwrap().unwrap_err().borrow().addr(), e);
        let (initializer, e) = throwing(&mut rt, "throwing_initializer");
        let constant = ir(&mut rt, "thrown_constant", 0, vec![Op::Unreachable], vec![]);
        rt.fns[constant as usize].head.as_mut().unwrap().ret = Ty::Object;
        rt.inits.insert(constant, initializer);
        assert_eq!(rt.run_init(constant).unwrap().unwrap_err().borrow().addr(), e);
        assert!(!matches!(rt.entry[constant as usize], Entry::Const(_) | Entry::ConstShared(_)));
        assert!(rt.frames.is_empty());
        assert_eq!(rt.stack.top, 0);
    }

    #[test]
    fn each_runtime_initializes_its_own_frontend_state() {
        let mut owner = Rt::new(TestHost);
        let init = ir(&mut owner, "newState", 1, vec![Op::Unreachable], vec![]);
        let cell = ir(&mut owner, "state", 0, vec![Op::Unreachable], vec![]);
        let global = ir(&mut owner, "registration", 0, vec![Op::Unreachable], vec![]);
        owner.fns.finish_imports();
        owner.inits.insert(cell, init);
        owner.entry[cell as usize] = Entry::Const(bx(1) as u64);
        owner.entry[global as usize] = Entry::Const(bx(2) as u64);
        let mut reader = Rt::new(TestHost);
        reader.install_shared_imports(owner.shared_imports());
        reader.install_initialized_constants(owner.initialized_constants(&[cell]));
        assert!(owner.has_value(cell));
        assert!(!reader.has_value(cell));
        assert_eq!(reader.inits.get(&cell), Some(&init));
        assert!(reader.has_value(global));
    }

    #[test]
    fn imported_shared_constant_keeps_its_ownership_in_another_runtime() {
        let name = Obj::<crate::views::Name>::of_str("shared_import_constant").persist();
        let declaration = |rt: &mut Rt<TestHost>| {
            let f = rt.fun_id_of(name);
            rt.fns[f as usize].head = Some(DeclHead::new(name, vec![], Ty::Object, None).into());
            rt.fns[f as usize].kind = Kind::Ir;
            rt.fns.finish_imports();
            f
        };
        let mut owner = Rt::new(TestHost);
        let f = declaration(&mut owner);
        let value = Obj::ctor::<0>(0, [], 0);
        value.mark_mt();
        let value_addr = value.into_raw() as u64;
        owner.entry[f as usize] = Entry::ConstShared(value_addr);
        let initialized = owner.initialized_constants(&[]);

        let mut reader = Rt::new(TestHost);
        let g = declaration(&mut reader);
        reader.install_initialized_constants(initialized);
        assert!(matches!(reader.entry[g as usize], Entry::ConstShared(_)));
        assert_eq!(ref_word(value_addr).ref_count(), -2);
        let result = obj_word(reader.call(g, &[]).unwrap());
        assert_eq!(result.borrow().addr() as u64, value_addr);
        assert_eq!(ref_word(value_addr).ref_count(), -3);
        drop(result);
        assert_eq!(ref_word(value_addr).ref_count(), -2);
        drop(reader);
        assert_eq!(ref_word(value_addr).ref_count(), -1);
    }

    #[test]
    fn nullary_calls_keep_ir_constants_lazy_and_invoke_native_functions_each_time() {
        fn native(rt: &mut Rt<TestHost>, _: &[u64]) -> R<u64> {
            rt.init_order.push(rt.current());
            Ok(rt.init_order.len() as u64)
        }
        for profiled in [false, true] {
            let mut rt = Rt::new(TestHost);
            if profiled { rt.profile = Some(Profile::new(1, || 0)); }
            let constant = ir(&mut rt, "lazy_value", 0, vec![Op::ValRet { v: 42 }], vec![]);
            let native_id = named(&mut rt, "native_nullary");
            rt.fns[native_id as usize].kind = Kind::prim(native, Own::Decl);
            for (callee, expected) in [(constant, [42, 42]), (native_id, [1, 2])] {
                let caller = ir(&mut rt, "nullary_caller", 1, vec![Op::Constant { x: 1, f: callee }, Op::Ret { y: 1 }], vec![]);
                for value in expected { assert_eq!(rt.call(caller, &[0]).unwrap(), value); }
                assert!(rt.frames.is_empty());
                assert_eq!(rt.stack.top, 0);
            }
            assert!(matches!(rt.entry[constant as usize], Entry::Const(42)));
        }
    }

    #[test]
    fn caught_reentrant_traps_preserve_live_frames() {
        fn recover(rt: &mut Rt<TestHost>, _: &[u64]) -> R<u64> {
            let current = rt.current();
            assert!(rt.current_frames().contains("recover"));
            let missing = named(rt, "missing");
            assert!(rt.call(missing, &[]).is_err());
            assert!(rt.trap_frames().contains("recover"));
            assert_eq!(rt.current(), current);
            rt.init_order.push(missing);
            assert_eq!(rt.run_inits().len(), 1);
            assert_eq!(rt.current(), current);
            Ok(42)
        }
        let mut rt = Rt::new(TestHost);
        let recover_id = named(&mut rt, "recover");
        rt.fns[recover_id as usize].kind = Kind::prim(recover, Own::Borrow);
        let root = ir(&mut rt, "root", 0, vec![Op::Fap { x: 0, f: recover_id, a: 0, n: 0 }, Op::Ret { y: 0 }], vec![]);
        assert_eq!(rt.call(root, &[]).unwrap(), 42);
        assert!(rt.frames.is_empty());
        assert_eq!(rt.stack.top, 0);
    }

    #[test]
    fn propagated_trap_retains_origin_after_unwinding() {
        let mut rt = Rt::new(TestHost);
        let missing = named(&mut rt, "missing");
        let callee = ir(&mut rt, "callee", 1, vec![Op::Fap { x: 1, f: missing, a: 0, n: 0 }, Op::Ret { y: 1 }], vec![]);
        let root = ir(&mut rt, "root", 0, vec![Op::Val { x: 0, v: 42 }, Op::Fap { x: 1, f: callee, a: 0, n: 1 }, Op::Ret { y: 1 }], vec![0]);
        assert!(rt.call(root, &[]).is_err());
        assert!(rt.frames.is_empty());
        assert_eq!(rt.stack.top, 0);
        let trace = rt.trap_frames();
        assert!(trace.contains("callee"), "{trace}");
        assert!(trace.contains("root"), "{trace}");
        assert!(rt.trap_frames().is_empty());
    }
    fn node<const N: usize>(t: u8, fields: [Obj; N]) -> Obj {
        Obj::ctor(t, fields, 8)
    }

    fn constant(n: &str) -> Obj {
        node(4, [Obj::<crate::views::Name>::of_str(n).erase(), Obj::scalar(0)])
    }

    #[test]
    fn cleanup_strips_only_saturated_outer_annotations_and_preserves_shared_terms() {
        let mut rt = Rt::new(TestHost);
        let ty = constant("Nat");
        let default = constant("Nat.zero");
        let opt = node(5, [node(5, [constant("optParam"), ty.clone()]), default]);
        let root = node(10, [Obj::scalar(0), node(5, [constant("outParam"), opt])]);
        let held = root.clone();
        let result = rt.cleanup_annotations(root).unwrap();
        assert!(result.borrow().same(ty.borrow()));
        assert_eq!(held.borrow().ref_count(), 1);
        drop(held);
        assert_eq!(ty.borrow().ref_count(), 2);
        drop((result, ty));

        // Partial applications and gadgets below a binder are retained.
        let partial = node(5, [constant("optParam"), constant("Nat")]);
        let partial_addr = partial.borrow().addr();
        let partial = rt.cleanup_annotations(partial).unwrap();
        assert_eq!(partial.borrow().addr(), partial_addr);
        let binder = node(7, [Obj::scalar(0), constant("Nat"), partial]);
        let binder_addr = binder.borrow().addr();
        let binder = rt.cleanup_annotations(binder).unwrap();
        assert_eq!(binder.borrow().addr(), binder_addr);
        drop(binder);
    }

    #[test]
    fn expression_intrinsics_read_external_views_without_materializing_them() {
        struct ViewHost;
        impl Host for ViewHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut Rt<Self>, e: Ref<'_>) -> R<usize> {
                Ok(ref_word(e.external_word().expect("external").1 as u64).obj_tag())
            }
            fn ext_proj<'a>(_: &mut Rt<Self>, e: Ref<'a>, i: usize) -> R<Ref<'a>> {
                Ok(ref_word(e.external_word().expect("external").1 as u64).field(i))
            }
            fn ext_sproj(_: &mut Rt<Self>, e: Ref<'_>, _: usize, _: usize) -> R<u64> {
                let inner = ref_word(e.external_word().expect("external").1 as u64);
                Ok(inner.scalar_field(inner.num_objs(), 0))
            }
        }
        let mut rt = Rt::new(ViewHost);
        let ty = constant("Nat");
        let out_param = constant("outParam");
        let gadget = node(5, [out_param, ty.clone()]);
        let view = Obj::external_word(0, gadget.borrow().addr());
        let cleaned = rt.cleanup_annotations(view.clone()).unwrap();
        assert!(cleaned.borrow().same(ty.borrow()));
        drop(cleaned);
        let handle = Obj::external_word(0, ty.borrow().addr());
        let arg = constant("Nat.zero");
        let before = heartbeats();
        let app = rt.expr_app(handle.clone(), arg.clone()).unwrap();
        assert_eq!(heartbeats() - before, 1);
        assert!(app.borrow().field(0).same(handle.borrow()));
        assert!(app.borrow().field(1).same(arg.borrow()));
        drop((app, handle, arg, view, gadget, ty));
    }

    #[test]
    fn array_insert_intrinsic_requires_the_core_name_and_ownership_abi() {
        let mut name = crate::name::mk_num(Obj::<crate::views::Name>::of_str("_private.Init.Data.Array.Basic"), 0);
        for part in ["Array", "insertIdx", "loop", "_redArg"] { name = crate::name::mk_str(name, part); }
        let name = name.persist();
        assert_eq!(core_builtin(name), Some(Bi::ArrayInsert));
        let lookalike = Obj::<crate::views::Name>::of_str("_private.Init.Data.Array.Basic.0.Array.insertIdx.loop._redArg");
        assert_eq!(core_builtin(lookalike.borrow()), None);
        let mut rt = Rt::new(TestHost);
        let f = rt.fun_id_of(name);
        rt.fns[f as usize].kind = Kind::Ir;
        rt.fns[f as usize].head = Some(DeclHead::new(name, (0..3).map(|x| Param { x, borrow: x == 0, ty: Ty::TObject }).collect(), Ty::Object, None).into());
        assert_eq!(rt.builtin(f), Some(Bi::ArrayInsert));
        rt.fns[f as usize].head.as_mut().unwrap().params[1].borrow = true;
        assert_eq!(rt.builtin(f), None);
    }

    #[test]
    fn expression_hash_intrinsic_requires_borrowed_core_expressions() {
        let mut rt = Rt::new(TestHost);
        for name in ["Lean.Expr.hash", "Lean.ExprStructEq.hash"] {
            let name = Obj::<crate::views::Name>::of_str(name).persist();
            assert_eq!(core_builtin(name), Some(Bi::ExprHash));
            let f = rt.fun_id_of(name);
            rt.fns[f as usize].kind = Kind::Ir;
            rt.fns[f as usize].head = Some(DeclHead::new(name, vec![Param { x: 0, borrow: true, ty: Ty::TObject }], Ty::U64, None).into());
            assert_eq!(rt.builtin(f), Some(Bi::ExprHash));
            rt.fns[f as usize].head.as_mut().unwrap().params[0].borrow = false;
            assert_eq!(rt.builtin(f), None);
        }
        let mut e = Obj::ctor(0, [Obj::scalar(0)], 8);
        e.set_scalar_field(1, 0, 0x12345678abcdef01u64);
        assert_eq!(eval_bi(Bi::ExprHash, [e.borrow().addr() as u64, 0]), Some(0xabcdef01));
    }

    #[test]
    fn expression_query_intrinsics_preserve_borrowed_views_and_metadata_boundaries() {
        struct ViewHost;
        impl Host for ViewHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut Rt<Self>, e: Ref<'_>) -> R<usize> {
                Ok(ref_word(e.external_word().expect("external").1 as u64).obj_tag())
            }
            fn ext_proj<'a>(_: &mut Rt<Self>, e: Ref<'a>, i: usize) -> R<Ref<'a>> {
                Ok(ref_word(e.external_word().expect("external").1 as u64).field(i))
            }
            fn ext_sproj(_: &mut Rt<Self>, e: Ref<'_>, _: usize, _: usize) -> R<u64> {
                let inner = ref_word(e.external_word().expect("external").1 as u64);
                Ok(inner.scalar_field(inner.num_objs(), 0))
            }
        }
        let mut rt = Rt::new(ViewHost);
        for (name, bi) in [
            ("hasFVar", Bi::ExprHas { shift: 40, width: 1 }),
            ("hasExprMVar", Bi::ExprHas { shift: 41, width: 1 }),
            ("hasLevelMVar", Bi::ExprHas { shift: 42, width: 1 }),
            ("hasMVar", Bi::ExprHas { shift: 41, width: 2 }),
            ("hasLevelParam", Bi::ExprHas { shift: 43, width: 1 }),
            ("hasLooseBVars", Bi::ExprHas { shift: 44, width: 20 }),
            ("isAtomic", Bi::ExprIsAtomic),
            ("getAppFn", Bi::ExprAppFn { mdata: false }),
            ("getAppFn'", Bi::ExprAppFn { mdata: true }),
            ("getAppNumArgs", Bi::ExprAppNumArgs { mdata: false }),
            ("getAppNumArgs'", Bi::ExprAppNumArgs { mdata: true }),
        ] {
            let name = Obj::<crate::views::Name>::of_str(&format!("Lean.Expr.{name}")).persist();
            assert_eq!(core_builtin(name), Some(bi));
            let f = rt.fun_id_of(name);
            rt.fns[f as usize].kind = Kind::Ir;
            rt.fns[f as usize].head = Some(DeclHead::new(name, vec![Param { x: 0, borrow: true, ty: Ty::TObject }], Ty::Object, None).into());
            assert_eq!(rt.builtin(f), Some(bi));
            rt.fns[f as usize].head.as_mut().unwrap().params[0].borrow = false;
            assert_eq!(rt.builtin(f), None);
        }
        let name = Obj::<crate::views::Name>::of_str("Lean.Expr.isAppOf").persist();
        assert_eq!(core_builtin(name), Some(Bi::ExprIsAppOf));
        let f = rt.fun_id_of(name);
        rt.fns[f as usize].kind = Kind::Ir;
        rt.fns[f as usize].head = Some(DeclHead::new(name, (0..2).map(|x| Param { x, borrow: true, ty: Ty::TObject }).collect(), Ty::U8, None).into());
        assert_eq!(rt.builtin(f), Some(Bi::ExprIsAppOf));
        rt.fns[f as usize].head.as_mut().unwrap().params[1].borrow = false;
        assert_eq!(rt.builtin(f), None);
        let head = constant("f");
        let head_addr = head.borrow().addr();
        let metadata = node(10, [Obj::scalar(0), head]);
        let metadata_addr = metadata.borrow().addr();
        let app = node(5, [metadata, constant("a")]);
        let view = Obj::external_word(0, app.borrow().addr());
        let app_view = Obj::external_word(0, head_addr);
        let nested = node(5, [app_view.clone(), constant("b")]);
        let across_metadata = node(10, [Obj::scalar(0), app.clone()]);
        let outer = node(5, [across_metadata, nested.clone()]);
        assert_eq!(rt.expr_app_num_args(outer.borrow(), false).unwrap(), 1);
        assert_eq!(rt.expr_app_num_args(outer.borrow(), true).unwrap(), 2);
        assert_eq!(rt.expr_app_num_args(app_view.borrow(), true).unwrap(), 0);
        for input in [app.borrow(), view.borrow()] {
            let result = rt.expr_app_fn(input, false).unwrap();
            assert_eq!(result.borrow().addr(), metadata_addr);
            drop(result);
            let result = rt.expr_app_fn(input, true).unwrap();
            assert_eq!(result.borrow().addr(), head_addr);
            drop(result);
        }
        let name = Obj::<crate::views::Name>::of_str("f");
        assert!(rt.expr_is_app_of(ref_word(head_addr as u64), name.borrow()).unwrap());
        assert!(rt.expr_is_app_of(nested.borrow(), name.borrow()).unwrap());
        assert!(!rt.expr_is_app_of(app.borrow(), name.borrow()).unwrap());
        assert!(!rt.expr_is_app_of(view.borrow(), name.borrow()).unwrap());
        drop(name);
        assert_eq!(ref_word(metadata_addr as u64).ref_count(), 1);
        assert_eq!(ref_word(head_addr as u64).ref_count(), 1);
        drop((outer, nested, app_view, view, app));
    }

    #[test]
    fn direct_array_reads_preserve_ownership_and_traced_calls() {
        for trace in [false, true] {
            for owned in [false, true] {
                for usize in [false, true] {
                    let mut rt = Rt::new(TestHost);
                    rt.trace = trace;
                    let prim = match (owned, usize) {
                        (true, false) => crate::prims::array::a_fget::<TestHost>().imp,
                        (false, false) => crate::prims::array::a_fget_borrowed::<TestHost>().imp,
                        (true, true) => crate::prims::array::a_uget::<TestHost>().imp,
                        (false, true) => crate::prims::array::a_uget_borrowed::<TestHost>().imp,
                    };
                    rt.prim("read", prim, Own::Borrow);
                    let get = named(&mut rt, "read");
                    rt.fns[get as usize].head = Some(DeclHead::new(rt.fns[get as usize].name(), vec![
                            Param { x: 0, borrow: true, ty: Ty::Erased },
                            Param { x: 1, borrow: true, ty: Ty::Object },
                            Param { x: 2, borrow: true, ty: if usize { Ty::USize } else { Ty::Object } },
                            Param { x: 3, borrow: true, ty: Ty::Erased },
                        ], Ty::Object, None).into());
                    let f = named(&mut rt, "reader");
                    let code = Code {
                        params: vec![0, 1], nvars: 3, jps: vec![],
                        body: Block {
                            instrs: vec![Instr::VDecl(2, Ty::Object, Expr::Fap(get, vec![Arg::Erased, Arg::Var(0), Arg::Var(1), Arg::Erased]))],
                            term: Box::new(Term::Ret(Arg::Var(2))),
                        },
                    };
                    let p = Box::leak(Box::new(flatten(f, code, &|_| Some(Bi::Get { owned, usize }))));
                    assert!(matches!(p.ops[0], Op::ArrayGet { .. }));
                    rt.fns[f as usize].head = Some(DeclHead::new(rt.fns[f as usize].name(), vec![Param { x: 0, borrow: true, ty: Ty::Object },
                            Param { x: 1, borrow: true, ty: if usize { Ty::USize } else { Ty::Object } }], Ty::Object, None).into());
                    rt.fns[f as usize].kind = Kind::Ir;
                    rt.fns[f as usize].code = Some(p);
                    let first = Obj::string("first");
                    let second = Obj::string("second");
                    let array = Obj::array([first.clone(), second.clone()].into_iter());
                    for i in 0..2 {
                        let index = if usize { i as u64 } else { bx(i) as u64 };
                        let value = rt.call_borrowing(f, &[array.borrow().addr() as u64, index]).unwrap();
                        assert_eq!(value as usize, [first.borrow().addr(), second.borrow().addr()][i]);
                        assert_eq!(ref_word(value).ref_count(), if owned { 3 } else { 2 });
                        if owned { drop(obj_word(value)); }
                    }
                    drop(array);
                }
            }
        }
    }


    #[test]
    fn resolved_cases_preserve_alternative_order_and_missing_tag_traps() {
        for object in [false, true] {
            for default_first in [false, true] {
                for has_default in [false, true] {
                    let mut rt = Rt::new(TestHost);
                    let f = ir(&mut rt, "case_alternatives", 1, vec![], vec![]);
                    let ret = |value| Block {
                        instrs: vec![Instr::VDecl(1, Ty::U64, Expr::Lit(Lit::number(value as u64)))],
                        term: Box::new(Term::Ret(Arg::Var(1))),
                    };
                    let mut alternatives = vec![(Some(1), false, ret(11))];
                    if has_default {
                        if default_first { alternatives.insert(0, (None, false, ret(22))); }
                        else { alternatives.push((None, false, ret(22))); }
                    }
                    let code = Code { params: vec![0], nvars: 2, jps: vec![], body: Block {
                        instrs: vec![], term: Box::new(Term::Case(Obj::<crate::views::Name>::anonymous_impl(), 0,
                            if object { Ty::TObject } else { Ty::U8 }, alternatives)),
                    }};
                    let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
                    rt.fns[f as usize].code = Some(p);
                    rt.entry[f as usize] = Entry::Ir(p);
                    for tag in [0, 1, 2, 255] {
                        let input = if object { bx(tag) as u64 } else { tag as u64 };
                        let result = rt.call(f, &[input]);
                        if tag == 1 || has_default {
                            let expected = if has_default && default_first || tag != 1 { 22 } else { 11 };
                            assert_eq!(result.unwrap(), expected);
                        } else {
                            assert!(result.unwrap_err().0.contains("no alternative for tag"));
                        }
                    }
                    assert_eq!(rt.stack.top, 0);
                    assert!(rt.frames.is_empty());
                }
            }
        }
    }


    #[test]
    fn sparse_variables_keep_join_point_arguments_in_compact_frames() {
        fn sum(rt: &mut Rt<TestHost>, a: &[u64]) -> R<u64> {
            assert!(rt.stack.top < 12, "unused IR variable numbers must not reserve stack slots");
            assert_eq!(a[2], bx(0) as u64);
            Ok(a[0] + a[1])
        }
        let mut rt = Rt::new(TestHost);
        rt.prim("sparse_sum", sum, Own::Borrow);
        let add = ir(&mut rt, "sparse_sum", 3, vec![], vec![]);
        rt.fns[add as usize].kind = Kind::prim(sum, Own::Borrow);
        rt.entry[add as usize] = Entry::Slow;
        let f = ir(&mut rt, "sparse_arguments", 2, vec![], vec![]);
        let code = Code {
            params: vec![100_000, 400_000], nvars: 1_000_000,
            body: Block { instrs: vec![], term: Box::new(Term::Jmp(0,
                vec![Arg::Var(400_000), Arg::Var(100_000), Arg::Erased])) },
            jps: vec![JoinPoint {
                params: [250_000, 900_000, 42].map(|x| Param { x, borrow: true, ty: Ty::U64 }).to_vec(),
                body: Block {
                    instrs: vec![Instr::VDecl(700_000, Ty::U64, Expr::Fap(add,
                        vec![Arg::Var(250_000), Arg::Var(900_000), Arg::Var(42)]))],
                    term: Box::new(Term::Ret(Arg::Var(700_000))),
                },
            }],
        };
        let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
        rt.fns[f as usize].code = Some(p);
        rt.entry[f as usize] = Entry::Ir(p);
        assert_eq!(rt.call(f, &[17, 25]).unwrap(), 42);
        assert_eq!(rt.stack.top, 0);
    }

    #[test]
    fn functions_changed_is_sparse_and_fun_layout_stays_compact() {
        assert!(std::mem::size_of::<Fun<TestHost>>() <= 96, "Fun<H> grew to {} B", std::mem::size_of::<Fun<TestHost>>());
        let mut rt = Rt::new(TestHost);
        let a = ir(&mut rt, "CompactA", 1, vec![], vec![]);
        let b = ir(&mut rt, "CompactB", 1, vec![], vec![]);
        rt.fns.finish_imports();
        rt.compact_imported_index();
        assert!(rt.fns.changed.is_empty());
        assert!(rt.by_name.is_empty());
        assert_eq!(rt.find_str("CompactA"), Some(a));
        assert_eq!(rt.find_str("CompactB"), Some(b));
        // Updating compiled bytecode in an unshared directory writes in place without populating `changed`.
        let code = rt.fns[a as usize].code.unwrap();
        rt.fns.set_code(a as usize, code);
        assert!(rt.fns.changed.is_empty());
        // Mutating one imported function only populates that single key in `changed` and its bit.
        rt.fns[a as usize].code = None;
        assert_eq!(rt.fns.changed.len(), 1);
        assert!(rt.fns.is_changed(a as usize));
        assert!(!rt.fns.is_changed(b as usize));
    }

    #[test]
    fn fallback_and_call_ir_lazily_resolve_missing_head() {
        struct LazyHost { resolved: usize }
        impl Host for LazyHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
            fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
            fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
            fn resolve(rt: &mut Rt<Self>, f: u32) -> R<bool> {
                rt.host.resolved += 1;
                rt.fns[f as usize].head = Some(DeclHead::new(
                    rt.fns[f as usize].name(),
                    vec![Param { x: 0, borrow: true, ty: Ty::Object }],
                    Ty::Object,
                    None,
                ).into());
                let code = Code {
                    params: vec![0],
                    nvars: 1,
                    body: Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(0))) },
                    jps: vec![],
                };
                let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
                rt.fns[f as usize].code = Some(p);
                Ok(true)
            }
        }
        fn delegating_prim(rt: &mut Rt<LazyHost>, a: &[u64]) -> R<u64> {
            rt.fallback(a)
        }
        fn inspecting_prim(rt: &mut Rt<LazyHost>, a: &[u64]) -> R<u64> {
            rt.resolve_current_head()?;
            assert_eq!(rt.object_arg(a, 0).unwrap().unbox(), 49);
            rt.fallback(a)
        }
        let mut rt = Rt::new(LazyHost { resolved: 0 });
        rt.prim("Lazy.spec", delegating_prim, Own::Borrow);
        rt.prim("Lazy.inspect", inspecting_prim, Own::Borrow);
        let f = rt.fun_id_of(Obj::<crate::views::Name>::of_str("Lazy.spec").persist());
        assert!(rt.fns[f as usize].head.is_none());
        assert_eq!(rt.call(f, &[99]).unwrap(), 99);
        assert_eq!(rt.host.resolved, 1);
        assert!(rt.fns[f as usize].head.is_some());
        let g = rt.fun_id_of(Obj::<crate::views::Name>::of_str("Lazy.inspect").persist());
        assert!(rt.fns[g as usize].head.is_none());
        assert_eq!(rt.call(g, &[99]).unwrap(), 99);
        assert_eq!(rt.host.resolved, 2);
    }

    #[test]
    fn compact_fun_and_head_sizes() {
        assert!(std::mem::size_of::<Head>() <= 16);
        assert!(std::mem::size_of::<Option<Head>>() <= 16);
        assert!(std::mem::size_of::<Kind<TestHost>>() <= 16);
        assert!(std::mem::size_of::<Fun<TestHost>>() <= 72);
    }

    #[test]
    fn tail_apply_closure_survives_frame_overwrite() {
        struct DummyHost;
        impl Host for DummyHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
            fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
            fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
        }
        let mut rt = Rt::new(DummyHost);
        // Target IR function: `target(a, b) = b` (2 object parameters, arity 2).
        let target_name = Obj::<crate::views::Name>::of_str("Test.tailApTarget").persist();
        let target = rt.fun_id_of(target_name);
        rt.fns[target as usize].head = Some(DeclHead::new(
            target_name,
            vec![Param { x: 0, borrow: false, ty: Ty::Object }, Param { x: 1, borrow: false, ty: Ty::Object }],
            Ty::Object,
            None,
        ).into());
        let target_code = Code {
            params: vec![0, 1],
            nvars: 2,
            body: Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(1))) },
            jps: vec![],
        };
        let target_prog = Box::leak(Box::new(flatten(target, target_code, &|_| None)));
        rt.fns[target as usize].kind = Kind::Ir;
        rt.fns[target as usize].code = Some(target_prog);
        rt.entry[target as usize] = Entry::Ir(target_prog);

        // Caller IR function: `caller(x, c) = c x` (closure `c` lives in slot 1, which `target`'s 2nd arg overwrites).
        let caller_name = Obj::<crate::views::Name>::of_str("Test.tailApCaller").persist();
        let caller = rt.fun_id_of(caller_name);
        rt.fns[caller as usize].head = Some(DeclHead::new(
            caller_name,
            vec![Param { x: 0, borrow: false, ty: Ty::Object }, Param { x: 1, borrow: false, ty: Ty::Object }],
            Ty::Object,
            None,
        ).into());
        let caller_code = Code {
            params: vec![0, 1],
            nvars: 3,
            body: Block {
                instrs: vec![Instr::VDecl(2, Ty::Object, Expr::Ap(1, vec![Arg::Var(0)]))],
                term: Box::new(Term::Ret(Arg::Var(2))),
            },
            jps: vec![],
        };
        let caller_prog = Box::leak(Box::new(flatten(caller, caller_code, &|_| None)));
        rt.fns[caller as usize].kind = Kind::Ir;
        rt.fns[caller as usize].code = Some(caller_prog);
        rt.entry[caller as usize] = Entry::Ir(caller_prog);

        let closure = Obj::closure_of(target, 2, vec![Obj::scalar(11)]);
        let arg = Obj::scalar(42);
        let out = rt.call(caller, &[arg.into_raw() as u64, closure.into_raw() as u64]).unwrap();
        assert_eq!(out, Obj::scalar(42).into_raw() as u64);
    }

    #[test]
    fn find_str_matches_find_name() {
        struct DummyHost;
        impl Host for DummyHost {
            fn can_hold_local_handles(&self) -> bool { false }
            fn ext_tag(_: &mut Rt<Self>, _: Ref<'_>) -> R<usize> { unreachable!() }
            fn ext_proj<'a>(_: &mut Rt<Self>, _: Ref<'a>, _: usize) -> R<Ref<'a>> { unreachable!() }
            fn ext_sproj(_: &mut Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> R<u64> { unreachable!() }
        }
        let mut rt = Rt::new(DummyHost);
        let samples = [
            "",
            "Lean",
            "0",
            "42",
            "Lean.00",
            "_private.Lean.Namespace.0.Lean.namespacesExt",
            "a.b.c.123.d.e.f.g.h",
        ];
        let ids: Vec<u32> = samples.iter().map(|s| {
            let name = s.split('.').fold(Obj::<crate::views::Name>::anonymous_impl(), |n, c| match c.parse::<u64>() {
                Ok(k) => crate::name::mk_num(n, k),
                Err(_) => crate::name::mk_str(n, c),
            });
            rt.fun_id_of(name.borrow())
        }).collect();
        for (&s, &id) in samples.iter().zip(&ids) {
            assert_eq!(rt.find_str(s), Some(id), "lookup {s:?}");
        }
        assert_eq!(rt.find_str("Lean.0"), Some(ids[4]));
        assert_eq!(rt.find_str("Missing.Name"), None);
        assert_eq!(rt.find_str("Lean.Namespace"), None);
    }

    #[test]
    fn interp_array_set_and_get_oob_match_stock_stderr() {
        use crate::typed::Erased;
        thread_local! {
            static STDERR_LINES: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
            static PUT_ID: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
        }
        crate::prim! {
            fn mock_put_str(_rt, s: Obj, _w: Erased) -> Obj {
                STDERR_LINES.with(|lines| lines.borrow_mut().push(s.borrow().str().to_string()));
                Ok(Obj::ctor(0, [Obj::scalar(0), Obj::scalar(0)], 0))
            }
        }
        crate::prim! {
            fn mock_of_handle(_rt, _h: Obj) -> Obj {
                let put = Obj::closure_of(PUT_ID.with(|p| p.get()), 2, Vec::new());
                Ok(Obj::ctor(0, [Obj::scalar(0), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0), put], 0))
            }
        }
        crate::prim! {
            fn mock_set_if_in_bounds(_rt, _t: Erased, arr: Obj<crate::view::Array<Any>>, i: Ref, v: Obj) -> Obj<crate::view::Array<Any>> {
                Ok(arr.set(i.index(), v))
            }
        }

        let mut rt = Rt::new(TestHost);
        crate::externs::register(&mut rt);
        let put = mock_put_str::<TestHost>();
        rt.prim("Test.mockPutStr", put.imp, crate::interp::Own::Typed(put.sig));
        let of_h = mock_of_handle::<TestHost>();
        rt.prim("IO.FS.Stream.ofHandle", of_h.imp, crate::interp::Own::Typed(of_h.sig));
        let set_if = mock_set_if_in_bounds::<TestHost>();
        rt.prim("Array.setIfInBounds", set_if.imp, crate::interp::Own::Typed(set_if.sig));
        let intern_fn = |rt: &mut Rt<TestHost>, name: &str| rt.fun_id_of(Obj::<crate::views::Name>::of_str(name).persist());
        PUT_ID.with(|p| p.set(intern_fn(&mut rt, "Test.mockPutStr")));
        let of_h_name = Obj::<crate::views::Name>::of_str("IO.FS.Stream.ofHandle").persist();
        let of_h_id = rt.fun_id_of(of_h_name);
        rt.fns[of_h_id as usize].head = Some(DeclHead::new(
            of_h_name,
            vec![Param { x: 0, borrow: false, ty: Ty::Object }],
            Ty::Object,
            None,
        ).into());

        let bi_lookup = |rt: &Rt<TestHost>, id: u32| crate::prog::builtin(&rt.name_of(id));
        let install_wrapper = |rt: &mut Rt<TestHost>, wrapper: &str, callee: &str, params: Vec<Param>, args: Vec<Arg>| -> u32 {
            let cid = rt.fun_id_of(Obj::<crate::views::Name>::of_str(callee).persist());
            let wname = Obj::<crate::views::Name>::of_str(wrapper).persist();
            let wid = rt.fun_id_of(wname);
            let nvars = params.len() as u32 + 1;
            let pvars: Vec<u32> = (0..params.len() as u32).collect();
            rt.fns[wid as usize].head = Some(DeclHead::new(wname, params, Ty::Object, None).into());
            let code = Code {
                params: pvars,
                nvars,
                body: Block {
                    instrs: vec![Instr::VDecl(nvars - 1, Ty::Object, Expr::Fap(cid, args))],
                    term: Box::new(Term::Ret(Arg::Var(nvars - 1))),
                },
                jps: vec![],
            };
            let prog = Box::leak(Box::new(flatten(wid, code, &|id| bi_lookup(rt, id))));
            assert!(prog.ops.iter().any(|op| matches!(op, crate::prog::Op::Bi { .. })), "{wrapper} must lower to Op::Bi");
            rt.fns[wid as usize].kind = Kind::Ir;
            rt.fns[wid as usize].code = Some(prog);
            rt.entry[wid as usize] = Entry::Ir(prog);
            wid
        };

        let set_bang = install_wrapper(
            &mut rt, "Test.callSetBang", "Array.set!",
            vec![Param { x: 0, borrow: false, ty: Ty::Object }, Param { x: 1, borrow: true, ty: Ty::Object }, Param { x: 2, borrow: false, ty: Ty::Object }],
            vec![Arg::Erased, Arg::Var(0), Arg::Var(1), Arg::Var(2)],
        );
        let set_if_fn = install_wrapper(
            &mut rt, "Test.callSetIf", "Array.setIfInBounds",
            vec![Param { x: 0, borrow: false, ty: Ty::Object }, Param { x: 1, borrow: true, ty: Ty::Object }, Param { x: 2, borrow: false, ty: Ty::Object }],
            vec![Arg::Erased, Arg::Var(0), Arg::Var(1), Arg::Var(2)],
        );
        let get_owned = install_wrapper(
            &mut rt, "Test.callGetOwned", "Array.get!Internal",
            vec![Param { x: 0, borrow: true, ty: Ty::Object }, Param { x: 1, borrow: true, ty: Ty::Object }, Param { x: 2, borrow: true, ty: Ty::Object }],
            vec![Arg::Erased, Arg::Var(0), Arg::Var(1), Arg::Var(2)],
        );
        let get_borrowed = install_wrapper(
            &mut rt, "Test.callGetBorrowed", "Array.get!InternalBorrowed",
            vec![Param { x: 0, borrow: true, ty: Ty::Object }, Param { x: 1, borrow: true, ty: Ty::Object }, Param { x: 2, borrow: true, ty: Ty::Object }],
            vec![Arg::Erased, Arg::Var(0), Arg::Var(1), Arg::Var(2)],
        );

        let take_lines = || STDERR_LINES.with(|lines| std::mem::take(&mut *lines.borrow_mut()));
        let big = Obj::<crate::view::Nat>::of_big(num_bigint::BigInt::from(1u128 << 100)).erase();

        // 1. Array.set! in-bounds: updates silently.
        let _ = take_lines();
        let arr = Obj::array([Obj::string("a"), Obj::string("b")].into_iter());
        let out = obj_word(rt.call(set_bang, &[arr.into_raw() as u64, bx(1) as u64, Obj::string("c").into_raw() as u64]).unwrap());
        assert!(take_lines().is_empty());
        assert_eq!(out.borrow().array_get(1).str(), "c");
        drop(out);

        // 2. Array.set! OOB (small and big Nat): prints stock error, returns array unchanged, drops v.
        for idx_word in [bx(5) as u64, big.borrow().addr() as u64] {
            let _ = take_lines();
            let v_keep = Obj::string("dropme");
            let v_arg = v_keep.clone();
            let arr = Obj::array([Obj::string("a"), Obj::string("b")].into_iter());
            let out = obj_word(rt.call(set_bang, &[arr.into_raw() as u64, idx_word, v_arg.into_raw() as u64]).unwrap());
            assert_eq!(take_lines(), ["Error: index out of bounds\n"]);
            assert_eq!(out.borrow().array_size(), 2);
            assert_eq!(out.borrow().array_get(0).str(), "a");
            assert_eq!(out.borrow().array_get(1).str(), "b");
            assert_eq!(v_keep.borrow().ref_count(), 1, "OOB set! must drop v");
            drop(out);
        }

        // 3. Array.setIfInBounds OOB (small and big Nat): silent no-op, drops v.
        for idx_word in [bx(5) as u64, big.borrow().addr() as u64] {
            let _ = take_lines();
            let v_keep = Obj::string("dropme");
            let v_arg = v_keep.clone();
            let arr = Obj::array([Obj::string("a"), Obj::string("b")].into_iter());
            let out = obj_word(rt.call(set_if_fn, &[arr.into_raw() as u64, idx_word, v_arg.into_raw() as u64]).unwrap());
            assert!(take_lines().is_empty());
            assert_eq!(out.borrow().array_size(), 2);
            assert_eq!(v_keep.borrow().ref_count(), 1, "OOB setIfInBounds must drop v");
            drop(out);
        }

        // 4. Array.get!Internal and Array.get!InternalBorrowed OOB (small and big Nat): both print stock error.
        let arr = Obj::array([Obj::string("a"), Obj::string("b")].into_iter());
        let def = Obj::string("def");
        // In-bounds borrowed: silent and returns element without bumping RC.
        let _ = take_lines();
        let inb = rt.call(get_borrowed, &[def.borrow().addr() as u64, arr.borrow().addr() as u64, bx(1) as u64]).unwrap();
        assert!(take_lines().is_empty());
        assert_eq!(inb, arr.borrow().array_get(1).addr() as u64);
        assert_eq!(arr.borrow().array_get(1).ref_count(), 1);

        for idx_word in [bx(5) as u64, big.borrow().addr() as u64] {
            let _ = take_lines();
            let got = obj_word(rt.call(get_owned, &[def.borrow().addr() as u64, arr.borrow().addr() as u64, idx_word]).unwrap());
            assert_eq!(take_lines(), ["Error: index out of bounds\n"]);
            assert_eq!(got.borrow().str(), "def");
            drop(got);
            assert_eq!(def.borrow().ref_count(), 1);

            let _ = take_lines();
            let got_b = rt.call(get_borrowed, &[def.borrow().addr() as u64, arr.borrow().addr() as u64, idx_word]).unwrap();
            assert_eq!(take_lines(), ["Error: index out of bounds\n"]);
            assert_eq!(got_b, def.borrow().addr() as u64);
            assert_eq!(def.borrow().ref_count(), 1, "borrowed OOB get! must not bump default RC");
        }
    }

    #[test]
    fn compact_op_size_and_wide_fallback() {
        assert_eq!(std::mem::size_of::<Op>(), 16);
        let mut rt = Rt::new(TestHost);
        let f_name = Obj::<crate::views::Name>::of_str("Test.wideFallback").persist();
        let f = rt.fun_id_of(f_name);
        rt.fns[f as usize].head = Some(DeclHead::new(
            f_name,
            vec![Param { x: 0, borrow: false, ty: Ty::Object }],
            Ty::Object,
            None,
        ).into());
        // Put 65_540 distinct variables in an untaken branch first so `renumber` assigns indices > `u16::MAX`
        // to the taken branch, forcing `Op::Wide` for Ctor, Proj, Inc, Dec, Case, and Ret without running 65k ops.
        let pad = 65_540u32;
        let hi = pad + 1;
        let pad_instrs: Vec<Instr> = (1..=pad)
            .map(|v| Instr::VDecl(v, Ty::U64, Expr::Lit(Lit::Num(Obj::<crate::view::Nat>::small(0).persist()))))
            .collect();
        let code = Code {
            params: vec![0],
            nvars: hi + 4,
            jps: vec![],
            body: Block {
                instrs: vec![],
                term: Box::new(Term::Case(
                    Obj::<crate::views::Name>::anonymous_impl(),
                    0,
                    Ty::Object,
                    vec![
                        (Some(99), false, Block { instrs: pad_instrs, term: Box::new(Term::Ret(Arg::Var(0))) }),
                        (None, false, Block {
                            instrs: vec![
                                Instr::VDecl(hi, Ty::Object, Expr::Ctor(CtorInfo { cidx: 1, size: 1, usize: 0, ssize: 0 }, vec![Arg::Var(0)])),
                                Instr::VDecl(hi + 1, Ty::Object, Expr::Proj(0, hi)),
                                Instr::Inc(hi + 1, 1, false),
                                Instr::Dec(hi, 1, false),
                            ],
                            term: Box::new(Term::Case(
                                Obj::<crate::views::Name>::anonymous_impl(),
                                hi + 1,
                                Ty::Object,
                                vec![
                                    (Some(0), false, Block {
                                        instrs: vec![Instr::VDecl(hi + 2, Ty::Object, Expr::Lit(Lit::Num(Obj::<crate::view::Nat>::small(10).persist())))],
                                        term: Box::new(Term::Ret(Arg::Var(hi + 2))),
                                    }),
                                    (None, false, Block {
                                        instrs: vec![Instr::VDecl(hi + 3, Ty::Object, Expr::Lit(Lit::Num(Obj::<crate::view::Nat>::small(20).persist())))],
                                        term: Box::new(Term::Ret(Arg::Var(hi + 3))),
                                    }),
                                ],
                            )),
                        }),
                    ],
                )),
            },
        };
        let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
        assert!(p.ops.iter().any(|op| matches!(op, Op::Wide { .. })));
        assert!(!p.wide.is_empty());
        rt.fns[f as usize].kind = Kind::Ir;
        rt.fns[f as usize].code = Some(p);
        rt.entry[f as usize] = Entry::Ir(p);

        assert_eq!(rt.call(f, &[Obj::scalar(0).into_raw() as u64]).unwrap(), Obj::scalar(10).into_raw() as u64);
        assert_eq!(rt.call(f, &[Obj::scalar(7).into_raw() as u64]).unwrap(), Obj::scalar(20).into_raw() as u64);
    }

    #[test]
    fn compact_case_ctor_move_ops_and_prepared_roundtrip() {
        // 1. Compact `Case2U` (exhaustive 2-way scalar case) traps on tag >= 2, and `CtorRet2`/`Move2Jump` work.
        let mut rt = Rt::new(TestHost);
        let f_name = Obj::<crate::views::Name>::of_str("Test.compactCase2U").persist();
        let f = rt.fun_id_of(f_name);
        rt.fns[f as usize].head = Some(DeclHead::new(
            f_name,
            vec![Param { x: 0, borrow: false, ty: Ty::U8 }],
            Ty::Object,
            None,
        ).into());
        let code = Code {
            params: vec![0],
            nvars: 6,
            jps: vec![JoinPoint {
                params: vec![Param { x: 1, borrow: false, ty: Ty::Object }, Param { x: 2, borrow: false, ty: Ty::Object }],
                body: Block {
                    instrs: vec![Instr::VDecl(5, Ty::Object, Expr::Ctor(CtorInfo { cidx: 0, size: 2, usize: 0, ssize: 0 }, vec![Arg::Var(1), Arg::Var(2)]))],
                    term: Box::new(Term::Ret(Arg::Var(5))),
                },
            }],
            body: Block {
                instrs: vec![
                    Instr::VDecl(3, Ty::Object, Expr::Lit(Lit::Num(Obj::<crate::view::Nat>::small(11).persist()))),
                    Instr::VDecl(4, Ty::Object, Expr::Lit(Lit::Num(Obj::<crate::view::Nat>::small(22).persist()))),
                ],
                term: Box::new(Term::Case(
                    Obj::<crate::views::Name>::anonymous_impl(),
                    0,
                    Ty::U8,
                    vec![
                        (Some(0), false, Block { instrs: vec![], term: Box::new(Term::Jmp(0, vec![Arg::Var(3), Arg::Var(4)])) }),
                        (Some(1), false, Block { instrs: vec![], term: Box::new(Term::Jmp(0, vec![Arg::Var(4), Arg::Var(3)])) }),
                    ],
                )),
            },
        };
        let p = Box::leak(Box::new(flatten(f, code, &|_| None)));
        assert!(p.ops.iter().any(|op| matches!(op, Op::Case2U { .. })));
        assert!(p.ops.iter().any(|op| matches!(op, Op::Move2Jump { .. })));
        assert!(p.ops.iter().any(|op| matches!(op, Op::CtorRet2 { .. })));
        rt.fns[f as usize].kind = Kind::Ir;
        rt.fns[f as usize].code = Some(p);
        rt.entry[f as usize] = Entry::Ir(p);

        let r0 = obj_word(rt.call(f, &[0]).unwrap());
        assert_eq!(r0.borrow().ctor_fields().unwrap()[0].unbox(), 11);
        assert_eq!(r0.borrow().ctor_fields().unwrap()[1].unbox(), 22);
        let r1 = obj_word(rt.call(f, &[1]).unwrap());
        assert_eq!(r1.borrow().ctor_fields().unwrap()[0].unbox(), 22);
        assert_eq!(r1.borrow().ctor_fields().unwrap()[1].unbox(), 11);
        assert!(rt.call(f, &[2]).is_err());

        // 2. Prepared store round-trip patches function IDs inside `BiCase`, `TailAdd`, and `Op::Wide` (`WideOp::Fap`).
        #[cfg(not(feature = "rc-check"))]
        {
            let dir = std::env::temp_dir().join(format!("leap-prep-compact-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            let dummy = Obj::ctor(0, [], 0).persist();
            let begin = dummy.addr();
            let mk_img = || vec![crate::prepared::PreparedImage { name: "Mod".into(), begin, size: 64, hash: [7u8; 32] }];

            let build_prog = |rt: &mut Rt<TestHost>, id_name: &str, f_name_str: &str, hi_var: u32| -> (u32, Prog) {
                let id_n = Obj::<crate::views::Name>::of_str(id_name).persist();
                let id_f = rt.fun_id_of(id_n);
                rt.fns[id_f as usize].head = Some(DeclHead::new(
                    id_n,
                    vec![Param { x: 0, borrow: false, ty: Ty::U64 }],
                    Ty::U64,
                    None,
                ).into());
                let id_prog = Box::leak(Box::new(flatten(
                    id_f,
                    Code { params: vec![0], nvars: 1, jps: vec![], body: Block { instrs: vec![], term: Box::new(Term::Ret(Arg::Var(0))) } },
                    &|_| None,
                )));
                rt.fns[id_f as usize].kind = Kind::Ir;
                rt.fns[id_f as usize].code = Some(id_prog);
                rt.entry[id_f as usize] = Entry::Ir(id_prog);

                let lt_f = rt.fun_id_of(Obj::<crate::views::Name>::of_str("UInt64.decLt").persist());
                let add_f = rt.fun_id_of(Obj::<crate::views::Name>::of_str("UInt64.add").persist());

                let f_n = Obj::<crate::views::Name>::of_str(f_name_str).persist();
                let f = rt.fun_id_of(f_n);
                let decl_head = DeclHead::new(
                    f_n,
                    vec![Param { x: 0, borrow: false, ty: Ty::U64 }, Param { x: 1, borrow: false, ty: Ty::U64 }],
                    Ty::U64,
                    None,
                );
                let mut packed = Vec::new();
                decl_head.pack(&mut packed);
                let leaked: &'static [u8] = Box::leak(packed.into_boxed_slice());
                let table = register_packed_signatures(leaked);
                rt.fns[f as usize].head = Some(Head::from_image_packed(dummy, table, 0));

                // `loop i n`: if `i < n` then `loop (i + 1) n` (`BiCase` + `TailAdd`) else `id_f i` (`WideOp::Fap`).
                // An untaken inner branch defines 65_540 variables first so `hi_var` renumbers past `u16::MAX`.
                let pad_instrs: Vec<Instr> = (6..hi_var)
                    .map(|v| Instr::VDecl(v, Ty::U64, Expr::Lit(Lit::Num(Obj::<crate::view::Nat>::small(0).persist()))))
                    .collect();
                let code = Code {
                    params: vec![0, 1],
                    nvars: hi_var + 2,
                    jps: vec![],
                    body: Block {
                        instrs: vec![Instr::VDecl(2, Ty::U8, Expr::Fap(lt_f, vec![Arg::Var(0), Arg::Var(1)]))],
                        term: Box::new(Term::Case(
                            Obj::<crate::views::Name>::anonymous_impl(),
                            2,
                            Ty::U8,
                            vec![
                                (Some(1), false, Block {
                                    instrs: vec![
                                        Instr::VDecl(3, Ty::U64, Expr::Lit(Lit::Num(Obj::<crate::view::Nat>::small(1).persist()))),
                                        Instr::VDecl(4, Ty::U64, Expr::Fap(add_f, vec![Arg::Var(0), Arg::Var(3)])),
                                        Instr::VDecl(5, Ty::U64, Expr::Fap(f, vec![Arg::Var(4), Arg::Var(1)])),
                                    ],
                                    term: Box::new(Term::Ret(Arg::Var(5))),
                                }),
                                (Some(0), false, Block {
                                    instrs: vec![],
                                    term: Box::new(Term::Case(
                                        Obj::<crate::views::Name>::anonymous_impl(),
                                        2,
                                        Ty::U8,
                                        vec![
                                            (Some(9), false, Block { instrs: pad_instrs, term: Box::new(Term::Ret(Arg::Var(0))) }),
                                            (None, false, Block {
                                                instrs: vec![Instr::VDecl(hi_var, Ty::U64, Expr::Fap(id_f, vec![Arg::Var(0)]))],
                                                term: Box::new(Term::Ret(Arg::Var(hi_var))),
                                            }),
                                        ],
                                    )),
                                }),
                            ],
                        )),
                    },
                };
                let p = flatten(f, code, &|g| {
                    if g == lt_f { Some(Bi::Lt(64)) } else if g == add_f { Some(Bi::Add(64)) } else { None }
                });
                (f, p)
            };

            let mut rt1 = Rt::new(TestHost);
            rt1.open_prepared(dir.clone(), mk_img());
            let (f1, p1) = build_prog(&mut rt1, "Test.prepId", "Test.prepLoop", 70_000);
            assert!(p1.ops.iter().any(|op| matches!(op, Op::BiCase { .. })));
            assert!(p1.ops.iter().any(|op| matches!(op, Op::TailAdd { .. })));
            assert!(p1.ops.iter().any(|op| matches!(op, Op::Wide { .. })));
            rt1.record_prepared(f1, &p1, &[], &[], &[]);
            rt1.save_prepared();

            // Reload in a fresh `Rt` where extra names shift every function ID.
            let mut rt2 = Rt::new(TestHost);
            for k in 0..10 {
                rt2.fun_id_of(Obj::<crate::views::Name>::of_str(&format!("Test.shift{k}")).persist());
            }
            rt2.open_prepared(dir.clone(), mk_img());
            let (f2, _) = build_prog(&mut rt2, "Test.prepId", "Test.prepLoop", 70_000);
            assert_ne!(f1, f2);
            let loaded = Box::leak(Box::new(rt2.prepared_code(f2).expect("prepared hit")));
            assert!(loaded.ops.iter().any(|op| matches!(op, Op::BiCase { .. })));
            assert!(loaded.ops.iter().any(|op| matches!(op, Op::TailAdd { .. })));
            assert!(loaded.ops.iter().any(|op| matches!(op, Op::Wide { .. })));
            rt2.fns[f2 as usize].kind = Kind::Ir;
            rt2.fns[f2 as usize].code = Some(loaded);
            rt2.entry[f2 as usize] = Entry::Ir(loaded);
            assert_eq!(rt2.call(f2, &[0, 5]).unwrap(), 5);
            let _ = std::fs::remove_dir_all(&dir);
        }
    }

}

/// `lean_apply_n` from C code that this runtime called ([`Rt::call_foreign`]): `c` and `args` owned.
///
/// # Safety
/// `rt` must point to the active `Rt<H>`, and `c` and every element of `args` must be owned Lean values.
unsafe fn apply_from_c<H: Host>(rt: *mut (), c: O, args: &[O]) -> R<O> {
    // SAFETY: caller guarantees `rt`, `c`, and `args` satisfy the C ABI ownership contract; `O` and `u64` share layout.
    unsafe {
        let words = std::slice::from_raw_parts(args.as_ptr() as *const u64, args.len());
        (*(rt as *mut Rt<H>)).apply_words(Obj::from_word(c as u64), words).map(Obj::into_raw)
    }
}

/// Call, for C code, the declaration named by `name` (`native::encode_name`'s bytes): an `@[export]` one, whose C
/// definition passes the C caller's arguments as the declaration's parameters take them.
///
/// # Safety
/// `rt` must point to the active `Rt<H>`, `name` must point to an encoded name buffer, and `args` must match the target's ABI.
unsafe fn call_export_from_c<H: Host>(rt: *mut (), name: *const u8, args: &[u64]) -> R<u64> {
    // SAFETY: caller guarantees `rt` points to the active `Rt<H>`.
    let rt = unsafe { &mut *(rt as *mut Rt<H>) };
    // SAFETY: the caller's: C code passes the encoding of a name.
    let bytes = unsafe { crate::native::encoded_at(name) };
    let Some(f) = rt.find_encoded(bytes) else {
        let what = crate::name::to_string(crate::native::decode_name(bytes));
        return trap(format!("C code called {what}, an `@[export]` declaration of no module this process imported"));
    };
    rt.call(f, args)
}

