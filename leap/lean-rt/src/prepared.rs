//! Prepared code kept across runs: the form the interpreter runs a function in ([`Prog`]: decoded, inlined and
//! flattened), stored per module so that preparing a function's code happens once per content, not on its first call
//! in every run.
//!
//! A module's store is a file in the store's directory, named by the hash of the runtime's preparation code and
//! registrations ([`Rt::open_prepared`]), the module's name and the hash of its IR image. It holds the images its
//! entries depend on (their literals', their callees' and those whose bodies they inlined) with their hashes, and is
//! used unless one of them is loaded with another hash (an entry reading a literal of an image the process has not
//! loaded stays unused); the callee names its entries refer to; and an entry per
//! function: its `Prog` with what refers to the process replaced: function ids by indices of callee names, case tables
//! by operation indices, and literal objects by an image and an offset in it. The file's images are checked and its
//! names resolved once per process; an entry is decoded when its function first runs. A function whose code is not in
//! the store is prepared as before, and its entry is written by [`Rt::save_prepared`].
#![forbid(unsafe_code)]
use crate::interp::{Host, Rt};
use crate::ir::*;
use crate::native::encode_name;
use crate::prog::*;
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};

/// A module's IR image as the runtime loaded it.
pub struct PreparedImage {
    pub name: String,
    pub begin: usize,
    pub size: usize,
    pub hash: [u8; 32],
}

/// A function's prepared code, its images and callees by index in its file's tables.
#[derive(Serialize, Deserialize)]
struct Entry {
    /// The callees the function's own body names (their externs are reached when it is prepared).
    decoded: Vec<u32>,
    /// Literal objects: an image and an offset in it.
    lits: Vec<(u32, u64)>,
    /// Literal words in the operations: operation index, which word of it, literal.
    vals: Vec<(u32, u8, u32)>,
    /// The operations, their function ids being callee indices.
    ops: Vec<Op>,
    args: Vec<u32>,
    tables: Vec<u32>,
    wide: Vec<WideOp>,
    nvars: u32,
    np: u32,
    erased: bool,
}

const FILE_MAGIC: &[u8; 4] = b"LPR1";

/// A module's file.
#[derive(Default)]
struct File {
    images: Vec<(String, [u8; 32])>,
    /// Callee names, as `native::encode_name` encodes them.
    names: Vec<Vec<u8>>,
    /// Each function's serialized [`Entry`], by encoded function name.
    entries: Vec<(Vec<u8>, Vec<u8>)>,
}

fn read_u32(buf: &[u8], pos: &mut usize) -> Option<u32> {
    let end = pos.checked_add(4)?;
    let bytes: [u8; 4] = buf.get(*pos..end)?.try_into().ok()?;
    *pos = end;
    Some(u32::from_le_bytes(bytes))
}

fn read_range(buf: &[u8], pos: &mut usize) -> Option<(u32, u32)> {
    let len = read_u32(buf, pos)? as usize;
    let start = *pos;
    let end = start.checked_add(len)?;
    if end > buf.len() { return None; }
    *pos = end;
    Some((u32::try_from(start).ok()?, u32::try_from(end).ok()?))
}

fn push_bytes(out: &mut Vec<u8>, b: &[u8]) {
    out.extend_from_slice(&(b.len() as u32).to_le_bytes());
    out.extend_from_slice(b);
}

impl File {
    fn encode(&self) -> Vec<u8> {
        let cap = 16
            + self.images.iter().map(|(n, _)| 4 + n.len() + 32).sum::<usize>()
            + self.names.iter().map(|n| 4 + n.len()).sum::<usize>()
            + self.entries.iter().map(|(k, v)| 8 + k.len() + v.len()).sum::<usize>();
        let mut out = Vec::with_capacity(cap);
        out.extend_from_slice(FILE_MAGIC);
        out.extend_from_slice(&(self.images.len() as u32).to_le_bytes());
        for (name, hash) in &self.images {
            push_bytes(&mut out, name.as_bytes());
            out.extend_from_slice(hash);
        }
        out.extend_from_slice(&(self.names.len() as u32).to_le_bytes());
        for name in &self.names {
            push_bytes(&mut out, name);
        }
        out.extend_from_slice(&(self.entries.len() as u32).to_le_bytes());
        for (k, v) in &self.entries {
            push_bytes(&mut out, k);
            push_bytes(&mut out, v);
        }
        out
    }

    fn decode(buf: &[u8]) -> Option<Self> {
        if buf.get(..4) != Some(FILE_MAGIC.as_slice()) { return None; }
        let mut pos = 4;
        let n_images = read_u32(buf, &mut pos)? as usize;
        let mut images = Vec::with_capacity(n_images.min(4096));
        for _ in 0..n_images {
            let (s, e) = read_range(buf, &mut pos)?;
            let name = std::str::from_utf8(&buf[s as usize..e as usize]).ok()?.to_owned();
            let h_end = pos.checked_add(32)?;
            let hash: [u8; 32] = buf.get(pos..h_end)?.try_into().ok()?;
            pos = h_end;
            images.push((name, hash));
        }
        let n_names = read_u32(buf, &mut pos)? as usize;
        let mut names = Vec::with_capacity(n_names.min(65536));
        for _ in 0..n_names {
            let (s, e) = read_range(buf, &mut pos)?;
            names.push(buf[s as usize..e as usize].to_vec());
        }
        let n_entries = read_u32(buf, &mut pos)? as usize;
        let mut entries = Vec::with_capacity(n_entries.min(65536));
        for _ in 0..n_entries {
            let (ks, ke) = read_range(buf, &mut pos)?;
            let (vs, ve) = read_range(buf, &mut pos)?;
            entries.push((buf[ks as usize..ke as usize].to_vec(), buf[vs as usize..ve as usize].to_vec()));
        }
        (pos == buf.len()).then_some(Self { images, names, entries })
    }
}

/// A module's file as the process uses it, backed directly by the raw file bytes without per-entry copies.
struct Loaded {
    raw: Vec<u8>,
    /// Where each of the file's images is mapped (`None` for one this process has not loaded); `None` when one of them is
    /// loaded with another hash than the file's.
    begins: Option<Vec<Option<usize>>>,
    names: Vec<(u32, u32)>,
    /// The function ids of `names`, once resolved.
    fids: Vec<u32>,
    /// Sorted `(key_range, val_range)` slices into `raw`; `val_range = (0, 0)` once decoded.
    entries: Vec<((u32, u32), (u32, u32))>,
}

impl Loaded {
    fn empty() -> Self {
        Self { raw: Vec::new(), begins: Some(Vec::new()), names: Vec::new(), fids: Vec::new(), entries: Vec::new() }
    }

    fn parse(raw: Vec<u8>, by_name: &FxHashMap<String, u32>, images: &[PreparedImage]) -> Option<Self> {
        if raw.get(..4) != Some(FILE_MAGIC.as_slice()) { return None; }
        let mut pos = 4;
        let n_images = read_u32(&raw, &mut pos)? as usize;
        let mut begins_ok = true;
        let mut begins = Vec::with_capacity(n_images.min(4096));
        for _ in 0..n_images {
            let (s, e) = read_range(&raw, &mut pos)?;
            let name = std::str::from_utf8(&raw[s as usize..e as usize]).ok()?;
            let h_end = pos.checked_add(32)?;
            let hash = raw.get(pos..h_end)?;
            pos = h_end;
            if begins_ok {
                match by_name.get(name) {
                    None => begins.push(None),
                    Some(&j) if images[j as usize].hash == hash => begins.push(Some(images[j as usize].begin)),
                    Some(_) => begins_ok = false,
                }
            }
        }
        if !begins_ok {
            return Some(Self { raw: Vec::new(), begins: None, names: Vec::new(), fids: Vec::new(), entries: Vec::new() });
        }
        let n_names = read_u32(&raw, &mut pos)? as usize;
        let mut names = Vec::with_capacity(n_names.min(65536));
        for _ in 0..n_names {
            names.push(read_range(&raw, &mut pos)?);
        }
        let n_entries = read_u32(&raw, &mut pos)? as usize;
        let mut entries = Vec::with_capacity(n_entries.min(65536));
        for _ in 0..n_entries {
            let kr = read_range(&raw, &mut pos)?;
            let vr = read_range(&raw, &mut pos)?;
            entries.push((kr, vr));
        }
        if pos != raw.len() { return None; }
        let fids = vec![UNRESOLVED; names.len()];
        Some(Self { raw, begins: Some(begins), names, fids, entries })
    }
}

const UNRESOLVED: u32 = u32::MAX;

/// A function prepared in this run, with its images and callees as the process numbers them.
struct Pending {
    name: Vec<u8>,
    images: Vec<u32>,
    callees: Vec<u32>,
    entry: Entry,
}

const MAX_OPEN_PREP_FILES: usize = 16;

pub(crate) struct Store {
    dir: std::path::PathBuf,
    fingerprint: [u8; 32],
    /// The loaded images, by address.
    images: Vec<PreparedImage>,
    by_name: FxHashMap<String, u32>,
    /// Each image's file, once read (bounded to [`MAX_OPEN_PREP_FILES`] live buffers).
    files: Vec<Option<Loaded>>,
    /// FIFO eviction queue of image indices currently populated in `files`.
    loaded_order: std::collections::VecDeque<u32>,
    /// The functions prepared in this run, by image.
    pending: FxHashMap<u32, Vec<Pending>>,
    /// Functions whose code came from the store, and functions prepared and recorded.
    hits: usize,
    recorded: usize,
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

impl Store {
    fn image_of(&self, a: usize) -> Option<u32> {
        let i = self.images.partition_point(|m| m.begin <= a);
        let m = self.images.get(i.checked_sub(1)?)?;
        (a < m.begin + m.size).then_some(i as u32 - 1)
    }

    fn path(&self, i: u32) -> std::path::PathBuf {
        let m = &self.images[i as usize];
        let mut h = blake3::Hasher::new();
        h.update(&self.fingerprint);
        h.update(m.name.as_bytes());
        h.update(&m.hash);
        self.dir.join(format!("{}.prep", hex(&h.finalize().as_bytes()[..16])))
    }

    fn read(&self, i: u32) -> File {
        std::fs::read(self.path(i)).ok().and_then(|b| File::decode(&b)).unwrap_or_default()
    }

    fn loaded(&mut self, i: u32) -> &mut Loaded {
        if self.files[i as usize].is_none() {
            while self.loaded_order.len() >= MAX_OPEN_PREP_FILES {
                if let Some(evict) = self.loaded_order.pop_front() {
                    self.files[evict as usize] = None;
                }
            }
            let loaded = std::fs::read(self.path(i)).ok()
                .and_then(|raw| Loaded::parse(raw, &self.by_name, &self.images))
                .unwrap_or_else(Loaded::empty);
            self.files[i as usize] = Some(loaded);
            self.loaded_order.push_back(i);
        }
        self.files[i as usize].as_mut().unwrap()
    }
}

/// Visit every function id stored in `ops`, `args` (`TailAdd`), `tables` (`BiCase`), and `wide`.
fn visit_fids_mut(ops: &mut [Op], args: &mut [u32], tables: &mut [u32], wide: &mut [WideOp], mut visit: impl FnMut(&mut u32)) {
    for op in ops {
        match op {
            Op::Fap { f, .. } | Op::IncFap { f, .. } | Op::Pap { f, .. } | Op::Constant { f, .. }
            | Op::Bi { f, .. } | Op::RefRead { f, .. } | Op::RefWrite { f, .. }
            | Op::ArrayGet { f, .. } | Op::Bi2 { f, .. } | Op::Tail { f, .. } => visit(f),
            Op::BiCase { t, .. } => visit(&mut tables[*t as usize + 2]),
            Op::TailAdd { a, n, .. } => visit(&mut args[*a as usize + 2 * (*n as usize)]),
            Op::Wide { idx } => match &mut wide[*idx as usize] {
                WideOp::Fap { f, .. } | WideOp::Pap { f, .. } | WideOp::Tail { f, .. }
                | WideOp::Constant { f, .. } | WideOp::Bi { f, .. } => visit(f),
                _ => {}
            },
            _ => {}
        }
    }
}

/// The relocatable 64-bit literal word of operation `op` (and `wide`), if any.
fn val_of_mut<'a>(op: &'a mut Op, wide: &'a mut [WideOp]) -> Option<&'a mut u64> {
    match op {
        Op::Val { v, .. } | Op::ValRet { v } => Some(v),
        Op::Wide { idx } => match &mut wide[*idx as usize] {
            WideOp::Val { v, .. } => Some(v),
            _ => None,
        },
        _ => None,
    }
}

/// The addresses of the literal objects of a decoded body.
pub(crate) fn literals(code: &Code) -> Vec<usize> {
    fn block(b: &Block, out: &mut Vec<usize>) {
        for i in &b.instrs {
            if let Instr::VDecl(_, _, Expr::Lit(l)) = i
                && !l.object().is_scalar()
            {
                out.push(l.object().addr());
            }
        }
        if let Term::Case(_, _, _, alts) = &*b.term {
            for (_, _, b) in alts {
                block(b, out);
            }
        }
    }
    let mut out = Vec::new();
    block(&code.body, &mut out);
    for j in &code.jps {
        block(&j.body, &mut out);
    }
    out
}

/// The index of `x` in `table`, appended if absent.
fn index_of<T: PartialEq>(table: &mut Vec<T>, x: T) -> u32 {
    match table.iter().position(|y| *y == x) {
        Some(k) => k as u32,
        None => {
            table.push(x);
            table.len() as u32 - 1
        }
    }
}

impl<H: Host> Rt<H> {
    /// Keep prepared code in `dir` for the functions of `images`. Call after the host's registrations.
    pub fn open_prepared(&mut self, dir: std::path::PathBuf, mut images: Vec<PreparedImage>) {
        if cfg!(feature = "rc-check") {
            return;
        }
        let _ = std::fs::create_dir_all(&dir);
        let mut h = blake3::Hasher::new();
        for src in [include_str!("prog.rs"), include_str!("inline.rs"), include_str!("ir.rs"), include_str!("interp.rs"), include_str!("prepared.rs"), include_str!("view.rs"), include_str!("views.rs")] {
            h.update(src.as_bytes());
        }
        for r in self.registrations() {
            h.update(r.as_bytes());
            h.update(b"\n");
        }
        // Prepared code inlines only callees without native code (`Rt::inline_body`).
        h.update(&[self.native.is_some() as u8]);
        images.sort_by_key(|m| m.begin);
        let by_name = images.iter().enumerate().map(|(i, m)| (m.name.clone(), i as u32)).collect();
        let n = images.len();
        self.prepared = Some(Box::new(Store {
            dir, fingerprint: *h.finalize().as_bytes(), images, by_name, files: (0..n).map(|_| None).collect(),
            loaded_order: std::collections::VecDeque::with_capacity(MAX_OPEN_PREP_FILES),
            pending: FxHashMap::default(), hits: 0, recorded: 0,
        }));
    }

    /// The image of `f`'s declaration.
    fn prepared_image(&self, f: u32) -> Option<u32> {
        let st = self.prepared.as_ref()?;
        st.image_of(self.fns[f as usize].head.as_ref()?.source_addr())
    }

    /// `f`'s code from the store, if it has it for the images loaded.
    pub(crate) fn prepared_code(&mut self, f: u32) -> Option<Prog> {
        if self.trace || self.profile.is_some() {
            return None;
        }
        let i = self.prepared_image(f)?;
        let key = encode_name(self.fns[f as usize].name());
        let file = self.prepared.as_mut()?.loaded(i);
        let begins = file.begins.as_ref()?;
        let idx = file.entries.binary_search_by(|&(kr, _)| {
            file.raw[kr.0 as usize..kr.1 as usize].cmp(&key)
        }).ok()?;
        let (vs, ve) = file.entries[idx].1;
        if vs == ve { return None; }
        file.entries[idx].1 = (0, 0);
        let e: Entry = bincode::deserialize(&file.raw[vs as usize..ve as usize]).ok()?;
        let lits: Vec<u64> = e.lits.iter().map(|&(d, off)| begins[d as usize].map(|b| (b + off as usize) as u64)).collect::<Option<_>>()?;
        let mut ops = e.ops;
        let mut args = e.args;
        let mut tables = e.tables;
        let mut wide = e.wide;
        for &(k, _w, l) in &e.vals {
            if let Some(v) = val_of_mut(&mut ops[k as usize], &mut wide) {
                *v = lits[l as usize];
            }
        }
        visit_fids_mut(&mut ops, &mut args, &mut tables, &mut wide, |g| {
            *g = self.prepared_fid(i, *g);
        });
        for &k in &e.decoded {
            let g = self.prepared_fid(i, k);
            let callee = &self.fns[g as usize];
            if callee.kind.is_prim() && callee.head.as_ref().is_some_and(|h| h.is_extern()) {
                self.externs_reached.insert(g);
            }
        }
        self.prepared.as_mut().unwrap().hits += 1;
        Some(Prog { ops, args, tables, wide, nvars: e.nvars, np: e.np, erased: e.erased })
    }

    /// The function id of callee `k` of image `i`'s file, resolved on first use.
    fn prepared_fid(&mut self, i: u32, k: u32) -> u32 {
        let file = self.prepared.as_mut().unwrap().files[i as usize].as_mut().unwrap();
        let f = file.fids[k as usize];
        if f != UNRESOLVED {
            return f;
        }
        let (ns, ne) = file.names[k as usize];
        let n = crate::native::decode_name_obj(&file.raw[ns as usize..ne as usize]);
        let f = match self.find_name(n.borrow()) {
            Some(f) => f,
            None => self.fun_id_of(n.borrow()),
        };
        self.prepared.as_mut().unwrap().files[i as usize].as_mut().unwrap().fids[k as usize] = f;
        f
    }

    /// Record `f`'s prepared code `p`, whose own body named `decoded`, inlined the bodies of `inlined` and has the
    /// literal objects `lits`, to be written by [`Rt::save_prepared`]. A learning process records none: its zygote
    /// prepares the functions it learned and records them.
    pub(crate) fn record_prepared(&mut self, f: u32, p: &Prog, decoded: &[u32], inlined: &[u32], lits: &[usize]) {
        if self.trace || self.profile.is_some() || self.learning.is_some() {
            return;
        }
        let Some(i) = self.prepared_image(f) else { return };
        let mut ops = p.ops.clone();
        let mut args = p.args.clone();
        let mut tables = p.tables.clone();
        let mut wide = p.wide.clone();
        let mut callees: Vec<u32> = Vec::new();
        let mut index: FxHashMap<u32, u32> = FxHashMap::default();
        let mut callee = |g: u32, callees: &mut Vec<u32>| *index.entry(g).or_insert_with(|| {
            callees.push(g);
            callees.len() as u32 - 1
        });
        visit_fids_mut(&mut ops, &mut args, &mut tables, &mut wide, |g| {
            *g = callee(*g, &mut callees);
        });
        let decoded: Vec<u32> = decoded.iter().map(|&g| callee(g, &mut callees)).collect();
        let st = self.prepared.as_ref().unwrap();
        let mut images: Vec<u32> = vec![i];
        for &g in callees.iter().chain(inlined) {
            if let Some(h) = &self.fns[g as usize].head
                && let Some(j) = st.image_of(h.source_addr())
            {
                index_of(&mut images, j);
            }
        }
        let mut lit_rows = Vec::new();
        for &o in lits {
            let Some(j) = st.image_of(o) else { return };
            lit_rows.push((index_of(&mut images, j), (o - st.images[j as usize].begin) as u64));
        }
        let lit_index: FxHashMap<u64, u32> = lits.iter().enumerate().map(|(l, &o)| (o as u64, l as u32)).collect();
        let mut vals = Vec::new();
        for (k, op) in ops.iter_mut().enumerate() {
            if let Some(v) = val_of_mut(op, &mut wide)
                && let Some(&l) = lit_index.get(v)
            {
                vals.push((k as u32, 0, l));
                *v = 0;
            }
        }
        let entry = Entry { decoded, lits: lit_rows, vals, ops, args, tables, wide, nvars: p.nvars, np: p.np, erased: p.erased };
        let pending = Pending { name: encode_name(self.fns[f as usize].name()), images, callees, entry };
        let st = self.prepared.as_mut().unwrap();
        st.recorded += 1;
        st.pending.entry(i).or_default().push(pending);
    }

    /// Write the code prepared in this run to the store: each module's file gets this run's entries, its tables
    /// extended with their images and callees.
    pub fn save_prepared(&mut self) {
        let Some(mut pending) = self.prepared.as_mut().map(|st| std::mem::take(&mut st.pending)) else { return };
        for (i, new) in pending.drain() {
            let st = self.prepared.as_ref().unwrap();
            // Processes finishing together merge into one file: each reads, merges and writes it holding its lock, so
            // that none drops what another added meanwhile.
            let lock = std::fs::File::create(st.path(i).with_extension("lock")).ok();
            if let Some(l) = &lock {
                let _ = l.lock();
            }
            let mut file = st.read(i);
            // A file written for other versions of the images it depends on starts over; one this process has not loaded
            // keeps the entries of the processes that have.
            if file.images.iter().any(|(n, h)| st.by_name.get(n).is_some_and(|&j| st.images[j as usize].hash != *h)) {
                file = File::default();
            }
            let mut entries: FxHashMap<Vec<u8>, Vec<u8>> = std::mem::take(&mut file.entries).into_iter().collect();
            let mut name_index: FxHashMap<Vec<u8>, u32> = file.names.iter().enumerate().map(|(k, n)| (n.clone(), k as u32)).collect();
            for mut p in new {
                let images: Vec<u32> = p.images.iter().map(|&j| {
                    let m = &st.images[j as usize];
                    index_of(&mut file.images, (m.name.clone(), m.hash))
                }).collect();
                let names: Vec<u32> = p.callees.iter().map(|&g| {
                    let n = encode_name(self.fns[g as usize].name());
                    *name_index.entry(n.clone()).or_insert_with(|| {
                        file.names.push(n);
                        file.names.len() as u32 - 1
                    })
                }).collect();
                visit_fids_mut(&mut p.entry.ops, &mut p.entry.args, &mut p.entry.tables, &mut p.entry.wide, |g| {
                    *g = names[*g as usize];
                });
                for d in &mut p.entry.decoded {
                    *d = names[*d as usize];
                }
                for l in &mut p.entry.lits {
                    l.0 = images[l.0 as usize];
                }
                if let Ok(b) = bincode::serialize(&p.entry) {
                    entries.insert(p.name, b);
                }
            }
            file.entries = entries.into_iter().collect();
            file.entries.sort();
            let path = st.path(i);
            let tmp = path.with_extension(format!("tmp{}", std::process::id()));
            let b = file.encode();
            if std::fs::write(&tmp, b).is_ok()
            {
                let _ = std::fs::rename(&tmp, &path);
            }
            drop(lock);
            self.prepared.as_mut().unwrap().files[i as usize] = None;
        }
    }

    /// Drop parsed `.prep` file buffers from memory; any later miss reloads only the needed module file.
    pub fn release_prepared_cache(&mut self) {
        if let Some(st) = self.prepared.as_mut() {
            for idx in st.loaded_order.drain(..) {
                st.files[idx as usize] = None;
            }
        }
    }

    /// The functions whose prepared code came from the store, and those prepared and recorded in this run.
    pub fn prepared_counts(&self) -> Option<(usize, usize)> {
        self.prepared.as_ref().map(|st| (st.hits, st.recorded))
    }

}
