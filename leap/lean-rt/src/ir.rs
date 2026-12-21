//! Lean 4.35's IR (`Lean.Compiler.IR.Basic`), decoded from its objects into flat blocks.
//!
//! A body is a block of instructions ending in a terminator (`case`, `ret`, `jmp`, `unreachable`). Join
//! points become numbered blocks of their function, so `jmp` is a jump to a block with parameters.
#![forbid(unsafe_code)]
use crate::obj::*;
use crate::view::{Array, Nat, Str};
use crate::views::{IrAltView, IrArgView, IrDeclView, IrExprView, IrFnBodyView, IrLitValView, IrTypeView, NameView};
use crate::views as lean;

/// An IR string literal made persistent: an instruction borrows it on every execution.
fn lasting_str(value: Ref<'_, Str>) -> Ref<'static, Str> {
    if value.is_persistent() || value.ref_count() > 0 {
        value.lasting()
    } else {
        Obj::<Str>::string_of(value.as_str()).persist()
    }
}

/// An IR natural-number literal made persistent: an instruction borrows it on every execution.
fn lasting_nat(value: Ref<'_, Nat>) -> Ref<'static, Nat> {
    if value.is_scalar() || value.is_persistent() || value.ref_count() > 0 {
        value.lasting()
    } else {
        Obj::<Nat>::of_big(value.big()).persist()
    }
}

/// Runtime storage classes. Aggregate values use object slots; their field types belong to the IR image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    Float,
    U8,
    U16,
    U32,
    U64,
    USize,
    Erased,
    Object,
    TObject,
    Float32,
    Struct,
    Union,
    Tagged,
    Void,
}
impl Ty {
    /// Whether values of this type are boxed objects or scalars in a pointer-sized slot.
    pub fn is_obj(&self) -> bool {
        matches!(self, Ty::Object | Ty::TObject | Ty::Tagged | Ty::Struct | Ty::Union)
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Arg {
    Var(u32),
    Erased,
}

#[derive(Clone, Debug)]
pub struct CtorInfo {
    pub cidx: u32,
    pub size: u32,
    pub usize: u32,
    pub ssize: u32,
}

/// A literal, persistent: an instruction borrows it on every execution.
#[derive(Clone, Copy)]
pub enum Lit {
    Num(Ref<'static, crate::view::Nat>),
    Str(Ref<'static, crate::view::Str>),
}

impl std::fmt::Debug for Lit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Lit::Num(n) => write!(f, "Num({})", n.big()),
            Lit::Str(s) => write!(f, "Str({:?})", s.as_str()),
        }
    }
}

impl Lit {
    /// The string literal `s`.
    pub fn string(s: &str) -> Lit {
        Lit::Str(Obj::<Str>::string_of(s).persist())
    }
    /// The natural-number literal `n`.
    pub fn number(n: u64) -> Lit {
        Lit::Num(Obj::<Nat>::of_u64(n).persist())
    }
    /// The literal's object.
    pub fn object(self) -> Ref<'static> {
        match self {
            Lit::Num(n) => n.erase(),
            Lit::Str(s) => s.erase(),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Expr {
    Ctor(CtorInfo, Vec<Arg>),
    Reset(u32, u32),
    Reuse(u32, CtorInfo, bool, Vec<Arg>),
    Proj(u32, u32),
    UProj(u32, u32),
    SProj(u32, u32, u32),
    Fap(u32, Vec<Arg>),
    Pap(u32, Vec<Arg>),
    Ap(u32, Vec<Arg>),
    Box(Ty, u32),
    Unbox(u32),
    Lit(Lit),
    IsShared(u32),
}

#[derive(Clone, Debug)]
pub enum Instr {
    VDecl(u32, Ty, Expr),
    Set(u32, u32, Arg),
    SetTag(u32, u32),
    USet(u32, u32, u32),
    SSet(u32, u32, u32, u32, Ty),
    Inc(u32, u32, bool),
    Dec(u32, u32, bool),
    Del(u32),
}

#[derive(Clone)]
pub enum Term {
    /// The inductive type cased on (from an alternative's constructor; else the IR's type name, which the impure phase
    /// can leave as `obj` or `tobj`), the scrutinee and its type, and the alternatives: a constructor index (and
    /// whether the constructor has no fields, so that its value is a scalar) or the default.
    Case(Obj<lean::Name>, u32, Ty, Vec<(Option<u32>, bool, Block)>),
    Ret(Arg),
    Jmp(u32, Vec<Arg>),
    Unreachable,
}

impl std::fmt::Debug for Term {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Term::Case(n, x, ty, alts) => f.debug_tuple("Case").field(&crate::name::to_string(n.borrow())).field(x).field(ty).field(alts).finish(),
            Term::Ret(a) => f.debug_tuple("Ret").field(a).finish(),
            Term::Jmp(j, a) => f.debug_tuple("Jmp").field(j).field(a).finish(),
            Term::Unreachable => f.write_str("Unreachable"),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Block {
    pub instrs: Vec<Instr>,
    pub term: Box<Term>,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub x: u32,
    pub borrow: bool,
    pub ty: Ty,
}

#[derive(Clone, Debug)]
pub struct JoinPoint {
    pub params: Vec<Param>,
    pub body: Block,
}

/// A decoded function body.
#[derive(Clone, Debug)]
pub struct Code {
    pub body: Block,
    pub jps: Vec<JoinPoint>,
    /// One more than the largest variable index.
    pub nvars: u32,
    /// The variables of the parameters, in order.
    pub params: Vec<u32>,
}

/// The parts of a `Decl` object every function needs before its body is decoded.
#[derive(Clone)]
pub struct DeclHead {
    pub params: Vec<Param>,
    pub ret: Ty,
    /// For `extern` declarations, the C symbols of their `standard`/`adhoc` entries.
    pub ext: Option<Vec<String>>,
    parts: Parts,
}

/// A signature's name and body: a name the host gives a declaration of its own (with no body), or the declaration
/// it was read from.
#[derive(Clone)]
enum Parts {
    Given { name: Ref<'static, lean::Name> },
    /// A declaration the signature holds.
    Held(Obj<lean::IrDecl>),
    /// A declaration that outlives the signature: an image's, or its [`Head`]'s source. Reading it writes no
    /// reference count, so a lane decoding the heads it inherited copies none of their pages. Stored untyped and
    /// validated lazily via [`Ref::downcast`] on first read so startup restores fault no unused IR pages.
    Lasting(Ref<'static>),
}

/// Read `fdecl.info.sorryDep?` directly from an untyped `IrDecl` object without validating `IrFnBody`.
/// Callers must pass only an already-admitted `IrDecl` from a mapped image or validated `Head`.
#[inline]
pub(crate) fn sorry_dep_raw(d: Ref<'_>) -> Option<String> {
    if d.is_scalar() || d.obj_tag() != 0 {
        return None;
    }
    let sorry = d.field(4).field(0);
    if sorry.is_scalar() {
        return None;
    }
    Some(crate::name::to_string(sorry.field(0).downcast::<lean::Name>().expect("sorry_dep Name")))
}

impl DeclHead {
    /// The signature of a declaration the host implements, named `name`.
    pub fn new(name: Ref<'static, lean::Name>, params: Vec<Param>, ret: Ty, ext: Option<Vec<String>>) -> Self {
        Self { params, ret, ext, parts: Parts::Given { name } }
    }

    /// The declaration the signature was read from.
    fn decl(&self) -> Option<Ref<'_, lean::IrDecl>> {
        match &self.parts {
            Parts::Given { .. } => None,
            Parts::Held(d) => Some(d.borrow()),
            Parts::Lasting(d) => Some(d.downcast().expect("IR decl")),
        }
    }

    pub fn name(&self) -> Ref<'_, lean::Name> {
        let Parts::Given { name } = self.parts else {
            return match self.decl().expect("a declaration Lean defines").view() {
                IrDeclView::Fdecl(x) => x.f(),
                IrDeclView::Extern(x) => x.f(),
            };
        };
        name
    }

    /// The body of a declaration Lean defines (none for an `extern` one or one the host implements).
    pub fn body(&self) -> Option<Ref<'_, lean::IrFnBody>> {
        match self.decl()?.view() {
            IrDeclView::Fdecl(x) => Some(x.body()),
            IrDeclView::Extern(_) => None,
        }
    }

    /// The `sorry` dependency recorded in `fdecl.info.sorryDep?`, if any.
    pub fn sorry_dep(&self) -> Option<String> {
        match &self.parts {
            Parts::Given { .. } => None,
            Parts::Held(d) => match d.borrow().view() {
                IrDeclView::Fdecl(x) => x.info().sorry_dep().get().map(crate::name::to_string),
                IrDeclView::Extern(_) => None,
            },
            Parts::Lasting(d) => sorry_dep_raw(*d),
        }
    }

    /// Rename the signature of a declaration the host implements.
    pub fn set_name(&mut self, name: Ref<'static, lean::Name>) {
        assert!(matches!(self.parts, Parts::Given { .. }), "renaming a declaration Lean defines");
        self.parts = Parts::Given { name };
    }

    /// The signature as [`DeclHead::unpack`] reads it: the `extern` flag, the result type, the parameters (variable,
    /// type, borrow) and the C symbols, little-endian.
    pub fn pack(&self, out: &mut Vec<u8>) {
        out.extend([self.ext.is_some() as u8, ty_code(self.ret)]);
        out.extend(u16::try_from(self.params.len()).expect("IR parameter count").to_le_bytes());
        for p in &self.params {
            out.extend(p.x.to_le_bytes());
            out.extend([ty_code(p.ty), p.borrow as u8]);
        }
        if let Some(syms) = &self.ext {
            out.extend(u16::try_from(syms.len()).expect("extern symbol count").to_le_bytes());
            for s in syms {
                out.extend(u16::try_from(s.len()).expect("extern symbol length").to_le_bytes());
                out.extend(s.as_bytes());
            }
        }
    }

    /// The signature [`DeclHead::pack`] wrote at `record`, of the image declaration `decl`, whose name and body are
    /// read from it when asked (validating `decl` lazily without faulting its page on unpack).
    pub fn unpack(mut record: &[u8], decl: Ref<'static>) -> Self {
        let mut take = |n: usize| {
            let (head, tail) = record.split_at(n);
            record = tail;
            head
        };
        let (ext, ret) = { let b = take(2); (b[0] != 0, ty_of_code(b[1])) };
        let n = u16::from_le_bytes(take(2).try_into().unwrap());
        let params = (0..n).map(|_| {
            let b = take(6);
            Param { x: u32::from_le_bytes(b[..4].try_into().unwrap()), ty: ty_of_code(b[4]), borrow: b[5] != 0 }
        }).collect();
        let ext = ext.then(|| {
            let n = u16::from_le_bytes(take(2).try_into().unwrap());
            (0..n).map(|_| {
                let len = u16::from_le_bytes(take(2).try_into().unwrap()) as usize;
                String::from_utf8(take(len).to_vec()).expect("a packed extern symbol")
            }).collect()
        });
        Self { params, ret, ext, parts: Parts::Lasting(decl) }
    }
}

/// Declaration `d`'s signature as [`DeclHead::pack`] writes [`decode_head`]'s, without decoding it.
pub(crate) fn pack_signature(d: Ref<'_, lean::IrDecl>, out: &mut Vec<u8>) {
    let (xs, ret, ext) = match d.view() {
        IrDeclView::Fdecl(x) => (x.xs(), x.type_(), None),
        IrDeclView::Extern(x) => (x.xs(), x.type_(), Some(x.ext())),
    };
    out.extend([ext.is_some() as u8, ty_code(decode_ty(ret))]);
    out.extend(u16::try_from(xs.len()).expect("IR parameter count").to_le_bytes());
    for p in xs.iter() {
        out.extend(idx(p.x()).to_le_bytes());
        out.extend([ty_code(decode_ty(p.ty())), p.borrow() as u8]);
    }
    if let Some(entries) = ext {
        let count_at = out.len();
        out.extend([0, 0]);
        let mut count = 0u16;
        for e in entries.iter().filter(|e| !e.is_scalar() && e.obj_tag() == 2) {
            let s = e.field(1).str();
            out.extend(u16::try_from(s.len()).expect("extern symbol length").to_le_bytes());
            out.extend(s.as_bytes());
            count = count.checked_add(1).expect("extern symbol count");
        }
        out[count_at..count_at + 2].copy_from_slice(&count.to_le_bytes());
    }
}

/// The `extern` symbols of a [`DeclHead::pack`] signature, in order.
pub(crate) fn packed_extern_symbols(mut record: &[u8]) -> impl Iterator<Item = &str> {
    let ext = record[0] != 0;
    let n = u16::from_le_bytes([record[2], record[3]]) as usize;
    record = &record[4 + 6 * n..];
    let count = if ext { u16::from_le_bytes([record[0], record[1]]) } else { 0 };
    let mut rest = if ext { &record[2..] } else { &[][..] };
    (0..count).map(move |_| {
        let len = u16::from_le_bytes([rest[0], rest[1]]) as usize;
        let s = std::str::from_utf8(&rest[2..2 + len]).expect("a packed extern symbol");
        rest = &rest[2 + len..];
        s
    })
}

const TYS: [Ty; 14] = [Ty::Float, Ty::U8, Ty::U16, Ty::U32, Ty::U64, Ty::USize, Ty::Erased, Ty::Object, Ty::TObject,
    Ty::Float32, Ty::Struct, Ty::Union, Ty::Tagged, Ty::Void];

fn ty_code(t: Ty) -> u8 {
    TYS.iter().position(|&u| u == t).expect("an IR type") as u8
}

pub(crate) fn ty_of_code(c: u8) -> Ty {
    TYS[c as usize]
}

const MAX_PACKED_TABLES: usize = 64;
static PACKED_TABLES: [std::sync::OnceLock<&'static [u8]>; MAX_PACKED_TABLES] = [const { std::sync::OnceLock::new() }; MAX_PACKED_TABLES];
static PACKED_TABLE_LOCK: std::sync::Mutex<usize> = std::sync::Mutex::new(0);

/// Register a mapped packed-signatures table for the rest of the process and return its handle.
pub(crate) fn register_packed_signatures(bytes: &'static [u8]) -> u16 {
    let mut count = PACKED_TABLE_LOCK.lock().unwrap();
    for i in 0..*count {
        if let Some(existing) = PACKED_TABLES[i].get()
            && std::ptr::eq(existing.as_ptr(), bytes.as_ptr())
            && existing.len() == bytes.len()
        {
            return i as u16;
        }
    }
    let id = *count;
    assert!(id < MAX_PACKED_TABLES, "too many packed signature tables");
    PACKED_TABLES[id].set(bytes).expect("unused packed signature slot");
    *count = id + 1;
    id as u16
}

#[inline(always)]
fn packed_slice(table: u16, offset: u32) -> &'static [u8] {
    &PACKED_TABLES[table as usize].get().expect("packed signatures table")[offset as usize..]
}

type PackedKey = (u16, u32, usize);

thread_local! {
    static LOCAL_PACKED_DECODED: std::cell::RefCell<rustc_hash::FxHashMap<PackedKey, &'static DeclHead>> =
        std::cell::RefCell::new(Default::default());
}

fn decode_packed_head(decl: Ref<'static>, table: u16, offset: u32) -> &'static DeclHead {
    let key = (table, offset, decl.addr());
    if let Some(hit) = LOCAL_PACKED_DECODED.with(|m| m.borrow().get(&key).copied()) {
        return hit;
    }
    crate::learned::note_decoded(|| decl.downcast().expect("IR decl"));
    let hit: &'static DeclHead = Box::leak(Box::new(DeclHead::unpack(packed_slice(table, offset), decl)));
    LOCAL_PACKED_DECODED.with(|m| { m.borrow_mut().insert(key, hit); });
    hit
}

#[derive(Clone)]
enum BoxedHeadSource {
    Given,
    Held(Obj<lean::IrDecl>),
    Image(Ref<'static, lean::IrDecl>),
}

#[derive(Clone)]
struct BoxedHead {
    source: BoxedHeadSource,
    decoded: std::sync::OnceLock<std::sync::Arc<DeclHead>>,
}

impl BoxedHead {
    fn decode_uncached(&self) -> DeclHead {
        match &self.source {
            BoxedHeadSource::Image(d) => decode_lasting(*d),
            BoxedHeadSource::Held(d) => decode_head(d.borrow()),
            BoxedHeadSource::Given => unreachable!("a given head is always decoded"),
        }
    }

    fn source(&self) -> Option<Ref<'_, lean::IrDecl>> {
        match &self.source {
            BoxedHeadSource::Given => None,
            BoxedHeadSource::Held(d) => Some(d.borrow()),
            BoxedHeadSource::Image(d) => Some(*d),
        }
    }
}

#[derive(Clone)]
enum HeadRepr {
    /// Packed image signature stored inline in 16 bytes; decoded lazily into `PACKED_DECODED`.
    Packed { decl: Ref<'static>, offset: u32, table: u16 },
    /// Heap-backed signature for non-packed declarations or ones modified through `DerefMut`.
    Boxed(Box<BoxedHead>),
}

/// A declaration signature decoded on first use. Imported declarations stay in their image;
/// generated declarations retain their source object while the interpreter can call them.
#[derive(Clone)]
pub struct Head {
    repr: HeadRepr,
}

const _: () = assert!(std::mem::size_of::<Head>() <= 16);
const _: () = assert!(std::mem::size_of::<Option<Head>>() <= 16);

impl Head {
    pub fn new(source: Obj<lean::IrDecl>) -> Self {
        Self { repr: HeadRepr::Boxed(Box::new(BoxedHead { source: BoxedHeadSource::Held(source), decoded: Default::default() })) }
    }

    /// A validated declaration in a compacted image, which owns it for the process lifetime.
    pub(crate) fn from_image(source: Ref<'static, lean::IrDecl>) -> Self {
        Self { repr: HeadRepr::Boxed(Box::new(BoxedHead { source: BoxedHeadSource::Image(source), decoded: Default::default() })) }
    }

    /// [`Head::from_image`] with the declaration's signature packed in `table` at `offset`, so
    /// that restoring and decoding its signature reads no page of the image.
    pub(crate) fn from_image_packed(source: Ref<'static>, table: u16, offset: u32) -> Self {
        Self { repr: HeadRepr::Packed { decl: source, offset, table } }
    }

    #[inline]
    pub fn is_extern(&self) -> bool {
        match &self.repr {
            HeadRepr::Packed { table, offset, .. } => packed_slice(*table, *offset)[0] != 0,
            HeadRepr::Boxed(b) => {
                if let Some(h) = b.decoded.get() {
                    return h.ext.is_some();
                }
                match &b.source {
                    BoxedHeadSource::Given => false,
                    BoxedHeadSource::Held(d) => d.borrow().tag() != 0,
                    BoxedHeadSource::Image(d) => d.tag() != 0,
                }
            }
        }
    }

    #[inline]
    pub(crate) fn check_sig(&self, sig: &crate::typed::Sig) -> Result<(), String> {
        match &self.repr {
            HeadRepr::Packed { table, offset, .. } => sig.check_packed(packed_slice(*table, *offset)),
            HeadRepr::Boxed(_) => sig.check(self),
        }
    }

    #[inline]
    pub fn sorry_dep(&self) -> Option<String> {
        match &self.repr {
            HeadRepr::Packed { decl, .. } => sorry_dep_raw(*decl),
            HeadRepr::Boxed(b) => match &b.source {
                BoxedHeadSource::Given => None,
                BoxedHeadSource::Held(d) => sorry_dep_raw(d.borrow().erase()),
                BoxedHeadSource::Image(d) => sorry_dep_raw(d.erase()),
            },
        }
    }

    #[inline]
    pub fn params_len(&self) -> usize {
        match &self.repr {
            HeadRepr::Packed { table, offset, .. } => {
                let s = packed_slice(*table, *offset);
                u16::from_le_bytes([s[2], s[3]]) as usize
            }
            HeadRepr::Boxed(_) => self.params.len(),
        }
    }

    #[inline]
    pub fn params_is_empty(&self) -> bool {
        self.params_len() == 0
    }

    #[inline]
    pub fn return_type(&self) -> Ty {
        match &self.repr {
            HeadRepr::Packed { table, offset, .. } => ty_of_code(packed_slice(*table, *offset)[1]),
            HeadRepr::Boxed(_) => self.ret,
        }
    }

    #[inline]
    pub fn ret_is_obj(&self) -> bool { self.return_type().is_obj() }

    /// Parameter `i`'s `(var, ty, borrow)` without dereferencing or faulting a packed declaration body.
    #[inline]
    pub fn param_info(&self, i: usize) -> Option<(u32, Ty, bool)> {
        match &self.repr {
            HeadRepr::Packed { table, offset, .. } => {
                let s = packed_slice(*table, *offset);
                let n = u16::from_le_bytes([s[2], s[3]]) as usize;
                if i >= n { return None; }
                let b = &s[4 + 6 * i..4 + 6 * (i + 1)];
                let x = u32::from_le_bytes(b[..4].try_into().unwrap());
                Some((x, ty_of_code(b[4]), b[5] != 0))
            }
            HeadRepr::Boxed(_) => self.params.get(i).map(|p| (p.x, p.ty, p.borrow)),
        }
    }

    /// Borrow flags `(borrow0, borrow1)` if this declaration takes two object parameters and returns an object,
    /// read from packed signature bytes without faulting the IR body.
    #[inline]
    pub fn obj2_signature(&self) -> Option<(bool, bool)> {
        if self.params_len() != 2 || !self.ret_is_obj() {
            return None;
        }
        let (_, ty0, borrow0) = self.param_info(0)?;
        let (_, ty1, borrow1) = self.param_info(1)?;
        (ty0.is_obj() && ty1.is_obj()).then_some((borrow0, borrow1))
    }

    /// Borrow the IR body of an `fdecl` without recording it in the learned-declarations cache or leaking a
    /// decoded [`DeclHead`].
    pub fn fdecl_body_no_learn(&self) -> Option<Ref<'_, lean::IrFnBody>> {
        if self.is_extern() {
            return None;
        }
        let decl = match &self.repr {
            HeadRepr::Packed { decl, .. } => decl.downcast::<lean::IrDecl>().ok()?,
            HeadRepr::Boxed(b) => b.source()?,
        };
        match decl.view() {
            IrDeclView::Fdecl(x) => Some(x.body()),
            IrDeclView::Extern(_) => None,
        }
    }

    /// The declaration object the signature is decoded from, or `None` for one given decoded.
    pub fn source(&self) -> Option<Ref<'_, lean::IrDecl>> {
        match &self.repr {
            HeadRepr::Packed { decl, .. } => Some(decl.downcast().expect("IR decl")),
            HeadRepr::Boxed(b) => b.source(),
        }
    }

    /// The address of [`Head::source`], or `0` for one given decoded (without faulting packed image pages).
    pub fn source_addr(&self) -> usize {
        match &self.repr {
            HeadRepr::Packed { decl, .. } => decl.addr(),
            HeadRepr::Boxed(b) => match &b.source {
                BoxedHeadSource::Given => 0,
                BoxedHeadSource::Held(d) => d.borrow().addr(),
                BoxedHeadSource::Image(d) => d.addr(),
            },
        }
    }

    /// Make the declaration backing this signature safe to decode from another runtime.
    pub(crate) fn mark_shared(&self) {
        if let HeadRepr::Boxed(b) = &self.repr {
            match &b.source {
                BoxedHeadSource::Held(d) => d.mark_mt(),
                BoxedHeadSource::Given => {
                    let decoded = b.decoded.get().expect("a decoded signature");
                    decoded.name().mark_mt();
                    if let Some(body) = decoded.body() { body.mark_mt(); }
                }
                BoxedHeadSource::Image(_) => {}
            }
        }
    }

    pub(crate) fn needs_sharing(&self) -> bool {
        matches!(&self.repr, HeadRepr::Boxed(b) if matches!(b.source, BoxedHeadSource::Held(_) | BoxedHeadSource::Given))
    }

    /// Pack this signature into `out` without retaining a decoded `DeclHead` on `self`.
    pub(crate) fn pack_uncached(&self, out: &mut Vec<u8>) {
        match &self.repr {
            HeadRepr::Packed { decl, offset, table } => {
                DeclHead::unpack(packed_slice(*table, *offset), *decl).pack(out);
            }
            HeadRepr::Boxed(b) => {
                if let Some(h) = b.decoded.get() {
                    h.pack(out);
                } else {
                    b.decode_uncached().pack(out);
                }
            }
        }
    }

    pub fn extern_symbols(&self) -> Option<&[String]> {
        if self.is_extern() { self.ext.as_deref() } else { None }
    }

    #[cfg(test)]
    fn cached_decoded(&self) -> Option<&DeclHead> {
        match &self.repr {
            HeadRepr::Packed { decl, offset, table } => {
                LOCAL_PACKED_DECODED.with(|m| m.borrow().get(&(*table, *offset, decl.addr())).copied())
            }
            HeadRepr::Boxed(b) => b.decoded.get().map(|h| &**h),
        }
    }
}

impl From<DeclHead> for Head {
    fn from(head: DeclHead) -> Self {
        Self {
            repr: HeadRepr::Boxed(Box::new(BoxedHead {
                source: BoxedHeadSource::Given,
                decoded: std::sync::OnceLock::from(std::sync::Arc::new(head)),
            })),
        }
    }
}

impl std::ops::Deref for Head {
    type Target = DeclHead;
    fn deref(&self) -> &DeclHead {
        match &self.repr {
            HeadRepr::Packed { decl, offset, table } => decode_packed_head(*decl, *table, *offset),
            HeadRepr::Boxed(b) => b.decoded.get_or_init(|| {
                if let Some(d) = b.source() {
                    crate::learned::note_decoded(|| d);
                }
                std::sync::Arc::new(b.decode_uncached())
            }),
        }
    }
}

impl std::ops::DerefMut for Head {
    fn deref_mut(&mut self) -> &mut DeclHead {
        if let HeadRepr::Packed { decl, offset, table } = self.repr {
            let decoded = decode_packed_head(decl, table, offset).clone();
            self.repr = HeadRepr::Boxed(Box::new(BoxedHead {
                source: BoxedHeadSource::Given,
                decoded: std::sync::OnceLock::from(std::sync::Arc::new(decoded)),
            }));
        }
        let HeadRepr::Boxed(b) = &mut self.repr else { unreachable!() };
        if b.decoded.get().is_none() {
            if let Some(d) = b.source() {
                crate::learned::note_decoded(|| d);
            }
            let _ = b.decoded.set(std::sync::Arc::new(b.decode_uncached()));
        }
        std::sync::Arc::make_mut(b.decoded.get_mut().expect("decoded signature"))
    }
}

/// An index or a variable of the IR, a small number.
fn idx(n: Ref<'_, Nat>) -> u32 {
    n.small().and_then(|k| u32::try_from(k).ok()).expect("IR index is not a small number")
}

pub fn decode_ty(t: Ref<'_, lean::IrType>) -> Ty {
    match t.view() {
        IrTypeView::Float => Ty::Float,
        IrTypeView::Uint8 => Ty::U8,
        IrTypeView::Uint16 => Ty::U16,
        IrTypeView::Uint32 => Ty::U32,
        IrTypeView::Uint64 => Ty::U64,
        IrTypeView::Usize => Ty::USize,
        IrTypeView::Erased => Ty::Erased,
        IrTypeView::Object => Ty::Object,
        IrTypeView::Tobject => Ty::TObject,
        IrTypeView::Float32 => Ty::Float32,
        IrTypeView::Struct(_) => Ty::Struct,
        IrTypeView::Union(_) => Ty::Union,
        IrTypeView::Tagged => Ty::Tagged,
        IrTypeView::Void => Ty::Void,
    }
}

fn decode_params(a: Ref<'_, Array<lean::IrParam>>) -> Vec<Param> {
    a.iter().map(|p| Param { x: idx(p.x()), ty: decode_ty(p.ty()), borrow: p.borrow() }).collect()
}

/// The signature of declaration `d`, which holds it.
pub fn decode_head(d: Ref<'_, lean::IrDecl>) -> DeclHead {
    let (params, ret, ext) = signature(d);
    DeclHead { params, ret, ext, parts: Parts::Held(d.to_owned()) }
}

/// The signature of declaration `d`, which outlives it.
fn decode_lasting(d: Ref<'static, lean::IrDecl>) -> DeclHead {
    let (params, ret, ext) = signature(d);
    DeclHead { params, ret, ext, parts: Parts::Lasting(d.erase()) }
}

/// The parameters, result type and `extern` symbols of declaration `d`.
fn signature(d: Ref<'_, lean::IrDecl>) -> (Vec<Param>, Ty, Option<Vec<String>>) {
    match d.view() {
        IrDeclView::Fdecl(x) => (decode_params(x.xs()), decode_ty(x.type_()), None),
        // `ExternAttrData` is a structure with the single field `entries : List ExternEntry`; a `standard` entry
        // (constructor 2) names the C symbol.
        IrDeclView::Extern(x) => {
            let syms = x.ext().iter().filter(|e| !e.is_scalar() && e.obj_tag() == 2).map(|e| e.field(1).str().to_string()).collect();
            (decode_params(x.xs()), decode_ty(x.type_()), Some(syms))
        }
    }
}

/// Resolves function names to function ids while decoding.
pub trait Resolve {
    fn fun(&mut self, name: Ref<'_, lean::Name>) -> u32;
}

struct Dec<'a, R: Resolve> {
    r: &'a mut R,
    jps: Vec<Option<JoinPoint>>,
    /// The join points in scope: Lean's index and ours.
    scope: Vec<(u32, u32)>,
    nvars: u32,
}

impl<R: Resolve> Dec<'_, R> {
    fn var(&mut self, n: Ref<'_, Nat>) -> u32 {
        let v = idx(n);
        self.nvars = self.nvars.max(v + 1);
        v
    }
    fn arg(&mut self, a: Ref<'_, lean::IrArg>) -> Arg {
        match a.view() {
            IrArgView::Var(v) => Arg::Var(self.var(v.id_())),
            IrArgView::Erased => Arg::Erased,
        }
    }
    fn args(&mut self, a: Ref<'_, Array<lean::IrArg>>) -> Vec<Arg> {
        a.iter().map(|x| self.arg(x)).collect()
    }
    fn ctor_info(&mut self, o: Ref<'_, lean::IrCtorInfo>) -> CtorInfo {
        let info = CtorInfo { cidx: idx(o.cidx()), size: idx(o.size()), usize: idx(o.usize()), ssize: idx(o.ssize()) };
        crate::view::check_layout(o.name(), &info);
        info
    }
    fn expr(&mut self, e: Ref<'_, lean::IrExpr>) -> Expr {
        match e.view() {
            IrExprView::Ctor(x) => Expr::Ctor(self.ctor_info(x.i()), self.args(x.ys())),
            IrExprView::Reset(x) => Expr::Reset(idx(x.n()), self.var(x.x())),
            IrExprView::Reuse(x) => {
                let v = self.var(x.x());
                let i = self.ctor_info(x.i());
                let ys = self.args(x.ys());
                Expr::Reuse(v, i, x.updt_header(), ys)
            }
            IrExprView::Proj(x) => Expr::Proj(idx(x.i()), self.var(x.x())),
            IrExprView::Uproj(x) => Expr::UProj(idx(x.i()), self.var(x.x())),
            IrExprView::Sproj(x) => Expr::SProj(idx(x.n()), idx(x.offset()), self.var(x.x())),
            IrExprView::Fap(x) => Expr::Fap(self.r.fun(x.c()), self.args(x.ys())),
            IrExprView::Pap(x) => Expr::Pap(self.r.fun(x.c()), self.args(x.ys())),
            IrExprView::Ap(x) => Expr::Ap(self.var(x.x()), self.args(x.ys())),
            IrExprView::Box(x) => Expr::Box(decode_ty(x.ty()), self.var(x.x())),
            IrExprView::Unbox(x) => Expr::Unbox(self.var(x.x())),
            IrExprView::Lit(x) => Expr::Lit(match x.v().view() {
                IrLitValView::Num(n) => Lit::Num(lasting_nat(n.v())),
                IrLitValView::Str(t) => Lit::Str(lasting_str(t.v())),
            }),
            IrExprView::IsShared(x) => Expr::IsShared(self.var(x.x())),
        }
    }
    fn block(&mut self, mut b: Ref<'_, lean::IrFnBody>) -> Block {
        let mut instrs = Vec::new();
        let depth = self.scope.len();
        let term = loop {
            b = match b.view() {
                IrFnBodyView::Vdecl(x) => {
                    let v = self.var(x.x());
                    instrs.push(Instr::VDecl(v, decode_ty(x.ty()), self.expr(x.e())));
                    x.b()
                }
                IrFnBodyView::Jdecl(x) => {
                    let j = idx(x.j());
                    let params = decode_params(x.xs());
                    for p in &params {
                        self.nvars = self.nvars.max(p.x + 1);
                    }
                    let ours = self.jps.len() as u32;
                    self.jps.push(None);
                    // The join point's body sees the join points declared before it, not itself.
                    let body = self.block(x.v());
                    self.jps[ours as usize] = Some(JoinPoint { params, body });
                    self.scope.push((j, ours));
                    x.b()
                }
                IrFnBodyView::Set(x) => {
                    instrs.push(Instr::Set(self.var(x.x()), idx(x.i()), self.arg(x.y())));
                    x.b()
                }
                IrFnBodyView::SetTag(x) => {
                    instrs.push(Instr::SetTag(self.var(x.x()), idx(x.cidx())));
                    x.b()
                }
                IrFnBodyView::Uset(x) => {
                    instrs.push(Instr::USet(self.var(x.x()), idx(x.i()), self.var(x.y())));
                    x.b()
                }
                IrFnBodyView::Sset(x) => {
                    instrs.push(Instr::SSet(self.var(x.x()), idx(x.i()), idx(x.offset()), self.var(x.y()), decode_ty(x.ty())));
                    x.b()
                }
                IrFnBodyView::Inc(x) => {
                    instrs.push(Instr::Inc(self.var(x.x()), idx(x.n()), x.c()));
                    x.b()
                }
                IrFnBodyView::Dec(x) => {
                    instrs.push(Instr::Dec(self.var(x.x()), idx(x.n()), x.c()));
                    x.b()
                }
                IrFnBodyView::Del(x) => {
                    instrs.push(Instr::Del(self.var(x.x())));
                    x.b()
                }
                IrFnBodyView::Case(x) => {
                    let v = self.var(x.x());
                    let ty = decode_ty(x.x_type());
                    let mut tid = x.tid();
                    let mut alts = Vec::new();
                    for a in x.cs().iter() {
                        match a.view() {
                            IrAltView::Ctor(c) => {
                                let info = c.info();
                                // A constructor's name is its type's, one component longer, and one more for the
                                // implementation of a type with computed fields (`Lean.Expr.const._impl`).
                                fn prefix(n: Ref<'_, lean::Name>) -> Option<(Ref<'_, lean::Name>, bool)> {
                                    match n.view() {
                                        NameView::Str(s) => Some((s.pre(), s.str().bytes() == b"_impl")),
                                        NameView::Num(m) => Some((m.pre(), false)),
                                        NameView::Anonymous => None,
                                    }
                                }
                                if let Some((pre, implemented)) = prefix(info.name()) {
                                    tid = pre;
                                    if implemented && let Some((pre, _)) = prefix(tid) { tid = pre; }
                                }
                                let scalar = [info.size(), info.usize(), info.ssize()].into_iter().all(|k| idx(k) == 0);
                                alts.push((Some(idx(info.cidx())), scalar, self.block(c.b())));
                            }
                            IrAltView::Default(d) => alts.push((None, false, self.block(d.b()))),
                        }
                    }
                    break Term::Case(tid.to_owned(), v, ty, alts);
                }
                IrFnBodyView::Ret(x) => break Term::Ret(self.arg(x.x())),
                IrFnBodyView::Jmp(x) => {
                    let j = idx(x.j());
                    let ours = self.scope.iter().rev().find(|s| s.0 == j).unwrap_or_else(|| panic!("jump to undeclared block_{j}")).1;
                    break Term::Jmp(ours, self.args(x.ys()));
                }
                IrFnBodyView::Unreachable => break Term::Unreachable,
            };
        };
        self.scope.truncate(depth);
        Block { instrs, term: Box::new(term) }
    }
}

/// The host implementation of the accumulator projection of `Expr.foldConsts`.
pub const FOLD_RESULT: &str = "Leap.foldConstsResult._redArg";

/// Only the exact Lean name denotes the stateful fold. A dotted string component is a different name.
pub fn is_constant_fold(mut name: Ref<'_, lean::Name>) -> bool {
    for component in ["_redArg", "fold", "FoldConstsImpl", "Expr", "Lean"] {
        let NameView::Str(s) = name.view() else { return false };
        if s.str().bytes() != component.as_bytes() { return false; }
        name = s.pre();
    }
    matches!(name.view(), NameView::Anonymous)
}

/// Fuse a fold with taking its first projection. The immediate release of the unique pair
/// proves that no caller can observe the visited expressions or constant set.
pub fn project_constant_folds(code: &mut Code, mut replacement: impl FnMut(u32) -> Option<u32>) {
    fn visit(b: &mut Block, replacement: &mut impl FnMut(u32) -> Option<u32>) {
        let mut i = 0;
        while i + 4 <= b.instrs.len() {
            if let [Instr::VDecl(pair, _, Expr::Fap(g, args)), Instr::VDecl(x, ty, Expr::Proj(0, p)),
                    Instr::Inc(y, 1, _), Instr::Dec(q, 1, _)] = &b.instrs[i..i+4]
                && args.len() == 4 && pair == p && p == q && x == y
                && let Some(result) = replacement(*g)
            {
                let ins = Instr::VDecl(*x, *ty, Expr::Fap(result, args.clone()));
                b.instrs.splice(i..i+4, [ins]);
            }
            i += 1;
        }
        if let Term::Case(_, _, _, alts) = &mut *b.term {
            for (_, _, alt) in alts { visit(alt, replacement); }
        }
    }
    visit(&mut code.body, &mut replacement);
    for jp in &mut code.jps { visit(&mut jp.body, &mut replacement); }
}

/// The body of `head`, a declaration Lean defines, with its function names resolved by `r`.
pub fn decode_code<R: Resolve>(head: &DeclHead, r: &mut R) -> Code {
    let mut d = Dec { r, jps: Vec::new(), scope: Vec::new(), nvars: 0 };
    for p in &head.params {
        d.nvars = d.nvars.max(p.x + 1);
    }
    let body = d.block(head.body().expect("a declaration Lean defines"));
    let nvars = d.nvars;
    Code { body, jps: d.jps.into_iter().map(|j| j.unwrap()).collect(), nvars, params: head.params.iter().map(|p| p.x).collect() }
}

pub fn ty_string(t: &Ty) -> &'static str {
    match t {
        Ty::Float => "float",
        Ty::U8 => "u8",
        Ty::U16 => "u16",
        Ty::U32 => "u32",
        Ty::U64 => "u64",
        Ty::USize => "usize",
        Ty::Erased => "◾",
        Ty::Object => "obj",
        Ty::TObject => "tobj",
        Ty::Float32 => "float32",
        Ty::Struct => "struct",
        Ty::Union => "union",
        Ty::Tagged => "tagged",
        Ty::Void => "void",
    }
}

pub fn head_string(h: &DeclHead) -> String {
    let mut s = format!("def {}", crate::name::to_string(h.name()));
    for p in &h.params {
        s += &format!(" (x_{} : {}{})", p.x, if p.borrow { "@& " } else { "" }, ty_string(&p.ty));
    }
    s += &format!(" : {}", ty_string(&h.ret));
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_discarded_fold_state_can_be_elided() {
        let fold = |field, pair, count| Code {
            body: Block {
                instrs: vec![
                    Instr::VDecl(4, Ty::Object, Expr::Fap(10, (0..4).map(Arg::Var).collect())),
                    Instr::VDecl(5, Ty::Object, Expr::Proj(field, 4)),
                    Instr::Inc(5, 1, false),
                    Instr::Dec(pair, count, true),
                ],
                term: Box::new(Term::Ret(Arg::Var(5))),
            },
            jps: vec![], nvars: 6, params: vec![0, 1, 2, 3],
        };
        let mut code = fold(0, 4, 1);
        project_constant_folds(&mut code, |g| (g == 10).then_some(11));
        assert!(matches!(&code.body.instrs[..], [Instr::VDecl(5, _, Expr::Fap(11, a))] if a.len() == 4));
        for mut code in [fold(1, 4, 1), fold(0, 3, 1), fold(0, 4, 2)] {
            project_constant_folds(&mut code, |g| (g == 10).then_some(11));
            assert_eq!(code.body.instrs.len(), 4);
        }
    }

    #[test]
    fn a_packed_signature_unpacks_to_the_one_packed() {
        let params = vec![Param { x: 0, borrow: true, ty: Ty::Object }, Param { x: 7, borrow: false, ty: Ty::U64 },
            Param { x: 70_000, borrow: false, ty: Ty::Struct }];
        let dummy = Obj::<lean::IrDecl>::fdecl(
            Obj::<lean::Name>::anonymous_impl(),
            Obj::<Array<lean::IrParam>>::empty(),
            Obj::<lean::IrType>::object(),
            Obj::<lean::IrFnBody>::unreachable(),
            Obj::<lean::IrDeclInfo>::new(Obj::none(), Obj::small(0), Obj::small(0)),
        ).persist();
        for (ret, ext) in [(Ty::Tagged, None), (Ty::Void, Some(vec!["lean_io_prim".to_string(), String::new()]))] {
            let head = DeclHead::new(Obj::<lean::Name>::anonymous_impl().persist(), params.clone(), ret, ext.clone());
            let mut packed = Vec::new();
            head.pack(&mut packed);
            packed.push(0xff);
            let back = DeclHead::unpack(&packed, dummy.erase());
            assert_eq!(back.ret, ret);
            assert_eq!(back.ext, ext);
            assert_eq!(back.params.iter().map(|p| (p.x, p.borrow, p.ty)).collect::<Vec<_>>(),
                params.iter().map(|p| (p.x, p.borrow, p.ty)).collect::<Vec<_>>());
            let leaked: &'static [u8] = Box::leak(packed.into_boxed_slice());
            let table = register_packed_signatures(leaked);
            let head = Head::from_image_packed(dummy.erase(), table, 0);
            assert_eq!(head.source_addr(), dummy.addr());
            assert_eq!(head.is_extern(), ext.is_some());
            assert_eq!(head.params_len(), params.len());
            assert_eq!(head.params_is_empty(), params.is_empty());
            assert_eq!(head.return_type(), ret);
            assert_eq!(head.ret_is_obj(), ret.is_obj());
            for (idx, p) in params.iter().enumerate() {
                assert_eq!(head.param_info(idx), Some((p.x, p.ty, p.borrow)));
            }
            assert_eq!(head.param_info(params.len()), None);
            assert_eq!(head.obj2_signature(), None);
            assert!(head.cached_decoded().is_none(), "fast packed accessors must not decode");
        }
        // Two-object-parameter packed signature returns its borrow flags without decoding.
        let obj2_head = DeclHead::new(
            Obj::<lean::Name>::anonymous_impl().persist(),
            vec![
                Param { x: 1, borrow: false, ty: Ty::Object },
                Param { x: 2, borrow: true, ty: Ty::TObject },
            ],
            Ty::Object,
            None,
        );
        let mut packed2 = Vec::new();
        obj2_head.pack(&mut packed2);
        let table2 = register_packed_signatures(Box::leak(packed2.into_boxed_slice()));
        let head2 = Head::from_image_packed(dummy.erase(), table2, 0);
        assert_eq!(head2.obj2_signature(), Some((false, true)));
        assert!(head2.cached_decoded().is_none(), "obj2_signature must not decode");
    }

    #[test]
    fn signatures_decode_on_use_and_keep_generated_sources_alive() {
        let declaration = Obj::<lean::IrDecl>::fdecl(
            Obj::<lean::Name>::of_str("Deferred.signature"),
            Obj::<Array<lean::IrParam>>::empty(),
            Obj::<lean::IrType>::object(),
            Obj::<lean::IrFnBody>::unreachable(),
            Obj::<lean::IrDeclInfo>::new(Obj::none(), Obj::small(0), Obj::small(0)),
        );
        let mut head = Head::new(declaration);
        assert!(head.cached_decoded().is_none());
        assert!(!head.is_extern());
        assert!(head.extern_symbols().is_none());
        assert!(head.cached_decoded().is_none());
        let mut packed_uncached = Vec::new();
        head.pack_uncached(&mut packed_uncached);
        assert!(head.cached_decoded().is_none(), "pack_uncached must not populate decoded cache");
        assert!(head.params.is_empty());
        let mut packed_cached = Vec::new();
        head.pack(&mut packed_cached);
        assert_eq!(packed_uncached, packed_cached);
        assert_eq!(crate::name::to_string(head.name()), "Deferred.signature");
        assert!(head.ret.is_obj());
        let decoded = head.cached_decoded().unwrap() as *const DeclHead;
        head.ret = Ty::Erased;
        assert_eq!(decoded, &*head as *const DeclHead);
        assert!(!head.ret.is_obj());
        let mut changed = head.clone();
        changed.ret = Ty::Object;
        assert!(changed.ret.is_obj());
        assert!(!head.ret.is_obj());
    }

    #[test]
    fn heap_ir_literals_survive_repeated_owned_uses() {
        let local = Obj::<Str>::string_of("local");
        let local_addr = local.borrow().addr();
        let lit = lasting_str(local.borrow());
        assert_eq!(lit.addr(), local_addr);
        assert!(lit.is_persistent());

        let shared = Obj::<Str>::string_of(" ");
        shared.mark_mt();
        let literal = lasting_str(shared.borrow());
        assert_ne!(literal.addr(), shared.borrow().addr());
        assert!(literal.is_persistent());
        drop(shared);
        for _ in 0..8 { drop(literal.to_owned()); }
        assert_eq!(literal.as_str(), " ");

        let shared_num = Obj::<Nat>::of_big(num_bigint::BigInt::from(u64::MAX));
        shared_num.mark_mt();
        let number = lasting_nat(shared_num.borrow());
        assert_ne!(number.addr(), shared_num.borrow().addr());
        assert!(number.is_persistent());
        drop(shared_num);
        for _ in 0..8 { drop(number.to_owned()); }
        assert_eq!(number.big(), num_bigint::BigInt::from(u64::MAX));
    }

    #[test]
    fn decl_head_reads_sorry_dep_from_fdecl_info() {
        let name = Obj::<lean::Name>::of_str("Test.foo");
        let params = Obj::<Array<lean::IrParam>>::empty();
        let ret = Obj::<lean::IrType>::object();
        let body = Obj::<lean::IrFnBody>::unreachable();
        let clean = Obj::<lean::IrDecl>::fdecl(
            name.clone(), params.clone(), ret.clone(), body.clone(), Obj::<lean::IrDeclInfo>::new(Obj::none(), Obj::small(0), Obj::small(0)),
        );
        assert_eq!(decode_head(clean.borrow()).sorry_dep(), None);

        let culprit = Obj::<lean::Name>::of_str("Test.hasSorry");
        let dirty = Obj::<lean::IrDecl>::fdecl(
            name.clone(), params.clone(), ret.clone(), body, Obj::<lean::IrDeclInfo>::new(Obj::some(culprit), Obj::small(0), Obj::small(0)),
        );
        assert_eq!(decode_head(dirty.borrow()).sorry_dep().as_deref(), Some("Test.hasSorry"));
        assert_eq!(sorry_dep_raw(clean.borrow().erase()), None);
        assert_eq!(sorry_dep_raw(dirty.borrow().erase()).as_deref(), Some("Test.hasSorry"));
        let ext = Obj::<lean::IrDecl>::extern_(name, params, ret, Obj::list_of(std::iter::empty()));
        assert_eq!(sorry_dep_raw(ext.borrow().erase()), None);
    }
}
