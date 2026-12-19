//! Native port of `Lean.Compiler.LCNF.Simp.ConstantFold.builtinFolders`.
//!
//! Runs built-in LCNF constant folding directly against `SimpRunner`'s `PureOverlay` without
//! flushing the local context overlay to Lean or invoking `ConstantFold.applyFolders`.
#![forbid(unsafe_code)]

use crate::core::Core;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::view::{Array, Nat, Str};
use lean_rt::views::{
    Expr, FVarId, LcnfArg, LcnfArgView, LcnfCodeDecl, LcnfLetValue, LcnfLetValueView, LcnfLitValue,
    LcnfLitValueView, Name, NameView,
};
use num_bigint::BigInt;
use num_traits::Zero;
use smallvec::SmallVec;

use super::lcnf_simp::PureOverlay;
use super::{env, lcnf_types, terms, MetaHost};

pub(super) enum ConstFoldOut {
    None,
    Folded {
        aux: SmallVec<[Obj<LcnfCodeDecl>; 2]>,
        value: Obj<LcnfLetValue>,
    },
    FallbackToLean,
}

#[inline]
fn folded(value: Obj<LcnfLetValue>) -> ConstFoldOut {
    ConstFoldOut::Folded { aux: SmallVec::new(), value }
}

#[inline]
fn mk_name_1(a: &str) -> Obj<Name> {
    Obj::<Name>::of_str(a)
}

#[inline]
fn mk_name_2(a: &str, b: &str) -> Obj<Name> {
    lean_rt::name::mk_str(Obj::<Name>::of_str(a), b)
}

#[inline]
fn is_name_1(n: Ref<'_, Name>, a: &[u8]) -> bool {
    matches!(n.view(), NameView::Str(s) if s.str().bytes() == a && matches!(s.pre().view(), NameView::Anonymous))
}

#[inline]
fn is_name_2(n: Ref<'_, Name>, a: &[u8], b: &[u8]) -> bool {
    matches!(n.view(), NameView::Str(s) if s.str().bytes() == b && is_name_1(s.pre(), a))
}

#[inline]
fn arg_fvar(args: Ref<'_, Array<LcnfArg>>, i: usize) -> Option<Ref<'_, FVarId>> {
    match args.get(i)?.view() {
        LcnfArgView::Fvar(f) => Some(f.fvar_id()),
        _ => None,
    }
}

#[inline]
fn fvar_eq(a: Ref<'_, FVarId>, b: Ref<'_, FVarId>) -> bool {
    a.same(b) || lean_rt::name::eq(a, b)
}

#[inline]
fn get_let_val<'a>(overlay: &'a PureOverlay, fv: Ref<'_, FVarId>) -> Option<Ref<'a, LcnfLetValue>> {
    overlay.find_let(fv).map(|d| d.value())
}

#[inline]
fn get_nat_lit<'a>(overlay: &'a PureOverlay, fv: Ref<'_, FVarId>) -> Option<Ref<'a, Nat>> {
    match get_let_val(overlay, fv)?.view() {
        LcnfLetValueView::Lit(l) => match l.value().view() {
            LcnfLitValueView::Nat(n) => Some(n.val()),
            _ => None,
        },
        _ => None,
    }
}

#[inline]
fn get_str_lit<'a>(overlay: &'a PureOverlay, fv: Ref<'_, FVarId>) -> Option<Ref<'a, Str>> {
    match get_let_val(overlay, fv)?.view() {
        LcnfLetValueView::Lit(l) => match l.value().view() {
            LcnfLitValueView::Str(s) => Some(s.val()),
            _ => None,
        },
        _ => None,
    }
}

#[inline]
fn get_bool_lit(overlay: &PureOverlay, fv: Ref<'_, FVarId>) -> Option<bool> {
    let LcnfLetValueView::Const(c) = get_let_val(overlay, fv)?.view() else { return None };
    if c.us().uncons().is_some() || c.args().len() != 0 {
        return None;
    }
    let n = c.decl_name();
    if is_name_2(n, b"Bool", b"true") {
        Some(true)
    } else if is_name_2(n, b"Bool", b"false") {
        Some(false)
    } else {
        None
    }
}

#[inline]
fn get_char_lit(overlay: &PureOverlay, fv: Ref<'_, FVarId>) -> Option<char> {
    match get_let_val(overlay, fv)?.view() {
        LcnfLetValueView::Lit(l) => match l.value().view() {
            LcnfLitValueView::Uint32(v) => char::from_u32(v.val()),
            _ => None,
        },
        LcnfLetValueView::Const(c) if is_name_2(c.decl_name(), b"Char", b"ofNat") && c.args().len() == 1 => {
            let nfv = arg_fvar(c.args(), 0)?;
            let n = get_nat_lit(overlay, nfv)?;
            Some(n.to_machine::<u32>().and_then(char::from_u32).unwrap_or('\0'))
        }
        _ => None,
    }
}

#[inline]
fn get_u8_lit(overlay: &PureOverlay, fv: Ref<'_, FVarId>) -> Option<u8> {
    match get_let_val(overlay, fv)?.view() {
        LcnfLetValueView::Lit(l) => match l.value().view() {
            LcnfLitValueView::Uint8(v) => Some(v.val()),
            _ => None,
        },
        _ => None,
    }
}

#[inline]
fn get_u16_lit(overlay: &PureOverlay, fv: Ref<'_, FVarId>) -> Option<u16> {
    match get_let_val(overlay, fv)?.view() {
        LcnfLetValueView::Lit(l) => match l.value().view() {
            LcnfLitValueView::Uint16(v) => Some(v.val()),
            _ => None,
        },
        _ => None,
    }
}

#[inline]
fn get_u32_lit(overlay: &PureOverlay, fv: Ref<'_, FVarId>) -> Option<u32> {
    match get_let_val(overlay, fv)?.view() {
        LcnfLetValueView::Lit(l) => match l.value().view() {
            LcnfLitValueView::Uint32(v) => Some(v.val()),
            _ => None,
        },
        _ => None,
    }
}

#[inline]
fn get_u64_lit(overlay: &PureOverlay, fv: Ref<'_, FVarId>) -> Option<u64> {
    match get_let_val(overlay, fv)?.view() {
        LcnfLetValueView::Lit(l) => match l.value().view() {
            LcnfLitValueView::Uint64(v) => Some(v.val()),
            _ => None,
        },
        _ => None,
    }
}

#[inline]
fn get_usize_lit(overlay: &PureOverlay, fv: Ref<'_, FVarId>) -> Option<u64> {
    match get_let_val(overlay, fv)?.view() {
        LcnfLetValueView::Lit(l) => match l.value().view() {
            LcnfLitValueView::Usize(v) => Some(v.val()),
            _ => None,
        },
        _ => None,
    }
}

#[inline]
fn mk_nat_lv(n: Obj<Nat>) -> Obj<LcnfLetValue> {
    Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(n))
}

#[inline]
fn mk_str_lv(s: Obj<Str>) -> Obj<LcnfLetValue> {
    Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::str_(s))
}

#[inline]
fn mk_u8_lv(v: u8) -> Obj<LcnfLetValue> {
    Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::uint8(v))
}

#[inline]
fn mk_u16_lv(v: u16) -> Obj<LcnfLetValue> {
    Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::uint16(v))
}

#[inline]
fn mk_u32_lv(v: u32) -> Obj<LcnfLetValue> {
    Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::uint32(v))
}

#[inline]
fn mk_u64_lv(v: u64) -> Obj<LcnfLetValue> {
    Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::uint64(v))
}

#[inline]
fn mk_usize_lv(v: u64) -> Obj<LcnfLetValue> {
    Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::usize(v))
}

#[inline]
fn mk_bool_lv(b: bool) -> Obj<LcnfLetValue> {
    let ctor = if b { mk_name_2("Bool", "true") } else { mk_name_2("Bool", "false") };
    Obj::<LcnfLetValue>::const_(ctor, Obj::list_of(std::iter::empty()), Obj::array_of(std::iter::empty()))
}

#[inline]
fn mk_dec_lv(phase: u8, b: bool) -> Obj<LcnfLetValue> {
    if phase == 0 {
        let ctor = if b { mk_name_2("Decidable", "isTrue") } else { mk_name_2("Decidable", "isFalse") };
        Obj::<LcnfLetValue>::const_(
            ctor,
            Obj::list_of(std::iter::empty()),
            Obj::array_of([Obj::<LcnfArg>::erased(), Obj::<LcnfArg>::erased()].into_iter()),
        )
    } else {
        mk_bool_lv(b)
    }
}

#[inline]
fn mk_fvar_lv(fv: Ref<'_, FVarId>) -> Obj<LcnfLetValue> {
    Obj::<LcnfLetValue>::fvar(fv.to_owned(), Obj::array_of(std::iter::empty()))
}

#[inline]
fn nat_is_zero(n: Ref<'_, Nat>) -> bool {
    n.small() == Some(0)
}

#[inline]
fn nat_is_one(n: Ref<'_, Nat>) -> bool {
    n.small() == Some(1)
}

fn nat_pow2_exp(n: Ref<'_, Nat>) -> Option<u64> {
    if let Some(s) = n.small() {
        let v = s as u64;
        if v != 0 && v.is_power_of_two() {
            return Some(v.trailing_zeros() as u64);
        }
        return None;
    }
    let b = n.big();
    if b.is_zero() {
        return None;
    }
    let exp = b.bits() - 1;
    if (BigInt::from(1u32) << exp) == b {
        Some(exp)
    } else {
        None
    }
}

fn get_usize_pow2_exp(x: u64) -> Option<u64> {
    let e64 = if x == 0 { 0u64 } else { 63 - x.leading_zeros() as u64 };
    let x32 = x as u32;
    let e32 = if x32 == 0 { 0u32 } else { 31 - x32.leading_zeros() };
    if (1u64 << (e64 & 63)) == x && (1u32 << (e32 & 31)) == x32 && e64 == e32 as u64 {
        Some(e64)
    } else {
        None
    }
}

trait FoldEnv {
    fn has_shift_decl(&mut self, name: Ref<'_, Name>, phase: u8) -> R<Option<bool>>;
    fn mk_type_const(&mut self, name: Obj<Name>) -> R<Obj<Expr>>;
    fn fold_get_obj_tag_nat(&mut self, overlay: &PureOverlay, args: Ref<'_, Array<LcnfArg>>) -> R<ConstFoldOut>;
}

struct MetaFoldEnv<'r, 'e, C: Core> {
    rt: &'r mut Rt<MetaHost<C>>,
    env_obj: Ref<'e, Any>,
}

impl<C: Core> FoldEnv for MetaFoldEnv<'_, '_, C> {
    fn has_shift_decl(&mut self, name: Ref<'_, Name>, phase: u8) -> R<Option<bool>> {
        Ok(env::compiler::lookup_decl_meta_in_env(self.rt, self.env_obj, name, phase)?
            .map(|opt| opt.is_some()))
    }

    fn mk_type_const(&mut self, name: Obj<Name>) -> R<Obj<Expr>> {
        terms::mk_const(self.rt, name, Obj::list_of(std::iter::empty()))
    }

    fn fold_get_obj_tag_nat(&mut self, overlay: &PureOverlay, args: Ref<'_, Array<LcnfArg>>) -> R<ConstFoldOut> {
        fold_get_obj_tag_nat(self.rt, self.env_obj, overlay, args)
    }
}

fn emit_shift_fold<E: FoldEnv>(
    fenv: &mut E,
    phase: u8,
    overlay: &mut PureOverlay,
    type_name: &str,
    shift_op: &str,
    lhs: Obj<LcnfArg>,
    exp_lit: Obj<LcnfLitValue>,
) -> R<ConstFoldOut> {
    let shift_name = mk_name_2(type_name, shift_op);
    match fenv.has_shift_decl(shift_name.borrow(), phase)? {
        Some(true) => {}
        Some(false) => return Ok(ConstFoldOut::None),
        None => return Ok(ConstFoldOut::FallbackToLean),
    }
    let ty = fenv.mk_type_const(mk_name_1(type_name))?;
    let bn = overlay.mk_fresh_x_name();
    let aux_decl = overlay.mk_let_decl(bn, ty, Obj::<LcnfLetValue>::lit(exp_lit));
    let aux_fv = aux_decl.borrow().fvar_id().to_owned();
    let mut aux: SmallVec<[Obj<LcnfCodeDecl>; 2]> = SmallVec::new();
    aux.push(Obj::<LcnfCodeDecl>::let_(aux_decl));
    let value = Obj::<LcnfLetValue>::const_(
        shift_name,
        Obj::list_of(std::iter::empty()),
        Obj::array_of([lhs, Obj::<LcnfArg>::fvar(aux_fv)].into_iter()),
    );
    Ok(ConstFoldOut::Folded { aux, value })
}

macro_rules! fold_uint_family {
    ($fn_name:ident, $ty:ty, $bits:expr, $type_str:expr, $get_lit:ident, $mk_lit:ident, $mk_lv:ident) => {
        fn $fn_name<E: FoldEnv>(
            fenv: &mut E,
            phase: u8,
            overlay: &mut PureOverlay,
            leaf: &[u8],
            args: Ref<'_, Array<LcnfArg>>,
        ) -> R<ConstFoldOut> {
            let n_args = args.len();
            match leaf {
                b"add" if n_args == 2 => {
                    let (Some(f1), Some(f2)) = (arg_fvar(args, 0), arg_fvar(args, 1)) else { return Ok(ConstFoldOut::None); };
                    let (a1, a2) = ($get_lit(overlay, f1), $get_lit(overlay, f2));
                    if let (Some(x), Some(y)) = (a1, a2) { return Ok(folded($mk_lv(x.wrapping_add(y)))); }
                    if a1 == Some(0) { return Ok(folded(mk_fvar_lv(f2))); }
                    if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1))); }
                }
                b"sub" if n_args == 2 => {
                    let (Some(f1), Some(f2)) = (arg_fvar(args, 0), arg_fvar(args, 1)) else { return Ok(ConstFoldOut::None); };
                    let (a1, a2) = ($get_lit(overlay, f1), $get_lit(overlay, f2));
                    if let (Some(x), Some(y)) = (a1, a2) { return Ok(folded($mk_lv(x.wrapping_sub(y)))); }
                    if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1))); }
                    if fvar_eq(f1, f2) { return Ok(folded($mk_lv(0))); }
                }
                b"mul" if n_args == 2 => {
                    let f1 = arg_fvar(args, 0);
                    let f2 = arg_fvar(args, 1);
                    let a1 = f1.and_then(|f| $get_lit(overlay, f));
                    let a2 = f2.and_then(|f| $get_lit(overlay, f));
                    if let (Some(x), Some(y)) = (a1, a2) { return Ok(folded($mk_lv(x.wrapping_mul(y)))); }
                    if let (Some(_), Some(f2r)) = (f1, f2) {
                        if a1 == Some(1) { return Ok(folded(mk_fvar_lv(f2r))); }
                    }
                    if let (Some(f1r), Some(_)) = (f1, f2) {
                        if a2 == Some(1) { return Ok(folded(mk_fvar_lv(f1r))); }
                    }
                    if a1 == Some(0) || a2 == Some(0) { return Ok(folded($mk_lv(0))); }
                    if let Some(x) = a1 {
                        if x != 0 && x.is_power_of_two() {
                            let exp = x.trailing_zeros() as $ty;
                            return emit_shift_fold(
                                fenv, phase, overlay, $type_str, "shiftLeft",
                                args.get(1).unwrap().to_owned(), Obj::<LcnfLitValue>::$mk_lit(exp),
                            );
                        }
                    }
                    if let Some(y) = a2 {
                        if y != 0 && y.is_power_of_two() {
                            let exp = y.trailing_zeros() as $ty;
                            return emit_shift_fold(
                                fenv, phase, overlay, $type_str, "shiftLeft",
                                args.get(0).unwrap().to_owned(), Obj::<LcnfLitValue>::$mk_lit(exp),
                            );
                        }
                    }
                }
                b"div" if n_args == 2 => {
                    let f1 = arg_fvar(args, 0);
                    let f2 = arg_fvar(args, 1);
                    let a1 = f1.and_then(|f| $get_lit(overlay, f));
                    let a2 = f2.and_then(|f| $get_lit(overlay, f));
                    if let (Some(x), Some(y)) = (a1, a2) {
                        return Ok(folded($mk_lv(if y == 0 { 0 } else { x / y })));
                    }
                    if let (Some(f1r), Some(_)) = (f1, f2) {
                        if a2 == Some(1) { return Ok(folded(mk_fvar_lv(f1r))); }
                    }
                    if a1 == Some(0) { return Ok(folded($mk_lv(0))); }
                    if let Some(y) = a2 {
                        if y != 0 && y.is_power_of_two() {
                            let exp = y.trailing_zeros() as $ty;
                            return emit_shift_fold(
                                fenv, phase, overlay, $type_str, "shiftRight",
                                args.get(0).unwrap().to_owned(), Obj::<LcnfLitValue>::$mk_lit(exp),
                            );
                        }
                    }
                }
                b"mod" if n_args == 2 => {
                    let f1 = arg_fvar(args, 0);
                    let f2 = arg_fvar(args, 1);
                    let a1 = f1.and_then(|f| $get_lit(overlay, f));
                    let a2 = f2.and_then(|f| $get_lit(overlay, f));
                    if let (Some(x), Some(y)) = (a1, a2) {
                        return Ok(folded($mk_lv(if y == 0 { x } else { x % y })));
                    }
                    if let (Some(f1r), Some(_)) = (f1, f2) {
                        if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1r))); }
                    }
                    if a1 == Some(0) || a2 == Some(1) { return Ok(folded($mk_lv(0))); }
                    if let (Some(f1r), Some(f2r)) = (f1, f2) {
                        if fvar_eq(f1r, f2r) { return Ok(folded($mk_lv(0))); }
                    }
                }
                b"shiftLeft" if n_args == 2 => {
                    let f1 = arg_fvar(args, 0);
                    let f2 = arg_fvar(args, 1);
                    let a1 = f1.and_then(|f| $get_lit(overlay, f));
                    let a2 = f2.and_then(|f| $get_lit(overlay, f));
                    if let (Some(x), Some(y)) = (a1, a2) {
                        return Ok(folded($mk_lv(x << ((y as u32) % $bits))));
                    }
                    if let (Some(f1r), Some(_)) = (f1, f2) {
                        if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1r))); }
                    }
                    if a1 == Some(0) { return Ok(folded($mk_lv(0))); }
                }
                b"shiftRight" if n_args == 2 => {
                    let f1 = arg_fvar(args, 0);
                    let f2 = arg_fvar(args, 1);
                    let a1 = f1.and_then(|f| $get_lit(overlay, f));
                    let a2 = f2.and_then(|f| $get_lit(overlay, f));
                    if let (Some(x), Some(y)) = (a1, a2) {
                        return Ok(folded($mk_lv(x >> ((y as u32) % $bits))));
                    }
                    if let (Some(f1r), Some(_)) = (f1, f2) {
                        if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1r))); }
                    }
                    if a1 == Some(0) { return Ok(folded($mk_lv(0))); }
                }
                b"land" if n_args == 2 => {
                    let f1 = arg_fvar(args, 0);
                    let f2 = arg_fvar(args, 1);
                    let a1 = f1.and_then(|f| $get_lit(overlay, f));
                    let a2 = f2.and_then(|f| $get_lit(overlay, f));
                    if let (Some(x), Some(y)) = (a1, a2) { return Ok(folded($mk_lv(x & y))); }
                    if a1 == Some(0) || a2 == Some(0) { return Ok(folded($mk_lv(0))); }
                    if let (Some(_), Some(f2r)) = (f1, f2) {
                        if a1 == Some(<$ty>::MAX) { return Ok(folded(mk_fvar_lv(f2r))); }
                    }
                    if let (Some(f1r), Some(_)) = (f1, f2) {
                        if a2 == Some(<$ty>::MAX) { return Ok(folded(mk_fvar_lv(f1r))); }
                    }
                    if let (Some(f1r), Some(f2r)) = (f1, f2) {
                        if fvar_eq(f1r, f2r) { return Ok(folded(mk_fvar_lv(f1r))); }
                    }
                }
                b"lor" if n_args == 2 => {
                    let f1 = arg_fvar(args, 0);
                    let f2 = arg_fvar(args, 1);
                    let a1 = f1.and_then(|f| $get_lit(overlay, f));
                    let a2 = f2.and_then(|f| $get_lit(overlay, f));
                    if let (Some(x), Some(y)) = (a1, a2) { return Ok(folded($mk_lv(x | y))); }
                    if let (Some(_), Some(f2r)) = (f1, f2) {
                        if a1 == Some(0) { return Ok(folded(mk_fvar_lv(f2r))); }
                    }
                    if let (Some(f1r), Some(_)) = (f1, f2) {
                        if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1r))); }
                    }
                    if a1 == Some(<$ty>::MAX) || a2 == Some(<$ty>::MAX) { return Ok(folded($mk_lv(<$ty>::MAX))); }
                    if let (Some(f1r), Some(f2r)) = (f1, f2) {
                        if fvar_eq(f1r, f2r) { return Ok(folded(mk_fvar_lv(f1r))); }
                    }
                }
                b"xor" if n_args == 2 => {
                    let (Some(f1), Some(f2)) = (arg_fvar(args, 0), arg_fvar(args, 1)) else { return Ok(ConstFoldOut::None); };
                    let (a1, a2) = ($get_lit(overlay, f1), $get_lit(overlay, f2));
                    if let (Some(x), Some(y)) = (a1, a2) { return Ok(folded($mk_lv(x ^ y))); }
                    if a1 == Some(0) { return Ok(folded(mk_fvar_lv(f2))); }
                    if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1))); }
                    if fvar_eq(f1, f2) { return Ok(folded($mk_lv(0))); }
                }
                b"complement" if n_args == 1 => {
                    if let Some(x) = arg_fvar(args, 0).and_then(|f| $get_lit(overlay, f)) {
                        return Ok(folded($mk_lv(!x)));
                    }
                }
                b"neg" if n_args == 1 => {
                    if let Some(x) = arg_fvar(args, 0).and_then(|f| $get_lit(overlay, f)) {
                        return Ok(folded($mk_lv(x.wrapping_neg())));
                    }
                }
                b"decEq" if n_args == 2 => {
                    if let (Some(x), Some(y)) = (
                        arg_fvar(args, 0).and_then(|f| $get_lit(overlay, f)),
                        arg_fvar(args, 1).and_then(|f| $get_lit(overlay, f)),
                    ) {
                        return Ok(folded(mk_dec_lv(phase, x == y)));
                    }
                }
                b"decLt" if n_args == 2 => {
                    if let (Some(x), Some(y)) = (
                        arg_fvar(args, 0).and_then(|f| $get_lit(overlay, f)),
                        arg_fvar(args, 1).and_then(|f| $get_lit(overlay, f)),
                    ) {
                        return Ok(folded(mk_dec_lv(phase, x < y)));
                    }
                }
                b"decLe" if n_args == 2 => {
                    if let (Some(x), Some(y)) = (
                        arg_fvar(args, 0).and_then(|f| $get_lit(overlay, f)),
                        arg_fvar(args, 1).and_then(|f| $get_lit(overlay, f)),
                    ) {
                        return Ok(folded(mk_dec_lv(phase, x <= y)));
                    }
                }
                b"ofNat" if n_args == 1 => {
                    if let Some(n) = arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)) {
                        return Ok(folded($mk_lv(n.to_u64_wrapping() as $ty)));
                    }
                }
                b"ofNatLT" if n_args == 2 => {
                    if let Some(n) = arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)) {
                        return Ok(folded($mk_lv(n.to_u64_wrapping() as $ty)));
                    }
                }
                b"ofNatClamp" if n_args == 1 => {
                    if let Some(n) = arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)) {
                        return Ok(folded($mk_lv(n.to_machine::<$ty>().unwrap_or(<$ty>::MAX))));
                    }
                }
                b"toNat" if n_args == 1 => {
                    if let Some(x) = arg_fvar(args, 0).and_then(|f| $get_lit(overlay, f)) {
                        return Ok(folded(mk_nat_lv(Obj::<Nat>::of_u64(x as u64))));
                    }
                }
                b"toUInt8" if n_args == 1 && $bits != 8 => {
                    if let Some(x) = arg_fvar(args, 0).and_then(|f| $get_lit(overlay, f)) {
                        return Ok(folded(mk_u8_lv(x as u8)));
                    }
                }
                b"toUInt16" if n_args == 1 && $bits != 16 => {
                    if let Some(x) = arg_fvar(args, 0).and_then(|f| $get_lit(overlay, f)) {
                        return Ok(folded(mk_u16_lv(x as u16)));
                    }
                }
                b"toUInt32" if n_args == 1 && $bits != 32 => {
                    if let Some(x) = arg_fvar(args, 0).and_then(|f| $get_lit(overlay, f)) {
                        return Ok(folded(mk_u32_lv(x as u32)));
                    }
                }
                b"toUInt64" if n_args == 1 && $bits != 64 => {
                    if let Some(x) = arg_fvar(args, 0).and_then(|f| $get_lit(overlay, f)) {
                        return Ok(folded(mk_u64_lv(x as u64)));
                    }
                }
                b"toUSize" if n_args == 1 => {
                    if let Some(x) = arg_fvar(args, 0).and_then(|f| $get_lit(overlay, f)) {
                        let r64 = x as u64;
                        let r32 = x as u32;
                        if (r64 as u32) == r32 {
                            return Ok(folded(mk_usize_lv(r64)));
                        }
                    }
                }
                _ => {}
            }
            Ok(ConstFoldOut::None)
        }
    };
}

fold_uint_family!(fold_uint8, u8, 8, "UInt8", get_u8_lit, uint8, mk_u8_lv);
fold_uint_family!(fold_uint16, u16, 16, "UInt16", get_u16_lit, uint16, mk_u16_lv);
fold_uint_family!(fold_uint32, u32, 32, "UInt32", get_u32_lit, uint32, mk_u32_lv);
fold_uint_family!(fold_uint64, u64, 64, "UInt64", get_u64_lit, uint64, mk_u64_lv);

fn fold_usize<E: FoldEnv>(
    fenv: &mut E,
    phase: u8,
    overlay: &mut PureOverlay,
    leaf: &[u8],
    args: Ref<'_, Array<LcnfArg>>,
) -> R<ConstFoldOut> {
    let n_args = args.len();
    #[inline]
    fn bin_usize(x: u64, y: u64, f64: fn(u64, u64) -> u64, f32: fn(u32, u32) -> u32) -> Option<Obj<LcnfLetValue>> {
        let r64 = f64(x, y);
        let r32 = f32(x as u32, y as u32);
        ((r64 as u32) == r32).then(|| mk_usize_lv(r64))
    }
    match leaf {
        b"add" if n_args == 2 => {
            let (Some(f1), Some(f2)) = (arg_fvar(args, 0), arg_fvar(args, 1)) else { return Ok(ConstFoldOut::None); };
            let (a1, a2) = (get_usize_lit(overlay, f1), get_usize_lit(overlay, f2));
            if let (Some(x), Some(y)) = (a1, a2) {
                if let Some(v) = bin_usize(x, y, u64::wrapping_add, u32::wrapping_add) { return Ok(folded(v)); }
            }
            if a1 == Some(0) { return Ok(folded(mk_fvar_lv(f2))); }
            if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1))); }
        }
        b"sub" if n_args == 2 => {
            let (Some(f1), Some(f2)) = (arg_fvar(args, 0), arg_fvar(args, 1)) else { return Ok(ConstFoldOut::None); };
            let (a1, a2) = (get_usize_lit(overlay, f1), get_usize_lit(overlay, f2));
            if let (Some(x), Some(y)) = (a1, a2) {
                if let Some(v) = bin_usize(x, y, u64::wrapping_sub, u32::wrapping_sub) { return Ok(folded(v)); }
            }
            if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1))); }
            if fvar_eq(f1, f2) { return Ok(folded(mk_usize_lv(0))); }
        }
        b"mul" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_usize_lit(overlay, f));
            let a2 = f2.and_then(|f| get_usize_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                if let Some(v) = bin_usize(x, y, u64::wrapping_mul, u32::wrapping_mul) { return Ok(folded(v)); }
            }
            if let (Some(_), Some(f2r)) = (f1, f2) {
                if a1 == Some(1) { return Ok(folded(mk_fvar_lv(f2r))); }
            }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2 == Some(1) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if a1 == Some(0) || a2 == Some(0) { return Ok(folded(mk_usize_lv(0))); }
            if let Some(x) = a1 {
                if let Some(exp) = get_usize_pow2_exp(x) {
                    return emit_shift_fold(
                        fenv, phase, overlay, "USize", "shiftLeft",
                        args.get(1).unwrap().to_owned(), Obj::<LcnfLitValue>::usize(exp),
                    );
                }
            }
            if let Some(y) = a2 {
                if let Some(exp) = get_usize_pow2_exp(y) {
                    return emit_shift_fold(
                        fenv, phase, overlay, "USize", "shiftLeft",
                        args.get(0).unwrap().to_owned(), Obj::<LcnfLitValue>::usize(exp),
                    );
                }
            }
        }
        b"div" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_usize_lit(overlay, f));
            let a2 = f2.and_then(|f| get_usize_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                if let Some(v) = bin_usize(x, y, |a, b| if b == 0 { 0 } else { a / b }, |a, b| if b == 0 { 0 } else { a / b }) {
                    return Ok(folded(v));
                }
            }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2 == Some(1) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if a1 == Some(0) { return Ok(folded(mk_usize_lv(0))); }
            if let Some(y) = a2 {
                if let Some(exp) = get_usize_pow2_exp(y) {
                    return emit_shift_fold(
                        fenv, phase, overlay, "USize", "shiftRight",
                        args.get(0).unwrap().to_owned(), Obj::<LcnfLitValue>::usize(exp),
                    );
                }
            }
        }
        b"mod" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_usize_lit(overlay, f));
            let a2 = f2.and_then(|f| get_usize_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                if let Some(v) = bin_usize(x, y, |a, b| if b == 0 { a } else { a % b }, |a, b| if b == 0 { a } else { a % b }) {
                    return Ok(folded(v));
                }
            }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if a1 == Some(0) || a2 == Some(1) { return Ok(folded(mk_usize_lv(0))); }
            if let (Some(f1r), Some(f2r)) = (f1, f2) {
                if fvar_eq(f1r, f2r) { return Ok(folded(mk_usize_lv(0))); }
            }
        }
        b"shiftLeft" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_usize_lit(overlay, f));
            let a2 = f2.and_then(|f| get_usize_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                if let Some(v) = bin_usize(x, y, |a, b| a << (b & 63), |a, b| a << (b & 31)) {
                    return Ok(folded(v));
                }
            }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if a1 == Some(0) { return Ok(folded(mk_usize_lv(0))); }
        }
        b"shiftRight" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_usize_lit(overlay, f));
            let a2 = f2.and_then(|f| get_usize_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                if let Some(v) = bin_usize(x, y, |a, b| a >> (b & 63), |a, b| a >> (b & 31)) {
                    return Ok(folded(v));
                }
            }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if a1 == Some(0) { return Ok(folded(mk_usize_lv(0))); }
        }
        b"land" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_usize_lit(overlay, f));
            let a2 = f2.and_then(|f| get_usize_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                if let Some(v) = bin_usize(x, y, |a, b| a & b, |a, b| a & b) { return Ok(folded(v)); }
            }
            if a1 == Some(0) || a2 == Some(0) { return Ok(folded(mk_usize_lv(0))); }
            if let (Some(_), Some(f2r)) = (f1, f2) {
                if a1 == Some(u64::MAX) { return Ok(folded(mk_fvar_lv(f2r))); }
            }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2 == Some(u64::MAX) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if let (Some(f1r), Some(f2r)) = (f1, f2) {
                if fvar_eq(f1r, f2r) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
        }
        b"lor" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_usize_lit(overlay, f));
            let a2 = f2.and_then(|f| get_usize_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                if let Some(v) = bin_usize(x, y, |a, b| a | b, |a, b| a | b) { return Ok(folded(v)); }
            }
            if let (Some(_), Some(f2r)) = (f1, f2) {
                if a1 == Some(0) { return Ok(folded(mk_fvar_lv(f2r))); }
            }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if a1 == Some(u64::MAX) || a2 == Some(u64::MAX) { return Ok(folded(mk_usize_lv(u64::MAX))); }
            if let (Some(f1r), Some(f2r)) = (f1, f2) {
                if fvar_eq(f1r, f2r) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
        }
        b"xor" if n_args == 2 => {
            let (Some(f1), Some(f2)) = (arg_fvar(args, 0), arg_fvar(args, 1)) else { return Ok(ConstFoldOut::None); };
            let (a1, a2) = (get_usize_lit(overlay, f1), get_usize_lit(overlay, f2));
            if let (Some(x), Some(y)) = (a1, a2) {
                if let Some(v) = bin_usize(x, y, |a, b| a ^ b, |a, b| a ^ b) { return Ok(folded(v)); }
            }
            if a1 == Some(0) { return Ok(folded(mk_fvar_lv(f2))); }
            if a2 == Some(0) { return Ok(folded(mk_fvar_lv(f1))); }
            if fvar_eq(f1, f2) { return Ok(folded(mk_usize_lv(0))); }
        }
        b"neg" if n_args == 1 => {
            if let Some(x) = arg_fvar(args, 0).and_then(|f| get_usize_lit(overlay, f)) {
                let r64 = x.wrapping_neg();
                let r32 = (x as u32).wrapping_neg();
                if (r64 as u32) == r32 {
                    return Ok(folded(mk_usize_lv(r64)));
                }
            }
        }
        b"decEq" if n_args == 2 => {
            if let (Some(x), Some(y)) = (
                arg_fvar(args, 0).and_then(|f| get_usize_lit(overlay, f)),
                arg_fvar(args, 1).and_then(|f| get_usize_lit(overlay, f)),
            ) {
                let r64 = x == y;
                let r32 = (x as u32) == (y as u32);
                if r64 == r32 { return Ok(folded(mk_dec_lv(phase, r64))); }
            }
        }
        b"decLt" if n_args == 2 => {
            if let (Some(x), Some(y)) = (
                arg_fvar(args, 0).and_then(|f| get_usize_lit(overlay, f)),
                arg_fvar(args, 1).and_then(|f| get_usize_lit(overlay, f)),
            ) {
                let r64 = x < y;
                let r32 = (x as u32) < (y as u32);
                if r64 == r32 { return Ok(folded(mk_dec_lv(phase, r64))); }
            }
        }
        b"decLe" if n_args == 2 => {
            if let (Some(x), Some(y)) = (
                arg_fvar(args, 0).and_then(|f| get_usize_lit(overlay, f)),
                arg_fvar(args, 1).and_then(|f| get_usize_lit(overlay, f)),
            ) {
                let r64 = x <= y;
                let r32 = (x as u32) <= (y as u32);
                if r64 == r32 { return Ok(folded(mk_dec_lv(phase, r64))); }
            }
        }
        b"ofNat" if n_args == 1 => {
            if let Some(n) = arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)) {
                return Ok(folded(mk_usize_lv(n.to_u64_wrapping())));
            }
        }
        b"ofNatClamp" if n_args == 1 => {
            if let Some(n) = arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)) {
                let r64 = n.to_machine::<u64>().unwrap_or(u64::MAX);
                let r32 = n.to_machine::<u32>().unwrap_or(u32::MAX);
                if (r64 as u32) == r32 {
                    return Ok(folded(mk_usize_lv(r64)));
                }
            }
        }
        b"toNat" if n_args == 1 => {
            if let Some(x) = arg_fvar(args, 0).and_then(|f| get_usize_lit(overlay, f)) {
                if (x as u32 as u64) == x {
                    return Ok(folded(mk_nat_lv(Obj::<Nat>::of_u64(x))));
                }
            }
        }
        b"toUInt8" if n_args == 1 => {
            if let Some(x) = arg_fvar(args, 0).and_then(|f| get_usize_lit(overlay, f)) {
                return Ok(folded(mk_u8_lv(x as u8)));
            }
        }
        b"toUInt16" if n_args == 1 => {
            if let Some(x) = arg_fvar(args, 0).and_then(|f| get_usize_lit(overlay, f)) {
                return Ok(folded(mk_u16_lv(x as u16)));
            }
        }
        b"toUInt32" if n_args == 1 => {
            if let Some(x) = arg_fvar(args, 0).and_then(|f| get_usize_lit(overlay, f)) {
                return Ok(folded(mk_u32_lv(x as u32)));
            }
        }
        b"toUInt64" if n_args == 1 => {
            if let Some(x) = arg_fvar(args, 0).and_then(|f| get_usize_lit(overlay, f)) {
                if (x as u32 as u64) == x {
                    return Ok(folded(mk_u64_lv(x)));
                }
            }
        }
        _ => {}
    }
    Ok(ConstFoldOut::None)
}

fn fold_nat<E: FoldEnv>(
    fenv: &mut E,
    phase: u8,
    overlay: &mut PureOverlay,
    leaf: &[u8],
    args: Ref<'_, Array<LcnfArg>>,
) -> R<ConstFoldOut> {
    let n_args = args.len();
    match leaf {
        b"succ" if n_args == 1 => {
            if let Some(x) = arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)) {
                let res = match x.small() {
                    Some(s) => Obj::<Nat>::of_u64((s as u64) + 1),
                    None => Obj::<Nat>::of_big(x.big() + 1u32),
                };
                return Ok(folded(mk_nat_lv(res)));
            }
        }
        b"reprFast" if n_args == 1 => {
            if let Some(x) = arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)) {
                let s = match x.small() {
                    Some(n) => n.to_string(),
                    None => x.big().to_string(),
                };
                return Ok(folded(mk_str_lv(Obj::<Str>::string_of(&s))));
            }
        }
        b"add" if n_args == 2 => {
            let (Some(f1), Some(f2)) = (arg_fvar(args, 0), arg_fvar(args, 1)) else { return Ok(ConstFoldOut::None); };
            let (a1, a2) = (get_nat_lit(overlay, f1), get_nat_lit(overlay, f2));
            if let (Some(x), Some(y)) = (a1, a2) {
                let res = match (x.small(), y.small()) {
                    (Some(a), Some(b)) => (a as u64).checked_add(b as u64).map(Obj::<Nat>::of_u64).unwrap_or_else(|| Obj::<Nat>::of_big(x.big() + y.big())),
                    _ => Obj::<Nat>::of_big(x.big() + y.big()),
                };
                return Ok(folded(mk_nat_lv(res)));
            }
            if a1.is_some_and(nat_is_zero) { return Ok(folded(mk_fvar_lv(f2))); }
            if a2.is_some_and(nat_is_zero) { return Ok(folded(mk_fvar_lv(f1))); }
        }
        b"sub" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_nat_lit(overlay, f));
            let a2 = f2.and_then(|f| get_nat_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                let res = match (x.small(), y.small()) {
                    (Some(a), Some(b)) => Obj::<Nat>::small(a.saturating_sub(b)),
                    _ => {
                        let (xb, yb) = (x.big(), y.big());
                        if xb > yb { Obj::<Nat>::of_big(xb - yb) } else { Obj::<Nat>::small(0) }
                    }
                };
                return Ok(folded(mk_nat_lv(res)));
            }
            if a1.is_some_and(nat_is_zero) { return Ok(folded(mk_nat_lv(Obj::<Nat>::small(0)))); }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2.is_some_and(nat_is_zero) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if let (Some(f1r), Some(f2r)) = (f1, f2) {
                if fvar_eq(f1r, f2r) { return Ok(folded(mk_nat_lv(Obj::<Nat>::small(0)))); }
            }
        }
        b"mul" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_nat_lit(overlay, f));
            let a2 = f2.and_then(|f| get_nat_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                let res = match (x.small(), y.small()) {
                    (Some(a), Some(b)) => (a as u64).checked_mul(b as u64).map(Obj::<Nat>::of_u64).unwrap_or_else(|| Obj::<Nat>::of_big(x.big() * y.big())),
                    _ => Obj::<Nat>::of_big(x.big() * y.big()),
                };
                return Ok(folded(mk_nat_lv(res)));
            }
            if let (Some(_), Some(f2r)) = (f1, f2) {
                if a1.is_some_and(nat_is_one) { return Ok(folded(mk_fvar_lv(f2r))); }
            }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2.is_some_and(nat_is_one) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if a1.is_some_and(nat_is_zero) || a2.is_some_and(nat_is_zero) {
                return Ok(folded(mk_nat_lv(Obj::<Nat>::small(0))));
            }
        }
        b"div" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_nat_lit(overlay, f));
            let a2 = f2.and_then(|f| get_nat_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                let res = match (x.small(), y.small()) {
                    (Some(a), Some(b)) => Obj::<Nat>::small(if b == 0 { 0 } else { a / b }),
                    _ => {
                        let yb = y.big();
                        if yb.is_zero() { Obj::<Nat>::small(0) } else { Obj::<Nat>::of_big(x.big() / yb) }
                    }
                };
                return Ok(folded(mk_nat_lv(res)));
            }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2.is_some_and(nat_is_one) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if a1.is_some_and(nat_is_zero) { return Ok(folded(mk_nat_lv(Obj::<Nat>::small(0)))); }
            if let Some(y) = a2 {
                if let Some(exp) = nat_pow2_exp(y) {
                    return emit_shift_fold(
                        fenv, phase, overlay, "Nat", "shiftRight",
                        args.get(0).unwrap().to_owned(), Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(exp)),
                    );
                }
            }
        }
        b"mod" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_nat_lit(overlay, f));
            let a2 = f2.and_then(|f| get_nat_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                let res = match (x.small(), y.small()) {
                    (Some(a), Some(b)) => Obj::<Nat>::small(if b == 0 { a } else { a % b }),
                    _ => {
                        let yb = y.big();
                        if yb.is_zero() { x.to_owned() } else { Obj::<Nat>::of_big(x.big() % yb) }
                    }
                };
                return Ok(folded(mk_nat_lv(res)));
            }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2.is_some_and(nat_is_zero) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if a1.is_some_and(nat_is_zero) || a2.is_some_and(nat_is_one) {
                return Ok(folded(mk_nat_lv(Obj::<Nat>::small(0))));
            }
            if let (Some(f1r), Some(f2r)) = (f1, f2) {
                if fvar_eq(f1r, f2r) { return Ok(folded(mk_nat_lv(Obj::<Nat>::small(0)))); }
            }
        }
        b"shiftLeft" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_nat_lit(overlay, f));
            let a2 = f2.and_then(|f| get_nat_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                if nat_is_zero(x) { return Ok(folded(mk_nat_lv(Obj::<Nat>::small(0)))); }
                if let (Some(a), Some(b)) = (x.small(), y.small()) {
                    let (a64, b64) = (a as u64, b as u64);
                    if b64 < 64 && ((a64 << b64) >> b64) == a64 {
                        return Ok(folded(mk_nat_lv(Obj::<Nat>::of_u64(a64 << b64))));
                    }
                }
                let Some(sh) = y.to_machine::<usize>() else { return Ok(ConstFoldOut::FallbackToLean); };
                if sh > 65536 { return Ok(ConstFoldOut::FallbackToLean); }
                return Ok(folded(mk_nat_lv(Obj::<Nat>::of_big(x.big() << sh))));
            }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2.is_some_and(nat_is_zero) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if a1.is_some_and(nat_is_zero) { return Ok(folded(mk_nat_lv(Obj::<Nat>::small(0)))); }
        }
        b"shiftRight" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_nat_lit(overlay, f));
            let a2 = f2.and_then(|f| get_nat_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                let res = match (x.small(), y.small()) {
                    (Some(a), Some(b)) => Obj::<Nat>::small(if b >= usize::BITS as usize { 0 } else { a >> b }),
                    _ => match y.to_machine::<usize>() {
                        Some(sh) => Obj::<Nat>::of_big(x.big() >> sh),
                        None => Obj::<Nat>::small(0),
                    },
                };
                return Ok(folded(mk_nat_lv(res)));
            }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2.is_some_and(nat_is_zero) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if a1.is_some_and(nat_is_zero) { return Ok(folded(mk_nat_lv(Obj::<Nat>::small(0)))); }
        }
        b"land" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_nat_lit(overlay, f));
            let a2 = f2.and_then(|f| get_nat_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                let res = match (x.small(), y.small()) {
                    (Some(a), Some(b)) => Obj::<Nat>::small(a & b),
                    _ => Obj::<Nat>::of_big(x.big() & y.big()),
                };
                return Ok(folded(mk_nat_lv(res)));
            }
            if a1.is_some_and(nat_is_zero) || a2.is_some_and(nat_is_zero) {
                return Ok(folded(mk_nat_lv(Obj::<Nat>::small(0))));
            }
            if let (Some(f1r), Some(f2r)) = (f1, f2) {
                if fvar_eq(f1r, f2r) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
        }
        b"lor" if n_args == 2 => {
            let (Some(f1), Some(f2)) = (arg_fvar(args, 0), arg_fvar(args, 1)) else { return Ok(ConstFoldOut::None); };
            let (a1, a2) = (get_nat_lit(overlay, f1), get_nat_lit(overlay, f2));
            if let (Some(x), Some(y)) = (a1, a2) {
                let res = match (x.small(), y.small()) {
                    (Some(a), Some(b)) => Obj::<Nat>::small(a | b),
                    _ => Obj::<Nat>::of_big(x.big() | y.big()),
                };
                return Ok(folded(mk_nat_lv(res)));
            }
            if a1.is_some_and(nat_is_zero) { return Ok(folded(mk_fvar_lv(f2))); }
            if a2.is_some_and(nat_is_zero) { return Ok(folded(mk_fvar_lv(f1))); }
            if fvar_eq(f1, f2) { return Ok(folded(mk_fvar_lv(f1))); }
        }
        b"xor" if n_args == 2 => {
            let (Some(f1), Some(f2)) = (arg_fvar(args, 0), arg_fvar(args, 1)) else { return Ok(ConstFoldOut::None); };
            let (a1, a2) = (get_nat_lit(overlay, f1), get_nat_lit(overlay, f2));
            if let (Some(x), Some(y)) = (a1, a2) {
                let res = match (x.small(), y.small()) {
                    (Some(a), Some(b)) => Obj::<Nat>::small(a ^ b),
                    _ => Obj::<Nat>::of_big(x.big() ^ y.big()),
                };
                return Ok(folded(mk_nat_lv(res)));
            }
            if a1.is_some_and(nat_is_zero) { return Ok(folded(mk_fvar_lv(f2))); }
            if a2.is_some_and(nat_is_zero) { return Ok(folded(mk_fvar_lv(f1))); }
            if fvar_eq(f1, f2) { return Ok(folded(mk_nat_lv(Obj::<Nat>::small(0)))); }
        }
        b"pow" if n_args == 2 => {
            let f1 = arg_fvar(args, 0);
            let f2 = arg_fvar(args, 1);
            let a1 = f1.and_then(|f| get_nat_lit(overlay, f));
            let a2 = f2.and_then(|f| get_nat_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                if let Some(exp) = y.small() {
                    if exp < 256 {
                        let res = match x.small() {
                            Some(a) => (a as u64).checked_pow(exp as u32).map(Obj::<Nat>::of_u64).unwrap_or_else(|| Obj::<Nat>::of_big(num_traits::pow(x.big(), exp))),
                            None => Obj::<Nat>::of_big(num_traits::pow(x.big(), exp)),
                        };
                        return Ok(folded(mk_nat_lv(res)));
                    }
                }
            }
            if let (Some(f1r), Some(_)) = (f1, f2) {
                if a2.is_some_and(nat_is_one) { return Ok(folded(mk_fvar_lv(f1r))); }
            }
            if a2.is_some_and(nat_is_zero) || a1.is_some_and(nat_is_one) {
                return Ok(folded(mk_nat_lv(Obj::<Nat>::small(1))));
            }
        }
        b"nextPowerOfTwo" if n_args == 1 => {
            if let Some(x) = arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)) {
                let res = match x.small() {
                    Some(n) if n <= 1 => Obj::<Nat>::small(1),
                    Some(n) => {
                        let u = n as u64;
                        if u <= (1u64 << 63) {
                            Obj::<Nat>::of_u64(u.next_power_of_two())
                        } else {
                            Obj::<Nat>::of_big(BigInt::from(1u32) << 64)
                        }
                    }
                    None => {
                        let bm1 = x.big() - 1u32;
                        Obj::<Nat>::of_big(BigInt::from(1u32) << bm1.bits())
                    }
                };
                return Ok(folded(mk_nat_lv(res)));
            }
        }
        b"decEq" if n_args == 2 => {
            if let (Some(x), Some(y)) = (
                arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)),
                arg_fvar(args, 1).and_then(|f| get_nat_lit(overlay, f)),
            ) {
                return Ok(folded(mk_dec_lv(phase, x.eq(y))));
            }
        }
        b"decLt" if n_args == 2 => {
            if let (Some(x), Some(y)) = (
                arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)),
                arg_fvar(args, 1).and_then(|f| get_nat_lit(overlay, f)),
            ) {
                return Ok(folded(mk_dec_lv(phase, x.lt(y))));
            }
        }
        b"decLe" if n_args == 2 => {
            if let (Some(x), Some(y)) = (
                arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)),
                arg_fvar(args, 1).and_then(|f| get_nat_lit(overlay, f)),
            ) {
                return Ok(folded(mk_dec_lv(phase, !y.lt(x))));
            }
        }
        b"beq" if n_args == 2 => {
            if let (Some(x), Some(y)) = (
                arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)),
                arg_fvar(args, 1).and_then(|f| get_nat_lit(overlay, f)),
            ) {
                return Ok(folded(mk_bool_lv(x.eq(y))));
            }
        }
        b"ble" if n_args == 2 => {
            let a1 = arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f));
            let a2 = arg_fvar(args, 1).and_then(|f| get_nat_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) { return Ok(folded(mk_bool_lv(!y.lt(x)))); }
            if a1.is_some_and(nat_is_zero) { return Ok(folded(mk_bool_lv(true))); }
        }
        b"blt" if n_args == 2 => {
            let a1 = arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f));
            let a2 = arg_fvar(args, 1).and_then(|f| get_nat_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) { return Ok(folded(mk_bool_lv(x.lt(y)))); }
            if a2.is_some_and(nat_is_zero) { return Ok(folded(mk_bool_lv(false))); }
        }
        b"testBit" if n_args == 2 => {
            let a1 = arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f));
            let a2 = arg_fvar(args, 1).and_then(|f| get_nat_lit(overlay, f));
            if let (Some(x), Some(y)) = (a1, a2) {
                let bit = match (x.small(), y.small()) {
                    (Some(n), Some(i)) => i < usize::BITS as usize && ((n >> i) & 1) != 0,
                    _ => match y.to_machine::<u64>() {
                        Some(i) => x.big().bit(i),
                        None => false,
                    },
                };
                return Ok(folded(mk_bool_lv(bit)));
            }
            if a1.is_some_and(nat_is_zero) { return Ok(folded(mk_bool_lv(false))); }
        }
        b"ctorIdx" if n_args == 1 => {
            if let Some(x) = arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)) {
                let idx = if nat_is_zero(x) { 0 } else { 1 };
                return Ok(folded(mk_nat_lv(Obj::<Nat>::small(idx))));
            }
        }
        _ => {}
    }
    Ok(ConstFoldOut::None)
}

fn fold_bool(phase: u8, overlay: &PureOverlay, leaf: &[u8], args: Ref<'_, Array<LcnfArg>>) -> ConstFoldOut {
    let n_args = args.len();
    match leaf {
        b"decEq" if n_args == 2 => {
            if let (Some(x), Some(y)) = (
                arg_fvar(args, 0).and_then(|f| get_bool_lit(overlay, f)),
                arg_fvar(args, 1).and_then(|f| get_bool_lit(overlay, f)),
            ) {
                return folded(mk_dec_lv(phase, x == y));
            }
        }
        b"toNat" if n_args == 1 => {
            if let Some(b) = arg_fvar(args, 0).and_then(|f| get_bool_lit(overlay, f)) {
                return folded(mk_nat_lv(Obj::<Nat>::small(b as usize)));
            }
        }
        b"toUInt8" if n_args == 1 => {
            if let Some(b) = arg_fvar(args, 0).and_then(|f| get_bool_lit(overlay, f)) {
                return folded(mk_u8_lv(b as u8));
            }
        }
        b"toUInt16" if n_args == 1 => {
            if let Some(b) = arg_fvar(args, 0).and_then(|f| get_bool_lit(overlay, f)) {
                return folded(mk_u16_lv(b as u16));
            }
        }
        b"toUInt32" if n_args == 1 => {
            if let Some(b) = arg_fvar(args, 0).and_then(|f| get_bool_lit(overlay, f)) {
                return folded(mk_u32_lv(b as u32));
            }
        }
        b"toUInt64" if n_args == 1 => {
            if let Some(b) = arg_fvar(args, 0).and_then(|f| get_bool_lit(overlay, f)) {
                return folded(mk_u64_lv(b as u64));
            }
        }
        b"toUSize" if n_args == 1 => {
            if let Some(b) = arg_fvar(args, 0).and_then(|f| get_bool_lit(overlay, f)) {
                return folded(mk_usize_lv(b as u64));
            }
        }
        _ => {}
    }
    ConstFoldOut::None
}

fn fold_string(phase: u8, overlay: &PureOverlay, leaf: &[u8], args: Ref<'_, Array<LcnfArg>>) -> ConstFoldOut {
    let n_args = args.len();
    match leaf {
        b"decEq" if n_args == 2 => {
            if let (Some(x), Some(y)) = (
                arg_fvar(args, 0).and_then(|f| get_str_lit(overlay, f)),
                arg_fvar(args, 1).and_then(|f| get_str_lit(overlay, f)),
            ) {
                return folded(mk_dec_lv(phase, x.bytes() == y.bytes()));
            }
        }
        b"append" if n_args == 2 => {
            let (Some(f1), Some(f2)) = (arg_fvar(args, 0), arg_fvar(args, 1)) else { return ConstFoldOut::None; };
            let (a1, a2) = (get_str_lit(overlay, f1), get_str_lit(overlay, f2));
            if let (Some(x), Some(y)) = (a1, a2) {
                let mut s = String::with_capacity(x.bytes().len() + y.bytes().len());
                s.push_str(x.as_str());
                s.push_str(y.as_str());
                return folded(mk_str_lv(Obj::<Str>::string_of(&s)));
            }
            if a1.is_some_and(|s| s.bytes().is_empty()) { return folded(mk_fvar_lv(f2)); }
            if a2.is_some_and(|s| s.bytes().is_empty()) { return folded(mk_fvar_lv(f1)); }
        }
        b"length" if n_args == 1 => {
            if let Some(s) = arg_fvar(args, 0).and_then(|f| get_str_lit(overlay, f)) {
                let len = s.as_str().chars().count();
                return folded(mk_nat_lv(Obj::<Nat>::of_u64(len as u64)));
            }
        }
        b"push" if n_args == 2 => {
            if let (Some(s), Some(c)) = (
                arg_fvar(args, 0).and_then(|f| get_str_lit(overlay, f)),
                arg_fvar(args, 1).and_then(|f| get_char_lit(overlay, f)),
            ) {
                let mut out = String::with_capacity(s.bytes().len() + c.len_utf8());
                out.push_str(s.as_str());
                out.push(c);
                return folded(mk_str_lv(Obj::<Str>::string_of(&out)));
            }
        }
        b"hash" if n_args == 1 => {
            if let Some(s) = arg_fvar(args, 0).and_then(|f| get_str_lit(overlay, f)) {
                return folded(mk_u64_lv(lean_rt::name::string_hash(s.bytes())));
            }
        }
        b"utf8ByteSize" if n_args == 1 => {
            if let Some(s) = arg_fvar(args, 0).and_then(|f| get_str_lit(overlay, f)) {
                return folded(mk_nat_lv(Obj::<Nat>::of_u64(s.bytes().len() as u64)));
            }
        }
        _ => {}
    }
    ConstFoldOut::None
}

fn fold_char(phase: u8, overlay: &PureOverlay, leaf: &[u8], args: Ref<'_, Array<LcnfArg>>) -> ConstFoldOut {
    let n_args = args.len();
    match leaf {
        b"ofNat" if n_args == 1 && phase >= 1 => {
            if let Some(n) = arg_fvar(args, 0).and_then(|f| get_nat_lit(overlay, f)) {
                let c = n.to_machine::<u32>().and_then(char::from_u32).unwrap_or('\0');
                return folded(mk_u32_lv(c as u32));
            }
        }
        b"utf8Size" if n_args == 1 => {
            if let Some(c) = arg_fvar(args, 0).and_then(|f| get_char_lit(overlay, f)) {
                return folded(mk_nat_lv(Obj::<Nat>::small(c.len_utf8())));
            }
        }
        _ => {}
    }
    ConstFoldOut::None
}

fn fold_get_obj_tag_nat<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    env_obj: Ref<'_, Any>,
    overlay: &PureOverlay,
    args: Ref<'_, Array<LcnfArg>>,
) -> R<ConstFoldOut> {
    if args.len() != 2 {
        return Ok(ConstFoldOut::None);
    }
    let Some(fv) = arg_fvar(args, 1) else { return Ok(ConstFoldOut::None); };
    let Some(LcnfLetValueView::Const(c)) = get_let_val(overlay, fv).map(|v| v.view()) else {
        return Ok(ConstFoldOut::None);
    };
    let decl_name = c.decl_name().to_owned();
    let Some(ctor_opt) = env::ctor_val_obj_in_env(rt, env_obj, decl_name.borrow())? else {
        return Ok(ConstFoldOut::FallbackToLean);
    };
    let Some(ctor_val) = ctor_opt else {
        return Ok(ConstFoldOut::None);
    };
    let induct = ctor_val.borrow().induct().to_owned();
    if lcnf_types::is_runtime_builtin_lean_name(induct.borrow()) {
        return Ok(ConstFoldOut::None);
    }
    let Some(num_ctors_opt) = env::induct_num_ctors_in_env(rt, env_obj, induct.borrow())? else {
        return Ok(ConstFoldOut::FallbackToLean);
    };
    let Some(num_ctors) = num_ctors_opt else {
        return Ok(ConstFoldOut::None);
    };
    if num_ctors == 1 {
        return Ok(ConstFoldOut::None);
    }
    Ok(folded(mk_nat_lv(ctor_val.borrow().cidx().to_owned())))
}

fn try_builtin_constant_fold_with<E: FoldEnv>(
    fenv: &mut E,
    phase: u8,
    overlay: &mut PureOverlay,
    name: Ref<'_, Name>,
    args: Ref<'_, Array<LcnfArg>>,
) -> R<ConstFoldOut> {
    let NameView::Str(leaf_s) = name.view() else {
        return Ok(ConstFoldOut::None);
    };
    let leaf = leaf_s.str().bytes();
    match leaf_s.pre().view() {
        NameView::Anonymous => match leaf {
            b"mixHash" if args.len() == 2 => {
                if let (Some(x), Some(y)) = (
                    arg_fvar(args, 0).and_then(|f| get_u64_lit(overlay, f)),
                    arg_fvar(args, 1).and_then(|f| get_u64_lit(overlay, f)),
                ) {
                    return Ok(folded(mk_u64_lv(lean_rt::name::mix_hash(x, y))));
                }
                Ok(ConstFoldOut::None)
            }
            b"getObjTagNat" => fenv.fold_get_obj_tag_nat(overlay, args),
            _ => Ok(ConstFoldOut::None),
        },
        NameView::Str(pre_s) if matches!(pre_s.pre().view(), NameView::Anonymous) => match pre_s.str().bytes() {
            b"Nat" => fold_nat(fenv, phase, overlay, leaf, args),
            b"UInt8" => fold_uint8(fenv, phase, overlay, leaf, args),
            b"UInt16" => fold_uint16(fenv, phase, overlay, leaf, args),
            b"UInt32" => fold_uint32(fenv, phase, overlay, leaf, args),
            b"UInt64" => fold_uint64(fenv, phase, overlay, leaf, args),
            b"USize" => fold_usize(fenv, phase, overlay, leaf, args),
            b"Bool" => Ok(fold_bool(phase, overlay, leaf, args)),
            b"String" => Ok(fold_string(phase, overlay, leaf, args)),
            b"Char" => Ok(fold_char(phase, overlay, leaf, args)),
            b"List" if leaf == b"toArray" && args.len() == 2 => {
                if let Some(fv) = arg_fvar(args, 1)
                    && let Some(LcnfLetValueView::Const(c)) = get_let_val(overlay, fv).map(|v| v.view())
                    && (is_name_2(c.decl_name(), b"List", b"nil") || is_name_2(c.decl_name(), b"List", b"cons"))
                {
                    return Ok(ConstFoldOut::FallbackToLean);
                }
                Ok(ConstFoldOut::None)
            }
            b"Task" if leaf == b"get" && args.len() == 2 => {
                if let Some(fv) = arg_fvar(args, 1)
                    && let Some(LcnfLetValueView::Const(c)) = get_let_val(overlay, fv).map(|v| v.view())
                    && is_name_2(c.decl_name(), b"Task", b"pure")
                    && c.args().len() == 2
                {
                    return Ok(match c.args().get(1).unwrap().view() {
                        LcnfArgView::Erased => folded(Obj::<LcnfLetValue>::erased()),
                        LcnfArgView::Fvar(f) => folded(mk_fvar_lv(f.fvar_id())),
                        LcnfArgView::Type(_) => ConstFoldOut::None,
                    });
                }
                Ok(ConstFoldOut::None)
            }
            _ => Ok(ConstFoldOut::None),
        },
        _ => Ok(ConstFoldOut::None),
    }
}

/// Apply `ConstantFold.builtinFolders` directly in Rust against `overlay`.
/// Returns `ConstFoldOut::None` if `name` is not a built-in folder or does not fold.
pub(super) fn try_builtin_constant_fold<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    env_obj: Ref<'_, Any>,
    phase: u8,
    overlay: &mut PureOverlay,
    name: Ref<'_, Name>,
    args: Ref<'_, Array<LcnfArg>>,
) -> R<ConstFoldOut> {
    let mut fenv = MetaFoldEnv { rt, env_obj };
    try_builtin_constant_fold_with(&mut fenv, phase, overlay, name, args)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lean_rt::views::{LcnfCodeDeclView, LcnfLetDecl};

    struct TestFoldEnv {
        has_shift: Option<bool>,
    }

    impl FoldEnv for TestFoldEnv {
        fn has_shift_decl(&mut self, _name: Ref<'_, Name>, _phase: u8) -> R<Option<bool>> {
            Ok(self.has_shift)
        }

        fn mk_type_const(&mut self, name: Obj<Name>) -> R<Obj<Expr>> {
            Ok(Obj::<Expr>::const_impl(0, name, Obj::list_of(std::iter::empty())))
        }

        fn fold_get_obj_tag_nat(&mut self, _overlay: &PureOverlay, _args: Ref<'_, Array<LcnfArg>>) -> R<ConstFoldOut> {
            Ok(ConstFoldOut::None)
        }
    }

    fn bind_let(overlay: &mut PureOverlay, val: Obj<LcnfLetValue>) -> Obj<FVarId> {
        let ty = Obj::<Expr>::const_impl(0, mk_name_1("lcAny"), Obj::list_of(std::iter::empty()));
        let bn = overlay.mk_fresh_x_name();
        let decl: Obj<LcnfLetDecl> = overlay.mk_let_decl(bn, ty, val);
        decl.borrow().fvar_id().to_owned()
    }

    fn fvar_arg(fv: &Obj<FVarId>) -> Obj<LcnfArg> {
        Obj::<LcnfArg>::fvar(fv.clone())
    }

    fn run_fold(
        overlay: &mut PureOverlay,
        phase: u8,
        name: Obj<Name>,
        args: Vec<Obj<LcnfArg>>,
    ) -> ConstFoldOut {
        let mut fenv = TestFoldEnv { has_shift: Some(true) };
        let arr = Obj::array_of(args.into_iter());
        try_builtin_constant_fold_with(&mut fenv, phase, overlay, name.borrow(), arr.borrow())
            .expect("constant fold should not trap")
    }

    #[test]
    fn nat_shift_left_fallback_and_fold() {
        let mut overlay = PureOverlay::empty_for_test();
        let x1 = bind_let(&mut overlay, mk_nat_lv(Obj::<Nat>::of_u64(3)));
        let s4 = bind_let(&mut overlay, mk_nat_lv(Obj::<Nat>::of_u64(4)));
        let s65537 = bind_let(&mut overlay, mk_nat_lv(Obj::<Nat>::of_u64(65537)));
        let s_big = bind_let(&mut overlay, mk_nat_lv(Obj::<Nat>::of_big(BigInt::from(1u32) << 80)));
        let zero = bind_let(&mut overlay, mk_nat_lv(Obj::<Nat>::small(0)));

        // Small shift folds directly.
        match run_fold(&mut overlay, 0, mk_name_2("Nat", "shiftLeft"), vec![fvar_arg(&x1), fvar_arg(&s4)]) {
            ConstFoldOut::Folded { aux, value } => {
                assert!(aux.is_empty());
                let LcnfLetValueView::Lit(l) = value.borrow().view() else { panic!("expected lit") };
                let LcnfLitValueView::Nat(n) = l.value().view() else { panic!("expected nat") };
                assert_eq!(n.val().to_machine::<u64>(), Some(48));
            }
            _ => panic!("expected folded 3 << 4"),
        }

        // Shift > 65536 and BigInt shift fall back to Lean.
        assert!(matches!(
            run_fold(&mut overlay, 0, mk_name_2("Nat", "shiftLeft"), vec![fvar_arg(&x1), fvar_arg(&s65537)]),
            ConstFoldOut::FallbackToLean
        ));
        assert!(matches!(
            run_fold(&mut overlay, 0, mk_name_2("Nat", "shiftLeft"), vec![fvar_arg(&x1), fvar_arg(&s_big)]),
            ConstFoldOut::FallbackToLean
        ));

        // 0 << huge folds to 0 without falling back.
        match run_fold(&mut overlay, 0, mk_name_2("Nat", "shiftLeft"), vec![fvar_arg(&zero), fvar_arg(&s_big)]) {
            ConstFoldOut::Folded { value, .. } => {
                let LcnfLetValueView::Lit(l) = value.borrow().view() else { panic!("expected lit") };
                let LcnfLitValueView::Nat(n) = l.value().view() else { panic!("expected nat") };
                assert_eq!(n.val().small(), Some(0));
            }
            _ => panic!("expected folded 0 << big = 0"),
        }
    }

    #[test]
    fn list_to_array_fallback_on_literals_only() {
        let mut overlay = PureOverlay::empty_for_test();
        let nil_v = Obj::<LcnfLetValue>::const_(
            mk_name_2("List", "nil"),
            Obj::list_of(std::iter::empty()),
            Obj::array_of([Obj::<LcnfArg>::erased()].into_iter()),
        );
        let nil_fv = bind_let(&mut overlay, nil_v);

        let cons_v = Obj::<LcnfLetValue>::const_(
            mk_name_2("List", "cons"),
            Obj::list_of(std::iter::empty()),
            Obj::array_of([Obj::<LcnfArg>::erased(), fvar_arg(&nil_fv)].into_iter()),
        );
        let cons_fv = bind_let(&mut overlay, cons_v);

        let other_fv = overlay.mk_fresh_fvar_id();

        assert!(matches!(
            run_fold(&mut overlay, 0, mk_name_2("List", "toArray"), vec![Obj::<LcnfArg>::erased(), fvar_arg(&nil_fv)]),
            ConstFoldOut::FallbackToLean
        ));
        assert!(matches!(
            run_fold(&mut overlay, 0, mk_name_2("List", "toArray"), vec![Obj::<LcnfArg>::erased(), fvar_arg(&cons_fv)]),
            ConstFoldOut::FallbackToLean
        ));
        assert!(matches!(
            run_fold(&mut overlay, 0, mk_name_2("List", "toArray"), vec![Obj::<LcnfArg>::erased(), fvar_arg(&other_fv)]),
            ConstFoldOut::None
        ));
    }

    #[test]
    fn usize_32_64_agreement_and_rejection() {
        let mut overlay = PureOverlay::empty_for_test();
        let u10 = bind_let(&mut overlay, mk_usize_lv(10));
        let u20 = bind_let(&mut overlay, mk_usize_lv(20));
        let u1 = bind_let(&mut overlay, mk_usize_lv(1));
        let u32_shift = bind_let(&mut overlay, mk_usize_lv(32));
        let u_hi = bind_let(&mut overlay, mk_usize_lv(1u64 << 32));
        let u0 = bind_let(&mut overlay, mk_usize_lv(0));

        // 10 + 20 = 30 agrees on 32-bit and 64-bit.
        match run_fold(&mut overlay, 1, mk_name_2("USize", "add"), vec![fvar_arg(&u10), fvar_arg(&u20)]) {
            ConstFoldOut::Folded { value, .. } => {
                let LcnfLetValueView::Lit(l) = value.borrow().view() else { panic!("expected lit") };
                let LcnfLitValueView::Usize(v) = l.value().view() else { panic!("expected usize") };
                assert_eq!(v.val(), 30);
            }
            _ => panic!("expected USize.add 10 20 to fold"),
        }

        // 1 << 32 disagrees between 64-bit (1<<32, low32=0) and 32-bit (1<<(32&31) = 1) -> must NOT fold.
        assert!(matches!(
            run_fold(&mut overlay, 1, mk_name_2("USize", "shiftLeft"), vec![fvar_arg(&u1), fvar_arg(&u32_shift)]),
            ConstFoldOut::None
        ));
        // decEq / decLt / toNat / div / ofNatClamp disagree for values >= 2^32 -> must NOT fold.
        assert!(matches!(
            run_fold(&mut overlay, 1, mk_name_2("USize", "decEq"), vec![fvar_arg(&u_hi), fvar_arg(&u0)]),
            ConstFoldOut::None
        ));
        assert!(matches!(
            run_fold(&mut overlay, 1, mk_name_2("USize", "toNat"), vec![fvar_arg(&u_hi)]),
            ConstFoldOut::None
        ));
        assert!(matches!(
            run_fold(&mut overlay, 1, mk_name_2("USize", "decLt"), vec![fvar_arg(&u0), fvar_arg(&u_hi)]),
            ConstFoldOut::None
        ));
        let u2 = bind_let(&mut overlay, mk_usize_lv(2));
        let u3 = bind_let(&mut overlay, mk_usize_lv(3));
        // Non-pow2 divisor where 64-bit and 32-bit disagree -> must NOT fold.
        assert!(matches!(
            run_fold(&mut overlay, 1, mk_name_2("USize", "div"), vec![fvar_arg(&u_hi), fvar_arg(&u3)]),
            ConstFoldOut::None
        ));
        // Pow2 divisor falls through to USize.shiftRight (valid on both 32-bit and 64-bit).
        match run_fold(&mut overlay, 1, mk_name_2("USize", "div"), vec![fvar_arg(&u_hi), fvar_arg(&u2)]) {
            ConstFoldOut::Folded { aux, value } => {
                assert_eq!(aux.len(), 1);
                let LcnfLetValueView::Const(c) = value.borrow().view() else { panic!("expected shiftRight const") };
                assert!(is_name_2(c.decl_name(), b"USize", b"shiftRight"));
            }
            _ => panic!("expected USize.div (1<<32) 2 to fall through to shiftRight"),
        }
        // USize.toNat 10 agrees -> folds to Nat 10.
        match run_fold(&mut overlay, 1, mk_name_2("USize", "toNat"), vec![fvar_arg(&u10)]) {
            ConstFoldOut::Folded { value, .. } => {
                let LcnfLetValueView::Lit(l) = value.borrow().view() else { panic!("expected lit") };
                let LcnfLitValueView::Nat(n) = l.value().view() else { panic!("expected nat") };
                assert_eq!(n.val().to_machine::<u64>(), Some(10));
            }
            _ => panic!("expected USize.toNat 10 to fold"),
        }
        // USize.ofNatClamp (1<<32) disagrees between u32::MAX and 1<<32 -> None.
        let n_hi = bind_let(&mut overlay, mk_nat_lv(Obj::<Nat>::of_u64(1u64 << 32)));
        assert!(matches!(
            run_fold(&mut overlay, 1, mk_name_2("USize", "ofNatClamp"), vec![fvar_arg(&n_hi)]),
            ConstFoldOut::None
        ));
    }

    #[test]
    fn nat_pow_threshold_and_phase_rules() {
        let mut overlay = PureOverlay::empty_for_test();
        let n2 = bind_let(&mut overlay, mk_nat_lv(Obj::<Nat>::small(2)));
        let n10 = bind_let(&mut overlay, mk_nat_lv(Obj::<Nat>::small(10)));
        let n255 = bind_let(&mut overlay, mk_nat_lv(Obj::<Nat>::small(255)));
        let n256 = bind_let(&mut overlay, mk_nat_lv(Obj::<Nat>::small(256)));

        assert!(matches!(
            run_fold(&mut overlay, 0, mk_name_2("Nat", "pow"), vec![fvar_arg(&n2), fvar_arg(&n10)]),
            ConstFoldOut::Folded { .. }
        ));
        assert!(matches!(
            run_fold(&mut overlay, 0, mk_name_2("Nat", "pow"), vec![fvar_arg(&n2), fvar_arg(&n255)]),
            ConstFoldOut::Folded { .. }
        ));
        assert!(matches!(
            run_fold(&mut overlay, 0, mk_name_2("Nat", "pow"), vec![fvar_arg(&n2), fvar_arg(&n256)]),
            ConstFoldOut::None
        ));

        // Phase 0 Nat.decEq produces Decidable.isTrue; phase 1 produces Bool.true.
        match run_fold(&mut overlay, 0, mk_name_2("Nat", "decEq"), vec![fvar_arg(&n2), fvar_arg(&n2)]) {
            ConstFoldOut::Folded { value, .. } => {
                let LcnfLetValueView::Const(c) = value.borrow().view() else { panic!("expected const") };
                assert!(is_name_2(c.decl_name(), b"Decidable", b"isTrue"));
            }
            _ => panic!("expected Decidable.isTrue at phase 0"),
        }
        match run_fold(&mut overlay, 1, mk_name_2("Nat", "decEq"), vec![fvar_arg(&n2), fvar_arg(&n2)]) {
            ConstFoldOut::Folded { value, .. } => {
                let LcnfLetValueView::Const(c) = value.borrow().view() else { panic!("expected const") };
                assert!(is_name_2(c.decl_name(), b"Bool", b"true"));
            }
            _ => panic!("expected Bool.true at phase 1"),
        }

        // Char.ofNat only folds at phase >= 1.
        let n65 = bind_let(&mut overlay, mk_nat_lv(Obj::<Nat>::small(65)));
        assert!(matches!(
            run_fold(&mut overlay, 0, mk_name_2("Char", "ofNat"), vec![fvar_arg(&n65)]),
            ConstFoldOut::None
        ));
        match run_fold(&mut overlay, 1, mk_name_2("Char", "ofNat"), vec![fvar_arg(&n65)]) {
            ConstFoldOut::Folded { value, .. } => {
                let LcnfLetValueView::Lit(l) = value.borrow().view() else { panic!("expected lit") };
                let LcnfLitValueView::Uint32(v) = l.value().view() else { panic!("expected u32") };
                assert_eq!(v.val(), 65);
            }
            _ => panic!("expected Char.ofNat 65 to fold at phase 1"),
        }
    }

    #[test]
    fn task_get_and_pow2_shift_emit() {
        let mut overlay = PureOverlay::empty_for_test();
        let payload = overlay.mk_fresh_fvar_id();
        let pure_v = Obj::<LcnfLetValue>::const_(
            mk_name_2("Task", "pure"),
            Obj::list_of(std::iter::empty()),
            Obj::array_of([Obj::<LcnfArg>::erased(), fvar_arg(&payload)].into_iter()),
        );
        let pure_fv = bind_let(&mut overlay, pure_v);

        match run_fold(&mut overlay, 1, mk_name_2("Task", "get"), vec![Obj::<LcnfArg>::erased(), fvar_arg(&pure_fv)]) {
            ConstFoldOut::Folded { value, .. } => {
                let LcnfLetValueView::Fvar(f) = value.borrow().view() else { panic!("expected fvar") };
                assert!(fvar_eq(f.fvar_id(), payload.borrow()));
            }
            _ => panic!("expected Task.get (Task.pure x) -> x"),
        }

        // UInt64.mul x 8 -> UInt64.shiftLeft x _x where _x := 3.
        let x = overlay.mk_fresh_fvar_id();
        let eight = bind_let(&mut overlay, mk_u64_lv(8));
        match run_fold(&mut overlay, 1, mk_name_2("UInt64", "mul"), vec![fvar_arg(&x), fvar_arg(&eight)]) {
            ConstFoldOut::Folded { aux, value } => {
                assert_eq!(aux.len(), 1);
                let LcnfCodeDeclView::Let(ld) = aux[0].borrow().view() else { panic!("expected let aux") };
                let LcnfLetValueView::Lit(l) = ld.decl().value().view() else { panic!("expected lit") };
                let LcnfLitValueView::Uint64(v) = l.value().view() else { panic!("expected u64") };
                assert_eq!(v.val(), 3);
                let LcnfLetValueView::Const(c) = value.borrow().view() else { panic!("expected shiftLeft const") };
                assert!(is_name_2(c.decl_name(), b"UInt64", b"shiftLeft"));
            }
            _ => panic!("expected UInt64.mul x 8 to emit shiftLeft"),
        }
    }
}
