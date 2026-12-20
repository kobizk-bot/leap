//! The record decoders of a loaded base: each reads record `i` of its section from the image, and panics on a
//! malformed record in range.
use super::*;
use crate::scope_backend::{
    ALL_VARIABLES, ConstLevelsTag, MaskTag, PackedKind, PackedNode,
};

/// Page-cache record decoding for each base `from_image` constructs: `T` decodes records of its section with `decode`
/// in pages of `PAGE` records and charges their footprint.
macro_rules! page_records {
    ($($t:ty = ($page:expr, $decode:ident);)*) => {$(
        impl PageRecord for $t {
            const PAGE: usize = $page;
            fn decode(image: &Image, i: usize) -> Self {
                $decode(image, i)
            }
            fn decoded_bytes(page: &[Self]) -> usize {
                pages::decoded_bytes(page)
            }
        }
    )*};
}
page_records! {
    PackedNode = (64, decode_packed_node);
    [u32; 2] = (64, decode_extra);
    u32 = (64, decode_level_arg);
    u64 = (64, decode_wide_mask);
    Arc<BigUint> = (64, decode_nat);
    Arc<String> = (8, decode_str);
    Univ = (64, decode_level);
    (Univ, u32) = (64, decode_level_entry);
    Arc<str> = (8, decode_display);
    NameKey = (8, decode_name);
    (Arc<str>, u32) = (64, decode_display_entry);
    (NameKey, u32) = (8, decode_name_entry);
    (u32, Arc<Decl>) = (4, decode_decl_entry);
}

fn record(image: &Image, section: usize, width: usize, i: usize) -> &[u32] {
    let start = i.checked_mul(width).expect("record offset overflow");
    &image.u32s(section)[start..start + width]
}
fn bytes(image: &Image, lo: u32, hi: u32, len: u32) -> &[u8] {
    let offset = usize::try_from((lo as u64) | (hi as u64) << 32).expect("byte offset overflow");
    &image.bytes()[offset
        ..offset
            .checked_add(len as usize)
            .expect("byte range overflow")]
}
fn words(image: &Image, offset: u32, len: u32) -> &[u32] {
    &image.u32s(WORDS)[offset as usize..offset as usize + len as usize]
}
#[inline]
pub(super) fn decode_packed_node(image: &Image, i: usize) -> PackedNode {
    let r = record(image, PACKED_NODES, 4, i);
    let node = PackedNode::from_raw_words([r[0], r[1], r[2], r[3]])
        .unwrap_or_else(|msg| panic!("{msg}"));
    match node.decode_meta_tag() {
        MaskTag::Inline(_) | MaskTag::AllShort => {}
        MaskTag::WideMask(idx) => {
            assert!(idx < image.records(WIDE_MASKS), "wide mask index out of bounds");
            let mask = image.u64s(WIDE_MASKS)[idx];
            assert!(
                mask >= (1u64 << 31) && mask != ALL_VARIABLES,
                "non-canonical wide mask"
            );
            assert!(node.short_bound() <= 64, "wide mask short_bound above 64");
        }
        MaskTag::WideBound(idx) => {
            assert!(idx < image.records(WIDE_MASKS), "wide bound index out of bounds");
            assert!(
                image.u64s(WIDE_MASKS)[idx] >= u64::from(u16::MAX),
                "wide bound value below u16::MAX"
            );
        }
    }
    match node.kind() {
        PackedKind::Bound | PackedKind::Free | PackedKind::Sort => {}
        PackedKind::App | PackedKind::Lam | PackedKind::Pi => {}
        PackedKind::Let | PackedKind::Proj => {
            assert!(
                (node.extra_index() as usize) < image.records(EXTRA),
                "extra payload index out of bounds"
            );
        }
        PackedKind::Const => match node.decode_const_levels() {
            ConstLevelsTag::Empty | ConstLevelsTag::Single(_) => {}
            ConstLevelsTag::Pooled(off) => {
                let args = image.u32s(LEVEL_ARGS);
                let len = *args.get(off).expect("level_args offset out of bounds") as usize;
                let end = off
                    .checked_add(1)
                    .and_then(|s| s.checked_add(len))
                    .expect("level_args range overflow");
                assert!(end <= args.len(), "level_args range out of bounds");
            }
        },
        PackedKind::Nat => {
            assert!(
                (node.unary() as usize) < image.records(NATS),
                "nat literal index out of bounds"
            );
        }
        PackedKind::Str => {
            assert!(
                (node.unary() as usize) < image.records(STRS),
                "str literal index out of bounds"
            );
        }
    }
    node
}

#[inline(always)]
pub(super) fn decode_extra(image: &Image, i: usize) -> [u32; 2] {
    let r = record(image, EXTRA, 2, i);
    [r[0], r[1]]
}

#[inline(always)]
pub(super) fn decode_level_arg(image: &Image, i: usize) -> u32 {
    image.u32s(LEVEL_ARGS)[i]
}

#[inline(always)]
pub(super) fn decode_wide_mask(image: &Image, i: usize) -> u64 {
    image.u64s(WIDE_MASKS)[i]
}

pub(super) fn decode_nat(image: &Image, i: usize) -> Arc<BigUint> {
    let r = record(image, NATS, 3, i);
    Arc::new(BigUint::from_bytes_le(bytes(image, r[0], r[1], r[2])))
}

pub(super) fn decode_str(image: &Image, i: usize) -> Arc<String> {
    let r = record(image, STRS, 3, i);
    Arc::new(String::from_utf8(bytes(image, r[0], r[1], r[2]).to_vec()).expect("base literal UTF-8"))
}
pub(super) fn decode_level(image: &Image, i: usize) -> Univ {
    let r = record(image, LEVELS, 3, i);
    match r[0] {
        0 => Univ::Zero,
        1 => Univ::Param(r[1]),
        2 => Univ::Succ(r[1]),
        3 => Univ::Max(r[1], r[2]),
        4 => Univ::IMax(r[1], r[2]),
        _ => panic!("invalid base level tag"),
    }
}
pub(super) fn decode_level_entry(image: &Image, i: usize) -> (Univ, u32) {
    (decode_level(image, i), i as u32)
}
pub(super) fn decode_name(image: &Image, i: usize) -> NameKey {
    let r = record(image, NAMES, 8, i);
    match r[0] {
        0 => NameKey::Root,
        1 => NameKey::Str(
            r[1],
            std::str::from_utf8(bytes(image, r[2], r[3], r[4]))
                .expect("base name UTF-8")
                .into(),
        ),
        2 => NameKey::Num(r[1], BigUint::from_bytes_le(bytes(image, r[2], r[3], r[4]))),
        _ => panic!("invalid base name tag"),
    }
}
pub(super) fn decode_name_entry(image: &Image, i: usize) -> (NameKey, u32) {
    (decode_name(image, i), i as u32)
}
pub(super) fn decode_display(image: &Image, i: usize) -> Arc<str> {
    let r = record(image, NAMES, 8, i);
    std::str::from_utf8(bytes(image, r[5], r[6], r[7]))
        .expect("base display UTF-8")
        .into()
}
pub(super) fn decode_display_entry(image: &Image, i: usize) -> (Arc<str>, u32) {
    (decode_display(image, i), i as u32)
}
pub(super) fn decode_decl_entry(image: &Image, i: usize) -> (u32, Arc<Decl>) {
    let r = record(image, DECLS, 8, i);
    let p = words(image, r[6], r[7]);
    let kind = match r[4] {
        0 => Kind::Axiom,
        1 => Kind::Definition {
            value: p[0],
            hints: match p[1] {
                0 => Hints::Opaque,
                1 => Hints::Abbrev,
                2 => Hints::Regular(p[2]),
                _ => panic!("invalid base hint tag"),
            },
        },
        2 => Kind::Opaque,
        3 => Kind::Inductive {
            params: p[0] as usize,
            indices: p[1] as usize,
            recursive: p[2] != 0,
            reflexive: p[7] != 0,
            nested: p[8] as usize,
            ctors: words(image, p[3], p[4]).to_vec(),
            all: words(image, p[5], p[6]).to_vec(),
            result: p[9],
            index: p[10],
        },
        4 => Kind::Constructor {
            induct: p[0],
            params: p[1] as usize,
            fields: p[2] as usize,
        },
        5 => {
            let mut rules = Vec::with_capacity(p[7] as usize);
            for rule in words(
                image,
                p[6],
                p[7].checked_mul(3).expect("rule count overflow"),
            )
            .chunks_exact(3)
            {
                rules.push(Rule {
                    ctor: rule[0],
                    nfields: rule[1] as usize,
                    rhs: rule[2],
                });
            }
            Kind::Recursor {
                params: p[0] as usize,
                indices: p[1] as usize,
                motives: p[2] as usize,
                minors: p[3] as usize,
                k: p[4] != 0,
                induct: p[5],
                rules,
            }
        }
        6 => Kind::Quot(
            String::from_utf8(bytes(image, p[0], p[1], p[2]).to_vec())
                .expect("base quotient UTF-8"),
        ),
        _ => panic!("invalid base declaration tag"),
    };
    let prefix = match r[4] { 0 | 2 => 0, 1 | 4 | 6 => 3, 3 => 11, 5 => 8, _ => unreachable!() };
    let identity = &p[prefix..];
    let identity = match identity[0] {
        0 => None,
        1 | 2 => Some(Arc::new(Identity::Body { value: identity[1], theorem: identity[0] == 2 })),
        5 => Some(Arc::new(Identity::Theorem {
            fingerprint: identity[1..5].iter().fold(0u128, |f, &w| f << 32 | w as u128),
        })),
        3 => Some(Arc::new(Identity::Inductive {
            params: identity[1] as usize, indices: identity[2] as usize,
            nested: identity[3] as usize, recursive: identity[4] != 0, reflexive: identity[5] != 0,
            ctors: words(image, identity[6], identity[7]).to_vec(),
            all: words(image, identity[8], identity[9]).to_vec(),
            unsafe_: identity[10] != 0,
        })),
        4 => Some(Arc::new(Identity::Constructor {
            induct: identity[1], params: identity[2] as usize, fields: identity[3] as usize, unsafe_: identity[4] != 0,
        })),
        _ => panic!("invalid declaration identity tag"),
    };
    assert!(r[5] & !3 == 0, "invalid declaration flags");
    (
        r[0],
        Arc::new(Decl {
            name: r[0],
            params: words(image, r[1], r[2]).to_vec(),
            ty: r[3],
            kind,
            unsafe_: r[5] & 1 != 0,
            partial: r[5] & 2 != 0,
            identity,
        }),
    )
}
