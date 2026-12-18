//! Reading export lines.
//!
//! A reader thread cuts the input into line-aligned blocks for the caller.
//! [`Exact`] reads the layouts lean4export writes for nearly every line;
//! [`decode`] reads any line into a typed [`Record`].
use crate::{error::Error, json};
use num_bigint::BigUint;
use std::io::Read;
use std::sync::mpsc;

type Result<T> = std::result::Result<T, Error>;

/// An export index: almost always a small natural, but the format allows any.
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub(crate) enum Index {
    Small(u64),
    Big(Box<BigUint>),
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum NamePart {
    Str(Box<str>),
    Num(BigUint),
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum LevelRecord {
    Succ(Index),
    Param(Index),
    Max(Index, Index),
    IMax(Index, Index),
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum ExprRecord {
    BVar(u32),
    Sort(Index),
    Const(Index, Box<[Index]>),
    App(Index, Index),
    /// A binder: its name, whether it is a lambda, domain and body.
    Binder(Index, bool, Index, Index),
    /// A let: its name, type, value and body.
    Let(Index, Index, Index, Index),
    Proj(Index, u32, Index),
    Nat(BigUint),
    Str(Box<str>),
    MData(Index),
}

pub(crate) enum Record<'a> {
    Name(Index, Index, NamePart),
    Level(Index, LevelRecord),
    Expr(Index, ExprRecord),
    /// Any other record (metadata or a declaration).
    Other(json::Value<'a>),
}

pub(crate) fn index(v: json::Value<'_>) -> Result<Index> {
    Ok(match v.as_natural()? {
        Ok(n) => Index::Small(n),
        Err(n) => Index::Big(Box::new(n)),
    })
}

fn index_field(v: json::Value<'_>, key: &str) -> Result<Index> {
    index(v.field(key)?)
}

/// `v` as an object whose members are exactly `keys`.
pub(crate) fn exactly<'a>(v: json::Value<'a>, keys: &[&str]) -> Result<json::Value<'a>> {
    if v.len() != keys.len() || keys.iter().any(|k| v.get(k).is_none()) {
        return Err(format!("expected an object with exactly the members {keys:?}").into());
    }
    Ok(v)
}

fn pair(v: json::Value<'_>) -> Result<(Index, Index)> {
    let elements: Vec<_> = v.elements()?.collect();
    if elements.len() != 2 {
        return Err("expected a pair of universe indices".into());
    }
    Ok((index(elements[0])?, index(elements[1])?))
}

/// Decode one line. Records other than names, universes and expressions are
/// returned as [`Record::Other`] for the caller to interpret.
#[inline(never)]
pub(crate) fn decode<'a>(doc: &'a mut json::Document, line: &'a str) -> Result<Record<'a>> {
    let v = doc.parse(line)?;
    let key = |k: &str| v.get(k);
    let (Some(id), kind) = (
        key("in").or(key("il")).or(key("ie")),
        if key("in").is_some() {
            0
        } else if key("il").is_some() {
            1
        } else {
            2
        },
    ) else {
        return Ok(Record::Other(v));
    };
    if v.len() != 2 {
        return Err("record must contain exactly one constructor and its index".into());
    }
    let id = index(id)?;
    match kind {
        0 => {
            let (prefix, part) = if let Some(s) = key("str") {
                let s = exactly(s, &["pre", "str"])?;
                (
                    s.field("pre")?,
                    NamePart::Str(s.field("str")?.as_str()?.into()),
                )
            } else if let Some(s) = key("num") {
                let s = exactly(s, &["pre", "i"])?;
                let i = match s.field("i")?.as_natural()? {
                    Ok(n) => BigUint::from(n),
                    Err(n) => n,
                };
                (s.field("pre")?, NamePart::Num(i))
            } else {
                return Err("unknown name constructor".into());
            };
            Ok(Record::Name(id, index(prefix)?, part))
        }
        1 => {
            let level = if let Some(a) = key("succ") {
                LevelRecord::Succ(index(a)?)
            } else if let Some(a) = key("param") {
                LevelRecord::Param(index(a)?)
            } else if let Some(a) = key("max") {
                let (x, y) = pair(a)?;
                LevelRecord::Max(x, y)
            } else if let Some(a) = key("imax") {
                let (x, y) = pair(a)?;
                LevelRecord::IMax(x, y)
            } else {
                return Err("unknown universe constructor".into());
            };
            Ok(Record::Level(id, level))
        }
        _ => Ok(Record::Expr(id, expression(v)?)),
    }
}

fn expression(v: json::Value<'_>) -> Result<ExprRecord> {
    let binder = |a: json::Value<'_>, lambda: bool| -> Result<ExprRecord> {
        let a = exactly(a, &["name", "type", "body", "binderInfo"])?;
        let info = a.field("binderInfo")?.as_str()?;
        if !matches!(
            &*info,
            "default" | "implicit" | "strictImplicit" | "instImplicit"
        ) {
            return Err("unknown binder info".into());
        }
        Ok(ExprRecord::Binder(
            index_field(a, "name")?,
            lambda,
            index_field(a, "type")?,
            index_field(a, "body")?,
        ))
    };
    Ok(if let Some(a) = v.get("bvar") {
        ExprRecord::BVar(u32::try_from(a.as_u64()?).map_err(|_| "bound variable too large")?)
    } else if let Some(a) = v.get("sort") {
        ExprRecord::Sort(index(a)?)
    } else if let Some(a) = v.get("const") {
        let a = exactly(a, &["name", "us"])?;
        let mut us = Vec::new();
        for level in a.field("us")?.elements()? {
            us.push(index(level)?);
        }
        ExprRecord::Const(index_field(a, "name")?, us.into())
    } else if let Some(a) = v.get("app") {
        let a = exactly(a, &["fn", "arg"])?;
        ExprRecord::App(index_field(a, "fn")?, index_field(a, "arg")?)
    } else if let Some(a) = v.get("lam") {
        binder(a, true)?
    } else if let Some(a) = v.get("forallE") {
        binder(a, false)?
    } else if let Some(a) = v.get("letE") {
        let a = exactly(a, &["name", "type", "value", "body", "nondep"])?;
        a.field("nondep")?.as_bool()?;
        ExprRecord::Let(
            index_field(a, "name")?,
            index_field(a, "type")?,
            index_field(a, "value")?,
            index_field(a, "body")?,
        )
    } else if let Some(a) = v.get("proj") {
        let a = exactly(a, &["typeName", "idx", "struct"])?;
        let idx = u32::try_from(a.field("idx")?.as_u64()?)
            .map_err(|_| "projection index exceeds 32 bits")?;
        ExprRecord::Proj(index_field(a, "typeName")?, idx, index_field(a, "struct")?)
    } else if let Some(a) = v.get("natVal") {
        let s = a.as_str()?;
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return Err("invalid Nat literal".into());
        }
        ExprRecord::Nat(s.parse().map_err(|_| "invalid Nat literal")?)
    } else if let Some(a) = v.get("strVal") {
        ExprRecord::Str(a.as_str()?.into())
    } else if let Some(a) = v.get("mdata") {
        let a = exactly(a, &["expr", "data"])?;
        ExprRecord::MData(index_field(a, "expr")?)
    } else {
        return Err("unknown expression constructor".into());
    })
}

/// A cursor over the bytes of a line in exactly the layout lean4export
/// writes. It recognizes only plain JSON (no whitespace, escapes or unusual
/// numbers); anything else goes to the general reader.
pub(crate) struct Exact<'a> {
    rest: &'a [u8],
}

impl<'a> Exact<'a> {
    #[inline(always)]
    pub(crate) fn new(rest: &'a [u8]) -> Self {
        Self { rest }
    }
    #[inline(always)]
    pub(crate) fn remaining(&self) -> &'a [u8] {
        self.rest
    }
    #[inline(always)]
    pub(crate) fn literal(&mut self, s: &[u8]) -> Option<()> {
        self.rest = self.rest.strip_prefix(s)?;
        Some(())
    }
    #[inline(always)]
    pub(crate) fn advance(&mut self, n: usize) {
        self.rest = &self.rest[n..];
    }
    /// A natural number of at most 19 digits, without leading zeros.
    #[inline(always)]
    pub(crate) fn natural(&mut self) -> Option<u64> {
        let s = self.rest;
        if let Some(bytes) = s.get(..9) {
            let w0 = u64::from_le_bytes(bytes[..8].try_into().unwrap()).wrapping_sub(ZEROS);
            let r0 = digit_run(w0);
            if r0 == 0 || (r0 > 1 && (w0 as u8) == 0) {
                return None;
            }
            // For 1..=7 digits, `bytes[r0]` is the non-digit delimiter; for 8 digits, `bytes[8]`
            // is the 9th byte. Checking `bytes[r0]` handles 1..=8 digits in one branchless path
            // without mispredicting between 7-digit and 8-digit export indices.
            let d_next = bytes[r0].wrapping_sub(b'0');
            if d_next > 9 {
                let n = digits_value(w0, r0);
                self.rest = &s[r0..];
                return Some(n);
            }
            // r0 == 8 and bytes[8] is a 9th digit (e.g., 100_000_000..999_999_999).
            if let Some(&b9) = s.get(9) {
                if b9.wrapping_sub(b'0') > 9 {
                    let v0 = digits_value_8(w0);
                    self.rest = &s[9..];
                    return Some(v0 * 10 + u64::from(d_next));
                }
            }
        }
        let (n, rest) = natural_cold(s)?;
        self.rest = rest;
        Some(n)
    }
    /// A string without escapes or control characters.
    pub(crate) fn plain_string(&mut self) -> Option<&'a str> {
        self.literal(b"\"")?;
        let end = plain_end(self.rest, 0)?;
        let s = std::str::from_utf8(&self.rest[..end]).ok()?;
        self.rest = &self.rest[end + 1..];
        Some(s)
    }
    #[inline(always)]
    pub(crate) fn peek(&self, offset: usize) -> Option<u8> {
        self.rest.get(offset).copied()
    }
    #[inline(always)]
    pub(crate) fn binder_info(&mut self) -> Option<()> {
        match self.peek(1)? {
            b'd' => self.literal(b"\"default\""),
            b's' => self.literal(b"\"strictImplicit\""),
            b'i' => match self.peek(2)? {
                b'm' => self.literal(b"\"implicit\""),
                b'n' => self.literal(b"\"instImplicit\""),
                _ => None,
            },
            _ => None,
        }
    }
    /// The end of the line, if the cursor is there: the length of the line
    /// relative to `start_len` (the byte length at `Exact::new`).
    #[inline(always)]
    pub(crate) fn line_end(&self, start_len: usize) -> Option<usize> {
        match self.rest.first() {
            None | Some(b'\n') => Some(start_len - self.rest.len()),
            Some(_) => None,
        }
    }
    /// Advance past a trailing `\n` (`Some(true)`), or accept end-of-block (`Some(false)`).
    #[inline(always)]
    pub(crate) fn end_of_line(&mut self) -> Option<bool> {
        match self.rest.first() {
            Some(b'\n') => {
                self.rest = &self.rest[1..];
                Some(true)
            }
            None => Some(false),
            Some(_) => None,
        }
    }
}

/// The index of the closing quote of a string without escapes or control
/// characters that starts at `at`.
#[inline]
fn plain_end(bytes: &[u8], mut at: usize) -> Option<usize> {
    while let Some(&b) = bytes.get(at) {
        match b {
            b'"' => return Some(at),
            b'\\' | 0..0x20 => return None,
            _ => at += 1,
        }
    }
    None
}

/// Cold fallback for `Exact::natural` (10..=19 digits or < 9 bytes remaining).
/// Takes the slice by value so `Exact` stays in registers on the hot path.
#[cold]
#[inline(never)]
fn natural_cold(s: &[u8]) -> Option<(u64, &[u8])> {
    let (n, len) = bytewise_natural(s)?;
    if len > 1 && s[0] == b'0' {
        return None;
    }
    Some((n, &s[len..]))
}

/// The leading run of 1 to 19 digits of `s`, read a byte at a time: its
/// value and length.
#[cold]
fn bytewise_natural(s: &[u8]) -> Option<(u64, usize)> {
    let (mut n, mut len) = (0u64, 0);
    for &b in s.iter().take(20) {
        let d = b.wrapping_sub(b'0');
        if d > 9 {
            break;
        }
        // Nineteen digits stay below 2^64.
        n = n.wrapping_mul(10).wrapping_add(u64::from(d));
        len += 1;
    }
    (1..=19).contains(&len).then_some((n, len))
}

const ZEROS: u64 = 0x3030_3030_3030_3030;

/// The number of leading decimal digits in the eight bytes `w - ZEROS`.
/// A byte below `'0'` borrows from the bytes after it, which only matters
/// past the first non-digit.
#[inline(always)]
fn digit_run(w: u64) -> usize {
    let non_digit = (w.wrapping_add(0x7676_7676_7676_7676) | w) & 0x8080_8080_8080_8080;
    (non_digit.trailing_zeros() / 8) as usize
}

/// The value of all 8 decimal digits in `w - ZEROS`.
#[inline(always)]
fn digits_value_8(w: u64) -> u64 {
    let pairs = w.wrapping_mul(10).wrapping_add(w >> 8);
    let low = (pairs & 0x0000_00FF_0000_00FF).wrapping_mul(100 + (1_000_000 << 32));
    let high = ((pairs >> 16) & 0x0000_00FF_0000_00FF).wrapping_mul(1 + (10_000 << 32));
    low.wrapping_add(high) >> 32
}

/// The value of the first `run` (1 to 8) digits of `w - ZEROS`: shifted to
/// the top, the digits are combined pairwise, then the pairs in two
/// multiplications.
#[inline(always)]
fn digits_value(w: u64, run: usize) -> u64 {
    digits_value_8(w << (64 - 8 * run))
}

const BLOCK_BYTES: usize = 4 << 20;

/// Read `input` on a separate thread and pass each line-aligned block
/// (stripped of its trailing newline, if any) to `consume` in order. Stops
/// at the first error, from reading or from `consume`.
pub(crate) fn blocks(
    input: impl Read + Send,
    mut consume: impl FnMut(&[u8]) -> Result<()>,
) -> Result<()> {
    let (block_tx, block_rx) = mpsc::sync_channel::<Vec<u8>>(2);
    let (spent_tx, spent_rx) = mpsc::channel::<Vec<u8>>();
    std::thread::scope(|scope| {
        let reader = std::thread::Builder::new()
            .name("read".into())
            .spawn_scoped(scope, move || read_blocks(input, block_tx, spent_rx))
            .map_err(|e| crate::error::Error::Internal(format!("cannot create reader thread: {e}").into()))?;
        let result = (|| {
            for block in &block_rx {
                let bytes = block.strip_suffix(b"\n").unwrap_or(&block);
                consume(bytes)?;
                let _ = spent_tx.send(block);
            }
            Ok(())
        })();
        drop(block_rx);
        let read = reader
            .join()
            .unwrap_or_else(|_| Err(crate::error::Error::Internal("input reader panicked".into())));
        result.and(read)
    })
}

/// Send `input` in blocks of whole lines; the input's last line need not
/// end with a newline. Blocks come back through `spent` for reuse.
fn read_blocks(
    mut input: impl Read,
    blocks: mpsc::SyncSender<Vec<u8>>,
    spent: mpsc::Receiver<Vec<u8>>,
) -> Result<()> {
    let mut block = Vec::new();
    let mut filled = 0;
    loop {
        if block.len() == filled {
            block.resize(filled + BLOCK_BYTES, 0);
        }
        let n = input
            .read(&mut block[filled..])
            .map_err(|e| crate::error::Error::Internal(e.to_string().into()))?;
        if n == 0 {
            block.truncate(filled);
            if !block.is_empty() {
                let _ = blocks.send(block);
            }
            return Ok(());
        }
        let start = filled;
        filled += n;
        // A line longer than a block keeps the block growing until it ends.
        if filled >= BLOCK_BYTES
            && let Some(last) = memchr::memrchr(b'\n', &block[start..filled])
        {
            let cut = start + last + 1;
            // A returned block keeps its length, so only its growth is zeroed.
            let mut next = spent.try_recv().unwrap_or_default();
            let carry = filled - cut;
            if next.len() < carry {
                next.resize(carry, 0);
            }
            next[..carry].copy_from_slice(&block[cut..filled]);
            filled = carry;
            block.truncate(cut);
            if blocks.send(std::mem::replace(&mut block, next)).is_err() {
                return Ok(());
            }
        }
    }
}

#[cfg(test)]
include!("../tests/unit/ingest.rs");
