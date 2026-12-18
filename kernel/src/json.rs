//! A strict JSON reader for single export records.
//!
//! A line is parsed into a reusable flat document whose strings and numbers
//! borrow from the line. Duplicate object keys (compared after unescaping) are
//! errors, so no repeated field can silently replace another, and nesting is
//! limited so adversarial input cannot exhaust the stack.
use crate::error::Error;
use num_bigint::BigUint;
use std::borrow::Cow;

type Result<T> = std::result::Result<T, Error>;

const MAX_DEPTH: usize = 128;

#[derive(Clone, Copy)]
enum Item {
    Null,
    Bool(bool),
    Number { start: u32, end: u32 },
    String { start: u32, end: u32, escaped: bool },
    Array { first: u32, len: u32 },
    Object { first: u32, len: u32 },
}

/// A parsed line. Containers refer to ranges of `links`: an array's elements,
/// or an object's alternating keys and values.
#[derive(Default)]
pub(crate) struct Document {
    items: Vec<Item>,
    links: Vec<u32>,
    stack: Vec<u32>,
}

#[derive(Clone, Copy)]
pub(crate) struct Value<'a> {
    text: &'a str,
    doc: &'a Document,
    index: u32,
}

impl Document {
    /// Parse one complete JSON value occupying all of `text` (surrounding
    /// whitespace allowed) and return its root.
    pub(crate) fn parse<'a>(&'a mut self, text: &'a str) -> Result<Value<'a>> {
        self.items.clear();
        self.links.clear();
        self.stack.clear();
        let bytes = text.as_bytes();
        if bytes.len() >= u32::MAX as usize {
            return Err("JSON record too long".into());
        }
        let mut cursor = 0;
        let root = self.value(bytes, &mut cursor, 0)?;
        skip_whitespace(bytes, &mut cursor);
        if cursor != bytes.len() {
            return Err("trailing JSON content".into());
        }
        Ok(Value {
            text,
            doc: self,
            index: root,
        })
    }

    fn push(&mut self, item: Item) -> u32 {
        self.items.push(item);
        (self.items.len() - 1) as u32
    }

    fn value(&mut self, bytes: &[u8], cursor: &mut usize, depth: usize) -> Result<u32> {
        skip_whitespace(bytes, cursor);
        match bytes.get(*cursor) {
            Some(b'{') => self.object(bytes, cursor, depth),
            Some(b'[') => self.array(bytes, cursor, depth),
            Some(b'"') => {
                let (start, end, escaped) = string(bytes, cursor)?;
                Ok(self.push(Item::String {
                    start,
                    end,
                    escaped,
                }))
            }
            Some(b't') => self.literal(bytes, cursor, b"true", Item::Bool(true)),
            Some(b'f') => self.literal(bytes, cursor, b"false", Item::Bool(false)),
            Some(b'n') => self.literal(bytes, cursor, b"null", Item::Null),
            Some(b'-' | b'0'..=b'9') => {
                let (start, end) = number(bytes, cursor)?;
                Ok(self.push(Item::Number { start, end }))
            }
            _ => Err("missing JSON value".into()),
        }
    }

    fn literal(
        &mut self,
        bytes: &[u8],
        cursor: &mut usize,
        word: &[u8],
        item: Item,
    ) -> Result<u32> {
        if !bytes[*cursor..].starts_with(word) {
            return Err("invalid JSON literal".into());
        }
        *cursor += word.len();
        Ok(self.push(item))
    }

    fn array(&mut self, bytes: &[u8], cursor: &mut usize, depth: usize) -> Result<u32> {
        if depth >= MAX_DEPTH {
            return Err("JSON nesting limit exceeded".into());
        }
        *cursor += 1;
        let base = self.stack.len();
        skip_whitespace(bytes, cursor);
        if bytes.get(*cursor) == Some(&b']') {
            *cursor += 1;
        } else {
            loop {
                let element = self.value(bytes, cursor, depth + 1)?;
                self.stack.push(element);
                skip_whitespace(bytes, cursor);
                match bytes.get(*cursor) {
                    Some(b']') => {
                        *cursor += 1;
                        break;
                    }
                    Some(b',') => *cursor += 1,
                    _ => return Err("expected JSON array separator".into()),
                }
            }
        }
        let (first, len) = self.close(base);
        Ok(self.push(Item::Array { first, len }))
    }

    fn object(&mut self, bytes: &[u8], cursor: &mut usize, depth: usize) -> Result<u32> {
        if depth >= MAX_DEPTH {
            return Err("JSON nesting limit exceeded".into());
        }
        *cursor += 1;
        let base = self.stack.len();
        skip_whitespace(bytes, cursor);
        if bytes.get(*cursor) == Some(&b'}') {
            *cursor += 1;
        } else {
            loop {
                skip_whitespace(bytes, cursor);
                if bytes.get(*cursor) != Some(&b'"') {
                    return Err("expected JSON object key".into());
                }
                let (start, end, escaped) = string(bytes, cursor)?;
                let key = self.push(Item::String {
                    start,
                    end,
                    escaped,
                });
                skip_whitespace(bytes, cursor);
                if bytes.get(*cursor) != Some(&b':') {
                    return Err("expected JSON key separator".into());
                }
                *cursor += 1;
                let value = self.value(bytes, cursor, depth + 1)?;
                self.stack.push(key);
                self.stack.push(value);
                skip_whitespace(bytes, cursor);
                match bytes.get(*cursor) {
                    Some(b'}') => {
                        *cursor += 1;
                        break;
                    }
                    Some(b',') => *cursor += 1,
                    _ => return Err("expected JSON object separator".into()),
                }
            }
        }
        self.reject_duplicate_keys(bytes, base)?;
        let (first, len) = self.close(base);
        Ok(self.push(Item::Object {
            first,
            len: len / 2,
        }))
    }

    fn close(&mut self, base: usize) -> (u32, u32) {
        let first = self.links.len() as u32;
        self.links.extend(self.stack.drain(base..));
        (first, self.links.len() as u32 - first)
    }

    fn reject_duplicate_keys(&self, bytes: &[u8], base: usize) -> Result<()> {
        let keys = &self.stack[base..];
        let text = std::str::from_utf8(bytes).expect("records are validated UTF-8");
        for i in (0..keys.len()).step_by(2) {
            for j in (i + 2..keys.len()).step_by(2) {
                let (a, b) = (self.items[keys[i] as usize], self.items[keys[j] as usize]);
                if decode(text, a)? == decode(text, b)? {
                    return Err(format!("duplicate JSON key {}", decode(text, a)?).into());
                }
            }
        }
        Ok(())
    }
}

fn skip_whitespace(bytes: &[u8], cursor: &mut usize) {
    while matches!(bytes.get(*cursor), Some(b' ' | b'\t' | b'\n' | b'\r')) {
        *cursor += 1;
    }
}

/// Scan a string token; return the span of its contents and whether it
/// contains escapes. Escapes are validated here and decoded on demand.
fn string(bytes: &[u8], cursor: &mut usize) -> Result<(u32, u32, bool)> {
    *cursor += 1;
    let start = *cursor;
    let mut escaped = false;
    loop {
        match bytes.get(*cursor) {
            None => return Err("unterminated JSON string".into()),
            Some(b'"') => break,
            Some(b'\\') => {
                escaped = true;
                match bytes.get(*cursor + 1) {
                    Some(b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't') => *cursor += 2,
                    Some(b'u') => {
                        let unit = unicode_escape(bytes, *cursor)?;
                        *cursor += 6;
                        if (0xDC00..0xE000).contains(&unit) {
                            return Err("unpaired JSON surrogate".into());
                        }
                        if (0xD800..0xDC00).contains(&unit) {
                            let low = unicode_escape(bytes, *cursor)?;
                            if !(0xDC00..0xE000).contains(&low) {
                                return Err("unpaired JSON surrogate".into());
                            }
                            *cursor += 6;
                        }
                    }
                    _ => return Err("invalid JSON escape".into()),
                }
            }
            Some(&b) if b < 0x20 => return Err("control character in JSON string".into()),
            Some(_) => *cursor += 1,
        }
    }
    let end = *cursor;
    *cursor += 1;
    Ok((start as u32, end as u32, escaped))
}

/// The code unit of a `\uXXXX` escape starting at `at`.
fn unicode_escape(bytes: &[u8], at: usize) -> Result<u32> {
    let invalid = || Error::from("invalid JSON unicode escape");
    if bytes.get(at..at + 2) != Some(b"\\u") {
        return Err(invalid());
    }
    let hex = bytes.get(at + 2..at + 6).ok_or_else(invalid)?;
    let mut unit = 0;
    for &b in hex {
        let digit = match b {
            b'0'..=b'9' => b - b'0',
            b'a'..=b'f' => b - b'a' + 10,
            b'A'..=b'F' => b - b'A' + 10,
            _ => return Err(invalid()),
        };
        unit = unit * 16 + u32::from(digit);
    }
    Ok(unit)
}

/// Scan a number token, enforcing JSON's number grammar.
fn number(bytes: &[u8], cursor: &mut usize) -> Result<(u32, u32)> {
    let start = *cursor;
    let digits = |cursor: &mut usize| {
        let from = *cursor;
        while bytes.get(*cursor).is_some_and(u8::is_ascii_digit) {
            *cursor += 1;
        }
        *cursor - from
    };
    if bytes.get(*cursor) == Some(&b'-') {
        *cursor += 1;
    }
    let integer_start = *cursor;
    let count = digits(cursor);
    if count == 0 || (count > 1 && bytes[integer_start] == b'0') {
        return Err("invalid JSON number".into());
    }
    if bytes.get(*cursor) == Some(&b'.') {
        *cursor += 1;
        if digits(cursor) == 0 {
            return Err("invalid JSON number".into());
        }
    }
    if matches!(bytes.get(*cursor), Some(b'e' | b'E')) {
        *cursor += 1;
        if matches!(bytes.get(*cursor), Some(b'+' | b'-')) {
            *cursor += 1;
        }
        if digits(cursor) == 0 {
            return Err("invalid JSON number".into());
        }
    }
    Ok((start as u32, *cursor as u32))
}

fn decode(text: &str, item: Item) -> Result<Cow<'_, str>> {
    let Item::String {
        start,
        end,
        escaped,
    } = item
    else {
        return Err("expected string".into());
    };
    let raw = &text[start as usize..end as usize];
    if !escaped {
        return Ok(Cow::Borrowed(raw));
    }
    // Escapes are ASCII, so the runs between them lie on character boundaries.
    let bytes = raw.as_bytes();
    let mut out = String::with_capacity(raw.len());
    let mut run = 0;
    let mut at = 0;
    while at < bytes.len() {
        if bytes[at] != b'\\' {
            at += 1;
            continue;
        }
        out.push_str(&raw[run..at]);
        let c = match bytes[at + 1] {
            b'b' => '\u{8}',
            b'f' => '\u{c}',
            b'n' => '\n',
            b'r' => '\r',
            b't' => '\t',
            b'u' => {
                // Surrogate pairing was validated while scanning.
                let unit = unicode_escape(bytes, at)?;
                let code = if (0xD800..0xDC00).contains(&unit) {
                    at += 6;
                    0x10000 + ((unit - 0xD800) << 10) + (unicode_escape(bytes, at)? - 0xDC00)
                } else {
                    unit
                };
                at += 4;
                char::from_u32(code).expect("scanned escapes denote characters")
            }
            c => char::from(c),
        };
        out.push(c);
        at += 2;
        run = at;
    }
    out.push_str(&raw[run..]);
    Ok(Cow::Owned(out))
}

/// The elements of an array.
pub(crate) struct Elements<'a> {
    array: Value<'a>,
    /// The range of the remaining elements' links.
    next: usize,
    end: usize,
}

impl<'a> Iterator for Elements<'a> {
    type Item = Value<'a>;
    fn next(&mut self) -> Option<Value<'a>> {
        if self.next == self.end {
            return None;
        }
        let i = self.array.doc.links[self.next];
        self.next += 1;
        Some(self.array.at(i))
    }
    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.end - self.next, Some(self.end - self.next))
    }
}

impl<'a> Value<'a> {
    fn item(self) -> Item {
        self.doc.items[self.index as usize]
    }
    fn at(self, index: u32) -> Self {
        Self { index, ..self }
    }

    /// The number of members of an object (0 for other values).
    pub(crate) fn len(self) -> usize {
        match self.item() {
            Item::Object { len, .. } | Item::Array { len, .. } => len as usize,
            _ => 0,
        }
    }

    pub(crate) fn is_object(self) -> bool {
        matches!(self.item(), Item::Object { .. })
    }

    /// The members of an object, as (key, value) pairs.
    pub(crate) fn members(self) -> impl Iterator<Item = (Result<Cow<'a, str>>, Value<'a>)> {
        let (first, len) = match self.item() {
            Item::Object { first, len } => (first as usize, len as usize),
            _ => (0, 0),
        };
        let links = &self.doc.links[first..first + 2 * len];
        links.chunks_exact(2).map(move |pair| {
            let key = decode(self.text, self.doc.items[pair[0] as usize]);
            (key, self.at(pair[1]))
        })
    }

    /// The value of an object's member `key`; None for other values.
    pub(crate) fn get(self, key: &str) -> Option<Value<'a>> {
        self.members()
            .find(|(k, _)| k.as_ref().is_ok_and(|k| k == key))
            .map(|(_, v)| v)
    }

    pub(crate) fn field(self, key: &str) -> Result<Value<'a>> {
        self.get(key)
            .ok_or_else(|| format!("missing field {key}").into())
    }

    pub(crate) fn elements(self) -> Result<Elements<'a>> {
        let Item::Array { first, len } = self.item() else {
            return Err("expected array".into());
        };
        Ok(Elements {
            array: self,
            next: first as usize,
            end: (first + len) as usize,
        })
    }

    pub(crate) fn as_str(self) -> Result<Cow<'a, str>> {
        decode(self.text, self.item())
    }

    pub(crate) fn as_bool(self) -> Result<bool> {
        match self.item() {
            Item::Bool(b) => Ok(b),
            _ => Err("expected boolean".into()),
        }
    }

    /// The digits of a natural-number token: a number without sign,
    /// fraction or exponent.
    fn natural_digits(self) -> Result<&'a str> {
        let Item::Number { start, end } = self.item() else {
            return Err("expected natural number".into());
        };
        let digits = &self.text[start as usize..end as usize];
        if !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err("expected natural number".into());
        }
        Ok(digits)
    }

    /// A natural number that fits in 64 bits.
    pub(crate) fn as_u64(self) -> Result<u64> {
        self.natural_digits()?
            .parse()
            .map_err(|_| "expected nonnegative integer".into())
    }

    /// A natural number of any size: Some(n) when it fits in 64 bits, else
    /// None together with its exact value.
    pub(crate) fn as_natural(self) -> Result<std::result::Result<u64, BigUint>> {
        let digits = self.natural_digits()?;
        Ok(digits.parse::<u64>().map_err(|_| {
            digits
                .parse::<BigUint>()
                .expect("digits form a natural number")
        }))
    }
}

#[cfg(test)]
include!("../tests/unit/json.rs");
