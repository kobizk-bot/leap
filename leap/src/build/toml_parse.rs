//! Minimal TOML v1.0 parser preserving exact key insertion order (matching `Lake.Toml.Table`).
#![forbid(unsafe_code)]

use std::fmt;

/// A TOML table preserving insertion order of entries.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct Table {
    pub items: Vec<(String, Value)>,
}

impl Table {
    pub fn get(&self, key: &str) -> Option<&Value> {
        self.items.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    pub fn contains_key(&self, key: &str) -> bool {
        self.items.iter().any(|(k, _)| k == key)
    }

    fn get_mut(&mut self, key: &str) -> Option<&mut Value> {
        self.items.iter_mut().find(|(k, _)| k == key).map(|(_, v)| v)
    }

    fn insert_new(&mut self, key: String, val: Value) -> Result<(), String> {
        if self.contains_key(&key) {
            return Err(format!("duplicate key `{key}`"));
        }
        self.items.push((key, val));
        Ok(())
    }
}

/// A parsed TOML value.
#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    String(String),
    Integer(i64),
    Float(f64),
    Boolean(bool),
    DateTime(String),
    Array(Vec<Value>),
    Table(Table),
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Value::String(s) => write!(f, "{s:?}"),
            Value::Integer(n) => write!(f, "{n}"),
            Value::Float(x) => write!(f, "{x}"),
            Value::Boolean(b) => write!(f, "{b}"),
            Value::DateTime(s) => write!(f, "{s}"),
            Value::Array(_) => write!(f, "[...]"),
            Value::Table(_) => write!(f, "{{...}}"),
        }
    }
}

/// Parse a TOML document into its root [`Table`].
pub fn parse(input: &str) -> Result<Table, String> {
    let mut p = Parser::new(input);
    let mut root = Table::default();
    let mut cur_path: Vec<String> = Vec::new();
    let mut explicit_tables: Vec<Vec<String>> = Vec::new();
    let mut defined_arrays: Vec<Vec<String>> = Vec::new();

    loop {
        p.skip_ws_and_newlines();
        if p.eof() {
            break;
        }
        if p.peek() == Some(b'[') {
            if p.peek2() == Some(b'[') {
                p.pos += 2;
                p.skip_inline_ws();
                let path = p.parse_key_path()?;
                p.skip_inline_ws();
                p.expect_bytes(b"]]")?;
                p.expect_eol_or_eof()?;
                ensure_array_table(&mut root, &path, &explicit_tables, &mut defined_arrays)?;
                cur_path = path;
            } else {
                p.pos += 1;
                p.skip_inline_ws();
                let path = p.parse_key_path()?;
                p.skip_inline_ws();
                p.expect_byte(b']')?;
                p.expect_eol_or_eof()?;
                ensure_explicit_table(&mut root, &path, &mut explicit_tables, &defined_arrays)?;
                cur_path = path;
            }
        } else {
            let key_path = p.parse_key_path()?;
            p.skip_inline_ws();
            p.expect_byte(b'=')?;
            p.skip_inline_ws();
            let val = p.parse_value()?;
            p.expect_eol_or_eof()?;
            let target = resolve_current_table_mut(&mut root, &cur_path)?;
            insert_dotted(target, &key_path, val)?;
        }
    }
    Ok(root)
}

fn ensure_explicit_table(
    root: &mut Table,
    path: &[String],
    explicit_tables: &mut Vec<Vec<String>>,
    defined_arrays: &[Vec<String>],
) -> Result<(), String> {
    if explicit_tables.iter().any(|p| p == path) {
        return Err(format!("duplicate table `{}`", path.join(".")));
    }
    if defined_arrays.iter().any(|p| p == path) {
        return Err(format!("cannot redefine array of tables `{}` as table", path.join(".")));
    }
    let mut cur = root;
    for (i, seg) in path.iter().enumerate() {
        let is_last = i + 1 == path.len();
        let idx = match cur.items.iter().position(|(k, _)| k == seg) {
            Some(idx) => idx,
            None => {
                cur.items.push((seg.clone(), Value::Table(Table::default())));
                cur.items.len() - 1
            }
        };
        match &mut cur.items[idx].1 {
            Value::Table(t) => cur = t,
            Value::Array(arr) if !is_last => match arr.last_mut() {
                Some(Value::Table(t)) => cur = t,
                _ => return Err(format!("key `{seg}` is not a table")),
            },
            _ => return Err(format!("key `{seg}` is not a table")),
        }
    }
    explicit_tables.push(path.to_vec());
    Ok(())
}

fn ensure_array_table(
    root: &mut Table,
    path: &[String],
    explicit_tables: &[Vec<String>],
    defined_arrays: &mut Vec<Vec<String>>,
) -> Result<(), String> {
    if explicit_tables.iter().any(|p| p == path) {
        return Err(format!("cannot redefine table `{}` as array of tables", path.join(".")));
    }
    let mut cur = root;
    for (i, seg) in path.iter().enumerate() {
        let is_last = i + 1 == path.len();
        if !is_last {
            let idx = match cur.items.iter().position(|(k, _)| k == seg) {
                Some(idx) => idx,
                None => {
                    cur.items.push((seg.clone(), Value::Table(Table::default())));
                    cur.items.len() - 1
                }
            };
            match &mut cur.items[idx].1 {
                Value::Table(t) => cur = t,
                Value::Array(arr) => match arr.last_mut() {
                    Some(Value::Table(t)) => cur = t,
                    _ => return Err(format!("key `{seg}` is not a table")),
                },
                _ => return Err(format!("key `{seg}` is not a table")),
            }
        } else {
            if let Some(existing) = cur.get_mut(seg) {
                match existing {
                    Value::Array(arr) => arr.push(Value::Table(Table::default())),
                    _ => return Err(format!("key `{seg}` is already defined as non-array")),
                }
            } else {
                cur.items.push((seg.clone(), Value::Array(vec![Value::Table(Table::default())])));
            }
        }
    }
    if !defined_arrays.iter().any(|p| p == path) {
        defined_arrays.push(path.to_vec());
    }
    Ok(())
}

fn resolve_current_table_mut<'a>(root: &'a mut Table, path: &[String]) -> Result<&'a mut Table, String> {
    let mut cur = root;
    for seg in path {
        match cur.get_mut(seg) {
            Some(Value::Table(t)) => cur = t,
            Some(Value::Array(arr)) => match arr.last_mut() {
                Some(Value::Table(t)) => cur = t,
                _ => return Err(format!("key `{seg}` is not a table")),
            },
            _ => return Err(format!("internal: table `{seg}` missing")),
        }
    }
    Ok(cur)
}

fn insert_dotted(table: &mut Table, path: &[String], val: Value) -> Result<(), String> {
    let mut cur = table;
    for (i, seg) in path.iter().enumerate() {
        if i + 1 == path.len() {
            return cur.insert_new(seg.clone(), val);
        }
        let idx = match cur.items.iter().position(|(k, _)| k == seg) {
            Some(idx) => idx,
            None => {
                cur.items.push((seg.clone(), Value::Table(Table::default())));
                cur.items.len() - 1
            }
        };
        match &mut cur.items[idx].1 {
            Value::Table(t) => cur = t,
            _ => return Err(format!("key `{seg}` is not a table")),
        }
    }
    Err(String::from("empty key path"))
}

struct Parser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(src: &'a str) -> Self {
        Self { src, bytes: src.as_bytes(), pos: 0 }
    }

    fn eof(&self) -> bool {
        self.pos >= self.bytes.len()
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn peek2(&self) -> Option<u8> {
        self.bytes.get(self.pos + 1).copied()
    }

    fn starts_with(&self, s: &[u8]) -> bool {
        self.bytes[self.pos..].starts_with(s)
    }

    fn err(&self, msg: &str) -> String {
        let line = self.bytes[..self.pos].iter().filter(|&&b| b == b'\n').count() + 1;
        format!("TOML parse error at line {line}: {msg}")
    }

    fn skip_inline_ws(&mut self) {
        while let Some(b) = self.peek() {
            if b == b' ' || b == b'\t' {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn skip_comment(&mut self) {
        if self.peek() == Some(b'#') {
            while let Some(b) = self.peek() {
                if b == b'\n' {
                    break;
                }
                self.pos += 1;
            }
        }
    }

    fn skip_ws_and_newlines(&mut self) {
        loop {
            while let Some(b) = self.peek() {
                if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            if self.peek() == Some(b'#') {
                self.skip_comment();
            } else {
                break;
            }
        }
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), String> {
        if self.peek() == Some(expected) {
            self.pos += 1;
            Ok(())
        } else {
            Err(self.err(&format!("expected `{}`", expected as char)))
        }
    }

    fn expect_bytes(&mut self, expected: &[u8]) -> Result<(), String> {
        if self.starts_with(expected) {
            self.pos += expected.len();
            Ok(())
        } else {
            Err(self.err(&format!("expected `{}`", String::from_utf8_lossy(expected))))
        }
    }

    fn expect_eol_or_eof(&mut self) -> Result<(), String> {
        self.skip_inline_ws();
        self.skip_comment();
        match self.peek() {
            None => Ok(()),
            Some(b'\n') => {
                self.pos += 1;
                Ok(())
            }
            Some(b'\r') if self.peek2() == Some(b'\n') => {
                self.pos += 2;
                Ok(())
            }
            Some(b) => Err(self.err(&format!("unexpected character `{}` after statement", b as char))),
        }
    }

    fn parse_key_path(&mut self) -> Result<Vec<String>, String> {
        let mut path = vec![self.parse_simple_key()?];
        loop {
            self.skip_inline_ws();
            if self.peek() == Some(b'.') {
                self.pos += 1;
                self.skip_inline_ws();
                path.push(self.parse_simple_key()?);
            } else {
                break;
            }
        }
        Ok(path)
    }

    fn parse_simple_key(&mut self) -> Result<String, String> {
        match self.peek() {
            Some(b'"') => self.parse_basic_string(),
            Some(b'\'') => self.parse_literal_string(),
            Some(b) if is_bare_key_byte(b) => {
                let start = self.pos;
                while let Some(c) = self.peek() {
                    if is_bare_key_byte(c) {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                Ok(self.src[start..self.pos].to_owned())
            }
            _ => Err(self.err("expected key")),
        }
    }

    fn parse_value(&mut self) -> Result<Value, String> {
        match self.peek() {
            Some(b'"') => {
                if self.starts_with(b"\"\"\"") {
                    self.parse_multiline_basic_string().map(Value::String)
                } else {
                    self.parse_basic_string().map(Value::String)
                }
            }
            Some(b'\'') => {
                if self.starts_with(b"'''") {
                    self.parse_multiline_literal_string().map(Value::String)
                } else {
                    self.parse_literal_string().map(Value::String)
                }
            }
            Some(b'[') => self.parse_array(),
            Some(b'{') => self.parse_inline_table(),
            Some(_) => self.parse_scalar(),
            None => Err(self.err("expected value")),
        }
    }

    fn parse_basic_string(&mut self) -> Result<String, String> {
        self.expect_byte(b'"')?;
        let mut out = String::new();
        while !self.eof() {
            let b = self.bytes[self.pos];
            match b {
                b'"' => {
                    self.pos += 1;
                    return Ok(out);
                }
                b'\\' => {
                    self.pos += 1;
                    out.push(self.parse_escape()?);
                }
                b'\n' | b'\r' => return Err(self.err("unterminated basic string")),
                _ => {
                    let ch = self.src[self.pos..].chars().next().ok_or_else(|| self.err("invalid UTF-8"))?;
                    self.pos += ch.len_utf8();
                    out.push(ch);
                }
            }
        }
        Err(self.err("unterminated basic string"))
    }

    fn parse_multiline_basic_string(&mut self) -> Result<String, String> {
        self.expect_bytes(b"\"\"\"")?;
        if self.peek() == Some(b'\n') {
            self.pos += 1;
        } else if self.starts_with(b"\r\n") {
            self.pos += 2;
        }
        let mut out = String::new();
        while !self.eof() {
            if self.starts_with(b"\"\"\"") {
                self.pos += 3;
                // Up to 2 additional quotes immediately before closing `"""` are part of the string.
                let mut extra = 0;
                while self.peek() == Some(b'"') && extra < 2 {
                    out.push('"');
                    self.pos += 1;
                    extra += 1;
                }
                return Ok(out);
            }
            let b = self.bytes[self.pos];
            if b == b'\\' {
                self.pos += 1;
                // Line-ending backslash trims whitespace and newlines.
                let save = self.pos;
                self.skip_inline_ws();
                if self.peek() == Some(b'\n') || self.starts_with(b"\r\n") {
                    while let Some(c) = self.peek() {
                        if matches!(c, b' ' | b'\t' | b'\r' | b'\n') {
                            self.pos += 1;
                        } else {
                            break;
                        }
                    }
                } else {
                    self.pos = save;
                    out.push(self.parse_escape()?);
                }
            } else if b == b'\r' && self.peek2() == Some(b'\n') {
                self.pos += 2;
                out.push('\n');
            } else {
                let ch = self.src[self.pos..].chars().next().ok_or_else(|| self.err("invalid UTF-8"))?;
                self.pos += ch.len_utf8();
                out.push(ch);
            }
        }
        Err(self.err("unterminated multiline basic string"))
    }

    fn parse_escape(&mut self) -> Result<char, String> {
        let b = self.peek().ok_or_else(|| self.err("unterminated escape"))?;
        self.pos += 1;
        match b {
            b'b' => Ok('\u{0008}'),
            b't' => Ok('\t'),
            b'n' => Ok('\n'),
            b'f' => Ok('\u{000C}'),
            b'r' => Ok('\r'),
            b'"' => Ok('"'),
            b'\\' => Ok('\\'),
            b'u' => self.parse_unicode_escape(4),
            b'U' => self.parse_unicode_escape(8),
            _ => Err(self.err(&format!("invalid escape `\\{}`", b as char))),
        }
    }

    fn parse_unicode_escape(&mut self, len: usize) -> Result<char, String> {
        if self.pos + len > self.bytes.len() {
            return Err(self.err("truncated unicode escape"));
        }
        let hex = &self.src[self.pos..self.pos + len];
        self.pos += len;
        let code = u32::from_str_radix(hex, 16).map_err(|_| self.err("invalid hex in unicode escape"))?;
        char::from_u32(code).ok_or_else(|| self.err("invalid unicode scalar value"))
    }

    fn parse_literal_string(&mut self) -> Result<String, String> {
        self.expect_byte(b'\'')?;
        let start = self.pos;
        while !self.eof() {
            match self.bytes[self.pos] {
                b'\'' => {
                    let s = self.src[start..self.pos].to_owned();
                    self.pos += 1;
                    return Ok(s);
                }
                b'\n' | b'\r' => return Err(self.err("unterminated literal string")),
                _ => self.pos += 1,
            }
        }
        Err(self.err("unterminated literal string"))
    }

    fn parse_multiline_literal_string(&mut self) -> Result<String, String> {
        self.expect_bytes(b"'''")?;
        if self.peek() == Some(b'\n') {
            self.pos += 1;
        } else if self.starts_with(b"\r\n") {
            self.pos += 2;
        }
        let mut out = String::new();
        while !self.eof() {
            if self.starts_with(b"'''") {
                self.pos += 3;
                let mut extra = 0;
                while self.peek() == Some(b'\'') && extra < 2 {
                    out.push('\'');
                    self.pos += 1;
                    extra += 1;
                }
                return Ok(out);
            }
            if self.bytes[self.pos] == b'\r' && self.peek2() == Some(b'\n') {
                self.pos += 2;
                out.push('\n');
            } else {
                let ch = self.src[self.pos..].chars().next().ok_or_else(|| self.err("invalid UTF-8"))?;
                self.pos += ch.len_utf8();
                out.push(ch);
            }
        }
        Err(self.err("unterminated multiline literal string"))
    }

    fn parse_array(&mut self) -> Result<Value, String> {
        self.expect_byte(b'[')?;
        let mut items = Vec::new();
        loop {
            self.skip_ws_and_newlines();
            if self.peek() == Some(b']') {
                self.pos += 1;
                return Ok(Value::Array(items));
            }
            items.push(self.parse_value()?);
            self.skip_ws_and_newlines();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b']') => {
                    self.pos += 1;
                    return Ok(Value::Array(items));
                }
                _ => return Err(self.err("expected `,` or `]` in array")),
            }
        }
    }

    fn parse_inline_table(&mut self) -> Result<Value, String> {
        self.expect_byte(b'{')?;
        let mut table = Table::default();
        self.skip_inline_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(Value::Table(table));
        }
        loop {
            self.skip_inline_ws();
            let key_path = self.parse_key_path()?;
            self.skip_inline_ws();
            self.expect_byte(b'=')?;
            self.skip_inline_ws();
            let val = self.parse_value()?;
            insert_dotted(&mut table, &key_path, val)?;
            self.skip_inline_ws();
            match self.peek() {
                Some(b',') => self.pos += 1,
                Some(b'}') => {
                    self.pos += 1;
                    return Ok(Value::Table(table));
                }
                _ => return Err(self.err("expected `,` or `}` in inline table")),
            }
        }
    }

    fn parse_scalar(&mut self) -> Result<Value, String> {
        let start = self.pos;
        while let Some(b) = self.peek() {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b',' | b']' | b'}' | b'#') {
                break;
            }
            self.pos += 1;
        }
        // RFC 3339 datetimes can have a single space between date and time (`2024-01-01 12:00:00Z`).
        if self.pos - start == 10
            && self.bytes[start + 4] == b'-'
            && self.bytes[start + 7] == b'-'
            && self.peek() == Some(b' ')
            && self.peek2().is_some_and(|b| b.is_ascii_digit())
        {
            self.pos += 1;
            while let Some(b) = self.peek() {
                if matches!(b, b' ' | b'\t' | b'\r' | b'\n' | b',' | b']' | b'}' | b'#') {
                    break;
                }
                self.pos += 1;
            }
        }
        let raw = &self.src[start..self.pos];
        if raw.is_empty() {
            return Err(self.err("expected scalar value"));
        }
        match raw {
            "true" => return Ok(Value::Boolean(true)),
            "false" => return Ok(Value::Boolean(false)),
            "inf" | "+inf" => return Ok(Value::Float(f64::INFINITY)),
            "-inf" => return Ok(Value::Float(f64::NEG_INFINITY)),
            "nan" | "+nan" | "-nan" => return Ok(Value::Float(f64::NAN)),
            _ => {}
        }
        if looks_like_datetime(raw) {
            return Ok(Value::DateTime(raw.to_owned()));
        }
        if let Some(n) = parse_toml_int(raw) {
            return Ok(Value::Integer(n));
        }
        if let Some(x) = parse_toml_float(raw) {
            return Ok(Value::Float(x));
        }
        Err(self.err(&format!("invalid scalar `{raw}`")))
    }
}

fn is_bare_key_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

fn looks_like_datetime(s: &str) -> bool {
    let b = s.as_bytes();
    (b.len() >= 10 && b[4] == b'-' && b[7] == b'-' && b[0..4].iter().all(u8::is_ascii_digit))
        || (b.len() >= 8 && b[2] == b':' && b[5] == b':' && b[0..2].iter().all(u8::is_ascii_digit))
}

fn parse_toml_int(raw: &str) -> Option<i64> {
    if raw.starts_with("0x") {
        let digits = strip_underscores(&raw[2..], |b| b.is_ascii_hexdigit())?;
        return i64::from_str_radix(&digits, 16).ok();
    }
    if raw.starts_with("0o") {
        let digits = strip_underscores(&raw[2..], |b| matches!(b, b'0'..=b'7'))?;
        return i64::from_str_radix(&digits, 8).ok();
    }
    if raw.starts_with("0b") {
        let digits = strip_underscores(&raw[2..], |b| b == b'0' || b == b'1')?;
        return i64::from_str_radix(&digits, 2).ok();
    }
    let (neg, rest) = if let Some(r) = raw.strip_prefix('-') {
        (true, r)
    } else if let Some(r) = raw.strip_prefix('+') {
        (false, r)
    } else {
        (false, raw)
    };
    let digits = strip_underscores(rest, |b| b.is_ascii_digit())?;
    if digits.len() > 1 && digits.starts_with('0') {
        return None;
    }
    if neg {
        format!("-{digits}").parse::<i64>().ok()
    } else {
        digits.parse::<i64>().ok()
    }
}

fn parse_toml_float(raw: &str) -> Option<f64> {
    if !raw.contains('.') && !raw.contains('e') && !raw.contains('E') {
        return None;
    }
    let clean: String = raw.chars().filter(|&c| c != '_').collect();
    clean.parse::<f64>().ok()
}

fn strip_underscores(s: &str, pred: impl Fn(u8) -> bool) -> Option<String> {
    if s.is_empty() || s.starts_with('_') || s.ends_with('_') {
        return None;
    }
    let mut out = String::with_capacity(s.len());
    let mut prev_underscore = false;
    for b in s.bytes() {
        if b == b'_' {
            if prev_underscore {
                return None;
            }
            prev_underscore = true;
        } else if pred(b) {
            out.push(b as char);
            prev_underscore = false;
        } else {
            return None;
        }
    }
    (!out.is_empty()).then_some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_strata_like_lakefile() {
        let input = r#"
name = "Strata"
version = "0.1.0"
defaultTargets = ["Strata", "StrataToCBMC"]

[leanOptions]
warningAsError = true
weak.linter.strata.flexible = true
pp.unicode.fun = true
maxHeartbeats = 400_000

[[require]]
name = "StrataDDM"
git = "https://github.com/strata-org/Strata-DDM"
rev = "main"

[[require]]
name = "plausible"
git = "https://github.com/leanprover-community/plausible.git"
rev = "v4.36.0"

[[lean_lib]]
name = "Strata"
moreLeancArgs = ["-fbracket-depth=512"]

[[lean_lib]]
name = "CoreSyntaxGen"
srcDir = "editors"
globs = ["CoreSyntaxGen"]

[[lean_exe]]
name = "StrataTestMain"
root = "Scripts.StrataTestMain"
needs = ["Strata", "StrataLaurel"]
"#;
        let doc = parse(input).expect("parse TOML");
        assert_eq!(doc.get("name"), Some(&Value::String("Strata".into())));
        let Value::Table(opts) = doc.get("leanOptions").unwrap() else { panic!("leanOptions table") };
        assert_eq!(opts.get("warningAsError"), Some(&Value::Boolean(true)));
        assert_eq!(opts.get("maxHeartbeats"), Some(&Value::Integer(400_000)));
        let Value::Table(weak) = opts.get("weak").unwrap() else { panic!("weak table") };
        let Value::Table(linter) = weak.get("linter").unwrap() else { panic!("linter table") };
        let Value::Table(strata) = linter.get("strata").unwrap() else { panic!("strata table") };
        assert_eq!(strata.get("flexible"), Some(&Value::Boolean(true)));
        let Value::Array(reqs) = doc.get("require").unwrap() else { panic!("require array") };
        assert_eq!(reqs.len(), 2);
        let Value::Array(libs) = doc.get("lean_lib").unwrap() else { panic!("lean_lib array") };
        assert_eq!(libs.len(), 2);
    }

    #[test]
    fn preserves_insertion_order_and_inline_tables() {
        let input = r#"
leanOptions = [
  { name = "pp.all", value = true },
  ["autoImplicit", false],
]
multiline = """
hello \
  world"""
literal = 'a\b\c'
"#;
        let doc = parse(input).expect("parse TOML");
        assert_eq!(doc.get("multiline"), Some(&Value::String("hello world".into())));
        assert_eq!(doc.get("literal"), Some(&Value::String(r"a\b\c".into())));
        let Value::Array(arr) = doc.get("leanOptions").unwrap() else { panic!("array") };
        assert_eq!(arr.len(), 2);
    }

    #[test]
    fn rejects_duplicate_keys() {
        assert!(parse("a = 1\na = 2\n").is_err());
        assert!(parse("[a]\nx = 1\n[a]\ny = 2\n").is_err());
    }
}
