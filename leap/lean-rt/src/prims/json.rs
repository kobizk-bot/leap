//! Lean JSON string parsing and compact printing.
#![forbid(unsafe_code)]
use crate::obj::*;

mod printer;
pub use printer::register;

#[derive(Debug, PartialEq)]
enum Error { Eof, Other(&'static str) }

fn next(source: &str, at: &mut usize) -> Result<char, Error> {
    let Some(c) = source[*at..].chars().next() else { return Err(Error::Eof); };
    *at += c.len_utf8();
    Ok(c)
}

fn hex(source: &str, at: &mut usize) -> Result<u16, Error> {
    match next(source, at)? {
        c @ '0'..='9' => Ok(c as u16 - '0' as u16),
        c @ 'a'..='f' => Ok(c as u16 - 'a' as u16 + 10),
        c @ 'A'..='F' => Ok(c as u16 - 'A' as u16 + 10),
        _ => Err(Error::Other("invalid hex character")),
    }
}

fn surrogate(source: &str, at: &mut usize, low: u16) -> Result<char, Error> {
    if next(source, at)? != '\\' || next(source, at)? != 'u' { return Err(Error::Other("")); }
    if !matches!(next(source, at)?, 'd' | 'D') { return Err(Error::Other("")); }
    let value = (hex(source, at)? << 8) | (hex(source, at)? << 4) | hex(source, at)?;
    if value < 0xc00 { return Err(Error::Other("")); }
    let value = (((u32::from(low) & 0x3ff) << 10) | (u32::from(value) & 0x3ff)) + 0x10000;
    char::from_u32(value).ok_or(Error::Other(""))
}

fn escaped(source: &str, at: &mut usize) -> Result<char, Error> {
    Ok(match next(source, at)? {
        c @ ('\\' | '"' | '/') => c,
        'b' => '\u{8}', 'f' => '\u{c}', 'n' => '\n', 'r' => '\r', 't' => '\t',
        'u' => {
            let value = (hex(source, at)? << 12) | (hex(source, at)? << 8)
                | (hex(source, at)? << 4) | hex(source, at)?;
            if value < 0xd800 || value >= 0xe000 { char::from_u32(u32::from(value)).expect("non-surrogate UInt16") }
            else if value >= 0xdc00 { '\u{fffd}' }
            else {
                // Parsec.attempt resets the input on failure before choosing the replacement character.
                let saved = *at;
                match surrogate(source, at, value) {
                    Ok(c) => c,
                    Err(_) => { *at = saved; '\u{fffd}' }
                }
            }
        }
        _ => return Err(Error::Other("illegal \\u escape")),
    })
}

fn body(source: &str, at: &mut usize, acc: &str) -> Result<String, Error> {
    let mut result = String::from(acc);
    loop {
        match next(source, at)? {
            '"' => return Ok(result),
            '\\' => result.push(escaped(source, at)?),
            c if c >= ' ' => result.push(c),
            _ => return Err(Error::Other("unexpected character in string")),
        }
    }
}

/// `strCore`'s body on the accumulator `acc` and the `(String, String.Pos)` input `input`, both owned, as its IR ABI
/// supplies them: `Parsec`'s result, the input at the position reached and the string or the error.
#[inline(never)]
pub fn string_body(acc: Obj, input: Obj) -> Obj {
    crate::interp::observe_str_capi(acc.borrow().addr());
    crate::interp::observe_str_capi(input.borrow().field(0).addr());
    let mut at = input.borrow().field(1).unbox();
    let value = body(input.borrow().field(0).str(), &mut at, acc.borrow().str());
    drop(acc);
    let mut state = input.unshared();
    state.set(1, Obj::scalar(at));
    let (kind, value) = match value {
        Ok(value) => (0, Obj::string(&value)),
        Err(Error::Eof) => (1, Obj::scalar(0)),
        Err(Error::Other(message)) => (1, Obj::ctor(1, [Obj::string(message)], 0)),
    };
    Obj::ctor(kind, [state, value], 0)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::typed::Value;

    pub(super) struct NoHost;
    impl crate::interp::Host for NoHost {
        fn can_hold_local_handles(&self) -> bool { false }
        fn ext_tag(_: &mut crate::interp::Rt<Self>, _: Ref<'_>) -> crate::interp::R<usize> {
            crate::interp::trap("external object")
        }
        fn ext_proj<'a>(_: &mut crate::interp::Rt<Self>, _: Ref<'a>, _: usize) -> crate::interp::R<Ref<'a>> {
            crate::interp::trap("external object")
        }
        fn ext_sproj(_: &mut crate::interp::Rt<Self>, _: Ref<'_>, _: usize, _: usize) -> crate::interp::R<u64> {
            crate::interp::trap("external object")
        }
    }

    fn input(source: &str, at: usize) -> Obj {
        Obj::ctor(0, [Obj::string(source), Obj::scalar(at)], 0)
    }

    fn result(value: Obj) -> (usize, usize, String, Option<String>) {
        let value = value.borrow();
        let (state, parsed) = (value.field(0), value.field(1));
        let text = if value.obj_tag() == 0 { Some(parsed.str().to_owned()) }
            else if parsed.is_scalar() { None }
            else { Some(parsed.field(0).str().to_owned()) };
        (value.obj_tag(), state.field(1).unbox(), state.field(0).str().to_owned(), text)
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the Lean core images of leap/lean-meta/lean-toolchain"]
    fn string_parser_matches_lean_ir() {
        let search = std::env::var("LEAP_LEAN_PATH").unwrap().split(':').map(Into::into).collect();
        let root = Obj::<crate::views::Name>::of_str("Lean.Data.Json.Parser").persist();
        let (mut rt, _images) = crate::load::load(NoHost, crate::images::Images::imported(search, &[root], &mut |_| None).unwrap(), &[], |_| {}).unwrap();
        let f = rt.find_str("Lean.Json.Parser.strCore").unwrap();
        // Keep all recursive calls on the reference IR, including when the builtin is installed: its code is decoded,
        // its calls resolved by name, before it is renamed out of the builtin's reach.
        rt.code_of(f);
        let saved_name = rt.fns[f as usize].name();
        let reference_name = Obj::<crate::views::Name>::of_str("JsonStringReference").persist();
        rt.fns[f as usize].set_name(reference_name);
        let mut cases: Vec<String> = ["", "\"tail", "abc\"tail", "α😀\"", "a\n", "a\0", "\\q", "\\u0Z00", "\\u123", "\\", "\\\"\\\\\\/\\b\\f\\n\\r\\t\""]
            .into_iter().map(str::to_owned).collect();
        for value in [0, 1, 0x1f, 0x7f, 0xd7ff, 0xd800, 0xdbff, 0xdc00, 0xdfff, 0xe000, 0xffff] {
            for tail in ["\"rest", "", "x\"", "\\uDC00\"", "\\uDFFF\"", "\\udbff\"", "\\u0061\"", "\\q"] {
                cases.push(format!("\\u{value:04X}{tail}"));
            }
        }
        let atoms = ["a", "α", "😀", "\\uD800", "\\udc00", "\\u1234", "\\t", "\\q", "\n", "\\\""];
        for a in atoms { for b in atoms { cases.push(format!("{a}{b}\"suffix")); } }
        for case in cases {
            for prefix in ["", "skipα"] {
                let source = format!("{prefix}{case}");
                let state = input(&source, prefix.len());
                let native = string_body(Obj::string("accα"), state.clone());
                let interpreted = rt.call_values(f, vec![Value::Obj(Obj::string("accα")), Value::Obj(input(&source, prefix.len()))]).unwrap();
                assert_eq!(result(native), result(interpreted), "{source:?}");
                assert_eq!(state.borrow().field(1).unbox(), prefix.len(), "shared input was mutated");
            }
        }
        rt.fns[f as usize].set_name(saved_name);
        let wrapper = rt.find_str("Lean.Json.Parser.str").unwrap();
        for source in ["abc\"rest", "\\ud800\\u0061\"", "\\q", "", "α😀\""] {
            let dispatched = rt.call_values(wrapper, vec![Value::Obj(input(source, 0))]).unwrap();
            let native = string_body(Obj::string(""), input(source, 0));
            assert_eq!(result(dispatched), result(native));
        }
    }

    #[test]
    fn surrogate_attempt_restores_position_and_string_errors_consume_their_character() {
        for (source, value, position) in [
            ("plain\"rest", Ok("plain".into()), 6),
            ("α😀\"", Ok("α😀".into()), 7),
            ("\\ud800\\udc00\"", Ok("\u{10000}".into()), 13),
            ("\\ud800x\"", Ok("\u{fffd}x".into()), 8),
            ("\\ud800\\u0061\"", Ok("\u{fffd}a".into()), 13),
            ("\\udc00\"", Ok("\u{fffd}".into()), 7),
            ("\\ud800\\q", Err(Error::Other("illegal \\u escape")), 8),
            ("a\n", Err(Error::Other("unexpected character in string")), 2),
            ("\\u0Z00", Err(Error::Other("invalid hex character")), 4),
            ("no quote", Err(Error::Eof), 8),
        ] {
            let mut at = 0;
            assert_eq!(body(source, &mut at, ""), value, "{source:?}");
            assert_eq!(at, position, "{source:?}");
        }
    }
}
