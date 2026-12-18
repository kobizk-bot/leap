//! Lean.Json.compress's work queue and string escaping.
#![forbid(unsafe_code)]
use super::*;
use crate::interp::{Host, Rt};
use crate::containers::Int;
use crate::view::{Array, Str};
use crate::views::{Json, JsonNumber, JsonView, TreeImplView};
use num_traits::ToPrimitive;

fn escaped(out: &mut String, text: &str) {
    const HEX: &[u8] = b"0123456789abcdef";
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            c if c < ' ' => {
                out.push_str("\\u00");
                out.push(HEX[c as usize >> 4] as char);
                out.push(HEX[c as usize & 15] as char);
            }
            c => out.push(c),
        }
    }
}

fn quoted(out: &mut String, text: &str) {
    out.push('"');
    escaped(out, text);
    out.push('"');
}

/// JsonNumber.toString bounds its decimal part by nine plus the mantissa's digit count.
fn number(out: &mut String, value: Ref<'_, JsonNumber>) {
    let mantissa = value.mantissa().downcast::<Int>().expect("a JSON number's mantissa is an Int").big().to_string();
    if mantissa == "0" { out.push('0'); return; }
    let exponent = value.exponent().big();
    if exponent == 0.into() { out.push_str(&mantissa); return; }
    let digits = mantissa.strip_prefix('-').unwrap_or(&mantissa);
    if mantissa.starts_with('-') { out.push('-'); }
    let bound = digits.len() + 9;
    let places = exponent.to_usize().map_or(bound, |n| n.min(bound));
    let exp = exponent - places;
    let split = digits.len().saturating_sub(places);
    out.push_str(if split == 0 { "0" } else { &digits[..split] });
    let right = digits[split..].trim_end_matches('0');
    if !right.is_empty() || exp != 0.into() {
        out.push('.');
        if !right.is_empty() {
            for _ in digits.len()..places { out.push('0'); }
            out.push_str(right);
        }
        if exp != 0.into() { out.push_str("e-"); out.push_str(&exp.to_string()); }
    }
}

struct Queue<'a> {
    kinds: Vec<usize>,
    values: Vec<Ref<'a, Json>>,
    keys: Vec<Ref<'a, Str>>,
}

impl Queue<'_> {
    fn render<H: Host>(mut self, rt: &mut Rt<H>, mut out: String) -> String {
        while let Some(kind) = self.kinds.pop() {
            match kind {
                0 => {
                    let value = self.values.pop().expect("JSON queue value");
                    match value.view() {
                        JsonView::Null => out.push_str("null"),
                        JsonView::Bool(b) => out.push_str(if b.b() { "true" } else { "false" }),
                        JsonView::Num(n) => number(&mut out, n.n()),
                        JsonView::Str(s) => {
                            let s = s.s();
                            rt.observe_str(s.addr());
                            quoted(&mut out, s.as_str());
                        }
                        JsonView::Arr(a) => {
                            out.push('[');
                            self.kinds.push(2);
                            for x in a.elems().iter().rev() {
                                self.kinds.push(1);
                                self.values.push(x);
                            }
                        }
                        JsonView::Obj(o) => {
                            out.push('{');
                            self.kinds.push(4);
                            // TreeMap.Raw.foldr visits right, key, left. The work queue pops the
                            // fields in the opposite order, preserving Lean's string-key order.
                            let mut tree = o.kv_pairs();
                            let mut path = Vec::new();
                            loop {
                                while let TreeImplView::Inner(node) = tree.view() { path.push(node); tree = node.r(); }
                                let Some(node) = path.pop() else { break; };
                                self.kinds.push(3);
                                self.keys.push(node.k());
                                self.values.push(node.v());
                                tree = node.l();
                            }
                        }
                    }
                }
                1 | 3 => {
                    if kind == 3 {
                        let k = self.keys.pop().expect("JSON queue field key");
                        rt.observe_str(k.addr());
                        quoted(&mut out, k.as_str());
                        out.push(':');
                    }
                    if self.kinds.last().copied() != Some(if kind == 1 { 2 } else { 4 }) { self.kinds.push(5); }
                    self.kinds.push(0);
                }
                2 => out.push(']'),
                4 => out.push('}'),
                5 => out.push(','),
                _ => unreachable!("JSON work-item kind"),
            }
        }
        out
    }
}

crate::prim! {
    /// `Lean.Json.compress (j)`.
    fn compress(rt) for crate::overrides::JsonCompress => (j) -> Obj<Str> {
        let queue = Queue { kinds: vec![0], values: vec![j.borrow()], keys: Vec::new() };
        Ok(Obj::string_of(&queue.render(rt, String::new())))
    }
}

crate::prim! {
    /// `Lean.Json.compress.go (acc) (q)`: its work queue `{ kinds, values, keys }`.
    fn compress_go(rt, acc: Obj<Str>, q: Obj) -> Obj<Str> {
        let (acc, q) = (acc.borrow(), q.borrow());
        rt.observe_str(acc.addr());
        let kinds = q.field(0).as_array().ok_or_else(|| crate::interp::Trap("a compress queue's kinds".into()))?.iter().map(|k| k.unbox()).collect();
        let values = q.field(1).check_shape::<Array<Json>>().map_err(crate::interp::Trap)?.iter().collect();
        let keys = q.field(2).check_shape::<Array<Str>>().map_err(crate::interp::Trap)?.iter().collect();
        let queue = Queue { kinds, values, keys };
        Ok(Obj::string_of(&queue.render(rt, acc.as_str().to_owned())))
    }
}

pub fn register<H: Host>(rt: &mut Rt<H>) {
    rt.over_sig(compress());
    rt.over_typed("_private.Lean.Data.Json.Printer.0.Lean.Json.compress.go", compress_go());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::typed::Value;
    use crate::view::Nat;
    use crate::views::Name;

    fn json_number(mantissa: num_bigint::BigInt, exponent: num_bigint::BigInt) -> Obj {
        Obj::ctor(2, [Obj::ctor(0, [Obj::<Int>::of_int(mantissa).erase(), Obj::<Nat>::of_big(exponent).erase()], 0)], 0)
    }

    fn json_bool(value: bool) -> Obj {
        let mut node = Obj::ctor::<0>(1, [], 1);
        node.set_scalar_field(0, 0, u8::from(value));
        node
    }

    fn json_string(text: &str) -> Obj {
        Obj::ctor(3, [Obj::string(text)], 0)
    }

    fn text(o: Obj) -> String {
        o.borrow().downcast::<Str>().unwrap().as_str().to_owned()
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the Lean core images of leap/lean-meta/lean-toolchain"]
    fn json_printer_matches_lean_ir_and_continuations() {
        let load = |register: fn(&mut Rt<super::super::tests::NoHost>)| {
            let search = std::env::var("LEAP_LEAN_PATH").unwrap().split(':').map(Into::into).collect();
            let root = Obj::<Name>::of_str("Lean.Data.Json.Printer").persist();
            crate::load::load(super::super::tests::NoHost, crate::images::Images::imported(search, &[root], &mut |_| None).unwrap(), &[], register).unwrap()
        };
        // Stock's IR, and the runtime with the native printer.
        let (mut rt, _images) = load(|_| {});
        let (mut native_rt, _native_images) = load(register);
        let go_name = "_private.Lean.Data.Json.Printer.0.Lean.Json.compress.go";
        let go_of = |rt: &Rt<_>| rt.fns.iter().position(|f| f.name().to_string() == go_name).unwrap() as u32;
        let (reference, go) = (rt.find_str("Lean.Json.compress").unwrap(), go_of(&rt));
        let (public, native_go) = (native_rt.find_str("Lean.Json.compress").unwrap(), go_of(&native_rt));
        assert_eq!(rt.fns[go as usize].head.as_ref().unwrap().params.len(), 2);
        assert!(native_rt.fns[native_go as usize].kind.is_prim());
        let mut check = |value: Obj| {
            let native = native_rt.call_values(public, vec![Value::Obj(value.clone())]).unwrap();
            let stock = rt.call_values(reference, vec![Value::Obj(value)]).unwrap();
            assert_eq!(text(native), text(stock));
        };
        for value in [Obj::scalar(0), json_bool(false), json_bool(true), Obj::ctor(4, [Obj::array(std::iter::empty())], 0), Obj::ctor(5, [Obj::scalar(1)], 0)] {
            check(value);
        }
        for mantissa in [-1234567890i64, -1000, -1, 0, 1, 100, 1234567890] {
            for exponent in [0, 1, 2, 3, 9, 10, 11, 30, 1000] { check(json_number(mantissa.into(), exponent.into())); }
            check(json_number(mantissa.into(), num_bigint::BigInt::from(1) << 100));
        }
        for text in ["", "plain ascii", "α😀", "\"\\\n\r\t\u{8}\u{c}", "\0\u{1f}\u{7f}\u{85}\u{2028}\u{2029}"] {
            check(json_string(text));
        }
        let mut nested = json_string("leaf");
        for _ in 0..300 { nested = Obj::ctor(4, [Obj::array(std::iter::once(nested))], 0); }
        check(nested);
        for negative in [false, true] {
            let mut mantissa = num_bigint::BigInt::from(1) << 200usize;
            if negative { mantissa = -mantissa; }
            for exponent in [0, 10, 70, 1000] { check(json_number(mantissa.clone(), exponent.into())); }
        }
        drop(check);
        for n in 0..12 {
            let mut tree = Obj::scalar(1);
            for i in 0..n {
                tree = Obj::ctor(0, [Obj::scalar(i + 1), Obj::string(&format!("key{i:02}")), json_string("value\tα"), tree, Obj::scalar(1)], 0);
            }
            // Left chains require descending keys in the parent.
            let value = Obj::ctor(5, [tree], 0);
            let q = Obj::ctor(0, [
                Obj::array([Obj::scalar(2), Obj::scalar(1)].into_iter()),
                Obj::array(std::iter::once(value)),
                Obj::array(std::iter::empty()),
            ], 0);
            let args = |q: &Obj| vec![Value::Obj(Obj::string("prefix[")), Value::Obj(q.clone())];
            let native = native_rt.call_values(native_go, args(&q)).unwrap();
            let stock = rt.call_values(go, args(&q)).unwrap();
            assert_eq!(text(native), text(stock));
        }
        let value = Obj::ctor(4, [Obj::array([json_bool(false), json_bool(true), Obj::scalar(0), json_string("\\α\t")].into_iter())], 0);
        // Running the wrapper's IR reaches the native continuation even when callers inline the wrapper.
        let public = native_rt.typed_fn::<(Obj,), Obj>(public);
        let result = native_rt.call_fn_ir(public, (value,)).unwrap();
        assert_eq!(text(result), "[false,true,null,\"\\\\α\\u0009\"]");
    }
}
