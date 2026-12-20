//! Whitespace in `#guard_msgs` comparisons and in the editor's replacement doc comment
//! (`Lean.Elab.Tactic.GuardMsgs` in `Lean/Elab/GuardMsgs.lean`).
#![forbid(unsafe_code)]

use super::MetaHost;
use crate::core::Core;
use crate::parse::chars::is_whitespace;
use lean_rt::interp::Rt;
use lean_rt::obj::Obj;
use lean_rt::view::Str;

#[derive(Clone, Copy)]
enum Change {
    Reveal,
    Remove,
    Normalize,
    Collapse,
}

/// A trailing marker escapes itself. Read or write exactly one marker at each LF,
/// preserving spaces, tabs and any other markers before it.
fn change(text: &str, how: Change) -> String {
    let mut out = String::with_capacity(text.len());
    let mut gap = false;
    for c in text.chars() {
        crate::units::unit(crate::units::Path::GuardChar);
        match how {
            Change::Reveal if c == '\n' && out.ends_with([' ', '\t', '⏎']) => out.push('⏎'),
            Change::Remove if c == '\n' && out.ends_with('⏎') => { out.pop(); }
            Change::Normalize if c == '\n' => {
                out.push(' ');
                continue;
            }
            Change::Collapse => {
                if is_whitespace(c) {
                    gap = !out.is_empty();
                    continue;
                }
                if gap {
                    out.push(' ');
                    gap = false;
                }
            }
            _ => {}
        }
        out.push(c);
    }
    out
}

lean_rt::prim! {
    fn reveal[C: Core](_rt: MetaHost<C>) for lean_rt::overrides::GuardReveal => (s) -> Obj<Str> {
        Ok(Obj::string_of(&change(s.borrow().as_str(), Change::Reveal)))
    }
}

lean_rt::prim! {
    fn remove[C: Core](_rt: MetaHost<C>) for lean_rt::overrides::GuardRemove => (s) -> Obj<Str> {
        Ok(Obj::string_of(&change(s.borrow().as_str(), Change::Remove)))
    }
}

lean_rt::prim! {
    fn whitespace[C: Core](_rt: MetaHost<C>) for lean_rt::overrides::GuardWhitespace => (mode, s) -> Obj<Str> {
        // WhitespaceMode.exact, normalized, lax.
        match mode {
            0 => Ok(s),
            1 => Ok(Obj::string_of(&change(s.borrow().as_str(), Change::Normalize))),
            _ => Ok(Obj::string_of(&change(s.borrow().as_str(), Change::Collapse))),
        }
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(reveal::<C>());
    rt.over_sig(remove::<C>());
    rt.over_sig(whitespace::<C>());
}

#[cfg(test)]
pub(crate) fn guard_char_case(n: u32) -> Box<dyn FnOnce()> {
    let text = "hello \tworld\nexample.⏎\n  αβ🍃  \n\n".repeat(n as usize);
    Box::new(move || {
        for how in [Change::Reveal, Change::Remove, Change::Normalize, Change::Collapse] {
            std::hint::black_box(change(&text, how));
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::units::{Path, by_path};

    #[test]
    fn guard_whitespace_visits_input_characters_once() {
        for n in [0, 1, 257, 16_384] {
            let input = "⏎⏎\n \n\t\n\r\nα 🦀\u{b}\u{a0}".repeat(n);
            for how in [Change::Reveal, Change::Remove, Change::Normalize, Change::Collapse] {
                let start = by_path()[Path::GuardChar as usize];
                let s = change(&input, how);
                assert_eq!(by_path()[Path::GuardChar as usize] - start, input.chars().count() as u64);
                if matches!(how, Change::Reveal) {
                    assert_eq!(change(&s, Change::Remove), input);
                }
            }
        }
        assert_eq!(change(" a\u{b}\t\r\n\u{a0}\u{c}  ", Change::Collapse), "a\u{b} \u{a0}\u{c}");
        assert_eq!(change(" ⏎⏎\n⏎", Change::Remove), " ⏎\n⏎");
        assert_eq!(change("x\r\n\n", Change::Normalize), "x\r  ");
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn guard_whitespace_matches_lean() {
        use lean_rt::overrides::{GuardRemove, GuardReveal, GuardWhitespace};
        use lean_rt::typed::Fun;
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let rt = &mut layer.rt;
            let reveal = rt.ir_fn::<GuardReveal>().unwrap();
            let remove = rt.ir_fn::<GuardRemove>().unwrap();
            let apply = rt.ir_fn::<GuardWhitespace>().unwrap();
            let id = super::super::fun(rt, "Lean.Elab.Tactic.GuardMsgs.revealTrailingWhitespace");
            let show: Fun<(Obj<Str>,), Obj<Str>> = rt.typed_fn(id);
            let id = super::super::fun(rt, "Lean.Elab.Tactic.GuardMsgs.removeTrailingWhitespaceMarker");
            let hide: Fun<(Obj<Str>,), Obj<Str>> = rt.typed_fn(id);
            let id = super::super::fun(rt, "Lean.Elab.Tactic.GuardMsgs.WhitespaceMode.apply");
            let normalize: Fun<(u8, Obj<Str>), Obj<Str>> = rt.typed_fn(id);
            let pieces = ["", " ", "\t", "\r", "\n", "⏎", "a", "\0", "\u{b}", "\u{a0}", "α🍃"];
            for first in pieces {
                for second in pieces {
                    for third in pieces {
                        let s = [first, second, third].concat();
                        let args = || (Obj::string_of(&s),);
                        let a = rt.call_ir_sig(reveal, args()).unwrap();
                        let b = rt.call_fn(show, args()).unwrap();
                        assert_eq!(a.borrow().as_str(), b.borrow().as_str(), "reveal {s:?}");
                        let a = rt.call_ir_sig(remove, args()).unwrap();
                        let b = rt.call_fn(hide, args()).unwrap();
                        assert_eq!(a.borrow().as_str(), b.borrow().as_str(), "remove {s:?}");
                        for mode in 0..=2 {
                            let args = || (mode, Obj::string_of(&s));
                            let a = rt.call_ir_sig(apply, args()).unwrap();
                            let start = by_path()[Path::GuardChar as usize];
                            let b = rt.call_fn(normalize, args()).unwrap();
                            assert_eq!(a.borrow().as_str(), b.borrow().as_str(), "mode {mode}, {s:?}");
                            let expected = if mode == 0 { 0 } else { s.chars().count() as u64 };
                            assert_eq!(by_path()[Path::GuardChar as usize] - start, expected);
                        }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }
}
