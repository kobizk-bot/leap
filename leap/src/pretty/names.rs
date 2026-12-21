//! Names as the pretty printer writes them: Lean's `Name.toStringWithToken` and `Name.simpMacroScopes`.
#![forbid(unsafe_code)]
use crate::name::{Name, Names, Part};
use crate::parse::chars::{is_id_first, is_id_rest};
use smallvec::SmallVec;
use std::fmt::{Display, Write as _};

/// A borrowed name, from the last component back to the root. Lean numbers can exceed a machine word.
pub(crate) type Components<'a, N> = SmallVec<[Component<'a, N>; 8]>;

pub(crate) enum Component<'a, N> {
    Str(&'a str),
    Num(N),
}

fn components(names: &Names, mut n: Name) -> Components<'_, u64> {
    let mut parts = Components::new();
    while !n.is_anon() {
        parts.push(match names.part(n) {
            Part::Str(s) => Component::Str(names.sym_str(s)),
            Part::Num(k) => Component::Num(k),
        });
        n = names.prefix(n);
    }
    parts
}

/// `Name.toStringWithToken` leaves inaccessible names, macro scopes and pseudo-syntax unescaped.
pub(crate) fn render<N: Display>(parts: &[Component<'_, N>], escape: bool, is_token: impl Fn(&str) -> bool) -> String {
    use Component::*;
    let verbatim = || {
        let last = parts.iter().find_map(|part| match part {
            Str(s) => Some(*s),
            Num(_) => None,
        });
        last.is_some_and(|s| matches!(s, "_hyg" | "_inaccessible") || s.contains('✝'))
            || matches!(parts, [Str("_")])
            || matches!(parts.last(), Some(Str(s)) if s.starts_with(['#', '?']))
    };
    render_parts(parts, escape && !verbatim(), is_token)
}

/// `Name.toStringWithSep "."`. A number turns off token checks for its entire prefix.
fn render_parts<N: Display>(parts: &[Component<'_, N>], escape: bool, is_token: impl Fn(&str) -> bool) -> String {
    use Component::*;
    if parts.is_empty() {
        return "[anonymous]".into();
    }
    let tokens = parts.iter().position(|p| matches!(p, Num(_))).unwrap_or(parts.len());
    let bytes = parts.iter().map(|p| match p { Str(s) => s.len(), Num(_) => 1 }).sum::<usize>();
    let mut out = String::with_capacity(bytes + parts.len() - 1);
    for (i, part) in parts.iter().enumerate().rev() {
        let root = i + 1 == parts.len();
        if !root {
            out.push('.');
        }
        match part {
            Num(n) => write!(out, "{n}").unwrap(),
            Str(s) => {
                let mut chars = s.chars();
                let quote = escape && !(chars.next().is_some_and(is_id_first) && chars.all(is_id_rest)) && !s.contains('»');
                let start = out.len();
                if quote {
                    out.push('«');
                    out.push_str(s);
                    out.push('»');
                } else {
                    out.push_str(s);
                }
                // Lean checks the raw root, then the whole escaped name at each subsequent component.
                if escape && i < tokens && is_token(if root { s } else { &out }) && !quote && !s.contains('»') {
                    out.truncate(start);
                    out.push('«');
                    out.push_str(s);
                    out.push('»');
                }
            }
        }
    }
    out
}

pub fn to_string_with_token(names: &Names, n: Name, is_token: &dyn Fn(&str) -> bool) -> String {
    render(&components(names, n), true, is_token)
}

/// `Name.toString`: escaped, with no token check.
pub fn to_string(names: &Names, n: Name) -> String {
    render(&components(names, n), true, |_| false)
}

/// `Name.toStringWithSep "." true`: escape each component even in names with macro scopes.
pub fn to_string_escaped(names: &Names, n: Name) -> String {
    render_parts(&components(names, n), true, |_| false)
}

/// `Name.simpMacroScopes` removes the scope suffix but keeps the trailing numbers.
pub fn simp_macro_scopes(names: &mut Names, n: Name) -> Name {
    let mut nums = SmallVec::<[u64; 4]>::new();
    let mut m = n;
    while let Some(Part::Num(k)) = (!m.is_anon()).then(|| names.part(m)) {
        nums.push(k);
        m = names.prefix(m);
    }
    if names.last_str(m) != Some("_hyg") {
        return n;
    }
    while !m.is_anon() {
        let marker = names.last_str(m) == Some("_@");
        m = names.prefix(m);
        if marker {
            break;
        }
    }
    for k in nums.into_iter().rev() {
        m = names.num(m, k);
    }
    m
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn name_tokens_are_checked_after_the_last_numeral() {
        let mut names = Names::new();
        let n = names.of("let.in");
        let token = |s: &str| matches!(s, "let" | "«let».in" | "let.in.5.do" | "let.in.5.«do».x");
        assert_eq!(to_string_with_token(&names, n, &token), "«let».«in»");
        let n = names.num(n, 5);
        let n = names.str(n, "do");
        let n = names.str(n, "x");
        assert_eq!(to_string_with_token(&names, n, &token), "let.in.5.«do».«x»");
        let bad = names.str(Name::ANON, "a.b");
        let bad = names.str(bad, "»");
        let bad = names.str(bad, "");
        assert_eq!(to_string_with_token(&names, bad, &|_| true), "«a.b».».«»");
    }

    #[test]
    fn names_distinguish_macro_scopes_from_ordinary_components() {
        let mut names = Names::new();
        let n = names.of("x._@.user");
        assert_eq!(to_string(&names, n), "x.«_@».user");
        assert_eq!(simp_macro_scopes(&mut names, n), n);
        let m = names.of("x._@.user._@.ctx._hyg");
        let m = names.num(m, 1);
        let m = names.num(m, 2);
        assert_eq!(to_string(&names, m), "x._@.user._@.ctx._hyg.1.2");
        assert_eq!(to_string_escaped(&names, m), "x.«_@».user.«_@».ctx._hyg.1.2");
        let n = names.num(n, 1);
        let n = names.num(n, 2);
        assert_eq!(simp_macro_scopes(&mut names, m), n);
        let alone = names.of("a b._hyg");
        assert_eq!(to_string(&names, alone), "a b._hyg");
        assert_eq!(simp_macro_scopes(&mut names, alone), Name::ANON);
        let m = names.str(m, "a b");
        assert_eq!(simp_macro_scopes(&mut names, m), m);
        assert_eq!(to_string(&names, m), "x.«_@».user.«_@».ctx._hyg.1.2.«a b»");
    }

    #[test]
    fn long_name_renders_iteratively() {
        let mut names = Names::new();
        let n = (0..16384).fold(Name::ANON, |p, _| names.str(p, "α₁"));
        assert_eq!(to_string(&names, n), "α₁.".repeat(16383) + "α₁");
    }
}
