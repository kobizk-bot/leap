//! Lean's `Std.Format`: documents of text, line breaks, nesting and flattening groups, and their layout at a given
//! width (`Format.pretty`, Wadler's "A Prettier Printer" as Lean implements it). Widths count characters.
use std::rc::Rc;

/// How a group puts in line breaks when it does not fit (`Format.FlattenBehavior`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flatten {
    /// Every `line` of the group breaks, or none does.
    AllOrNone,
    /// As few `line`s as possible break.
    Fill,
}

#[derive(Clone, Debug)]
pub enum Format {
    Nil,
    Line,
    /// Pad to the current indentation, or break when already past it; `true` pads even in a flattened group.
    Align(bool),
    Text(Rc<str>),
    Nest(i64, Rc<Format>),
    Append(Rc<Format>, Rc<Format>),
    Group(Rc<Format>, Flatten),
    Tag(u64, Rc<Format>),
}

/// The default width, 120 columns (`Format.defWidth`).
pub const DEF_WIDTH: usize = 120;
/// The default indentation, 2 (`Format.defIndent`).
pub const DEF_INDENT: i64 = 2;

impl Format {
    pub fn text(s: &str) -> Format {
        Format::Text(s.into())
    }
    pub fn nest(n: i64, f: Format) -> Format {
        Format::Nest(n, Rc::new(f))
    }
    pub fn group(f: Format) -> Format {
        Format::Group(Rc::new(f), Flatten::AllOrNone)
    }
    pub fn fill(f: Format) -> Format {
        Format::Group(Rc::new(f), Flatten::Fill)
    }
    pub fn tag(t: u64, f: Format) -> Format {
        Format::Tag(t, Rc::new(f))
    }
    pub fn append(self, o: Format) -> Format {
        Format::Append(Rc::new(self), Rc::new(o))
    }
    /// `join`: the formats one after the other.
    pub fn join(xs: impl IntoIterator<Item = Format>) -> Format {
        xs.into_iter().fold(Format::text(""), Format::append)
    }
    /// `joinSep`.
    pub fn join_sep(xs: Vec<Format>, sep: Format) -> Format {
        let mut it = xs.into_iter();
        let Some(first) = it.next() else { return Format::Nil };
        it.fold(first, |acc, x| acc.append(sep.clone()).append(x))
    }
    /// `bracket l f r`: `group (nest l.length (l ++ f ++ r))`.
    pub fn bracket(l: &str, f: Format, r: &str) -> Format {
        Format::group(Format::nest(l.chars().count() as i64, Format::text(l).append(f).append(Format::text(r))))
    }
    /// `paren`.
    pub fn paren(f: Format) -> Format {
        Format::bracket("(", f, ")")
    }
    /// `sbracket`.
    pub fn sbracket(f: Format) -> Format {
        Format::bracket("[", f, "]")
    }
    /// `bracketFill`.
    pub fn bracket_fill(l: &str, f: Format, r: &str) -> Format {
        Format::fill(Format::nest(l.chars().count() as i64, Format::text(l).append(f).append(Format::text(r))))
    }
    /// `nestD`.
    pub fn nest_d(f: Format) -> Format {
        Format::nest(DEF_INDENT, f)
    }
    /// `indentD`: a line and then `f`, nested by the default indentation.
    pub fn indent_d(f: Format) -> Format {
        Format::nest_d(Format::Line.append(f))
    }
    /// `isEmpty`: renders to no characters.
    pub fn is_empty(&self) -> bool {
        match self {
            Format::Nil | Format::Align(_) => true,
            Format::Line => false,
            Format::Text(s) => s.is_empty(),
            Format::Nest(_, f) | Format::Group(f, _) | Format::Tag(_, f) => f.is_empty(),
            Format::Append(a, b) => a.is_empty() && b.is_empty(),
        }
    }
    pub fn is_nil(&self) -> bool {
        matches!(self, Format::Nil)
    }

    /// `pretty`: the layout at `width`, wrapped lines indented by `indent`, the first line starting at `column`.
    pub fn pretty(&self, width: usize, indent: usize, column: usize) -> String {
        pretty(self, width, indent, column).expect("native format offsets fit the renderer")
    }
}

impl std::fmt::Display for Format {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.pretty(DEF_WIDTH, 0, 0))
    }
}

impl From<&str> for Format {
    fn from(s: &str) -> Format {
        Format::text(s)
    }
}

/// A borrowed node of a native document or a Lean `Std.Format`. The string renderer
/// ignores tag payloads. Its work list can also hold the tail of a multiline string.
#[derive(Clone, Copy)]
pub(crate) enum Piece<'a, D> {
    Nil,
    Line,
    Align(bool),
    Text(&'a str),
    Nest(i64, D),
    Append(D, D),
    Group(D, Flatten),
    Tag(D),
}

pub(crate) trait Document<'a>: Copy {
    /// A nest outside the machine representation needs Lean's arbitrary-precision layout.
    fn piece(self) -> Option<Piece<'a, Self>>;
}

impl<'a> Document<'a> for &'a Format {
    fn piece(self) -> Option<Piece<'a, Self>> {
        Some(match self {
            Format::Nil => Piece::Nil,
            Format::Line => Piece::Line,
            Format::Align(force) => Piece::Align(*force),
            Format::Text(s) => Piece::Text(s),
            Format::Nest(n, f) => Piece::Nest(*n, f),
            Format::Append(a, b) => Piece::Append(a, b),
            Format::Group(f, flb) => Piece::Group(f, *flb),
            Format::Tag(_, f) => Piece::Tag(f),
        })
    }
}

struct Item<'a, D> {
    f: Piece<'a, D>,
    indent: i128,
}

/// `FlattenAllowability`. A hard line break can change a group's decision, but
/// the outer document stays unflattened.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Fla {
    Allow(bool),
    Disallow,
}

/// Work groups share one stack of items, next item last. Each group starts at
/// `base` and ends at the next group's base, or at the end of the stack.
#[derive(Clone, Copy)]
struct Group {
    base: usize,
    fla: Fla,
    flb: Flatten,
}

struct Layout<'a, D> {
    items: Vec<Item<'a, D>>,
    groups: Vec<Group>,
    /// Pending right children in `spaceUptoLine`, with their flatten and align arguments.
    pending: Vec<(D, bool, i128)>,
    out: String,
    column: i128,
}

impl<'a, D: Document<'a>> Layout<'a, D> {
    /// `pushGroup` measures the innermost group and then its continuation up to
    /// the first break. A hard break in flattened text prevents flattening only
    /// when it is in the group being measured. A fill group measures one item.
    fn fits(&mut self, width: i128) -> Option<bool> {
        let mut left = (width - self.column).max(0);
        let mut end = self.items.len();
        self.pending.clear();
        for (index, g) in self.groups.iter().rev().enumerate() {
            let flatten = if index == 0 { g.flb == Flatten::AllOrNone } else { g.fla == Fla::Allow(true) };
            for item in self.items[g.base..end].iter().rev() {
                let mut f = item.f;
                let mut flat = flatten;
                let mut m = left + self.column - item.indent;
                loop {
                    match f {
                        Piece::Nil => {}
                        Piece::Line if flat => left -= 1,
                        Piece::Line => return Some(true),
                        Piece::Align(force) => {
                            if !flat || force {
                                if left >= m { return Some(true); }
                                left -= m - left;
                            }
                        }
                        Piece::Text(s) => match s.split_once('\n') {
                            Some((before, _)) => return Some((index != 0 || !flat) && before.chars().count() as i128 <= left),
                            None => left -= s.chars().count() as i128,
                        },
                        Piece::Append(a, b) => {
                            self.pending.push((b, flat, m));
                            f = a.piece()?;
                            continue;
                        }
                        Piece::Nest(n, inner) => {
                            m -= i128::from(n);
                            f = inner.piece()?;
                            continue;
                        }
                        Piece::Group(inner, _) | Piece::Tag(inner) => {
                            flat |= matches!(f, Piece::Group(..));
                            f = inner.piece()?;
                            continue;
                        }
                    }
                    if left < 0 { return Some(false); }
                    let Some((right, flatten, align)) = self.pending.pop() else { break };
                    f = right.piece()?;
                    flat = flatten;
                    m = align;
                }
            }
            end = g.base;
        }
        Some(true)
    }

    fn set_flatten(&mut self, width: i128) -> Option<()> {
        let fits = self.fits(width)?;
        self.groups.last_mut().unwrap().fla = Fla::Allow(fits);
        Some(())
    }

    fn push(&mut self, s: &str) {
        self.out.push_str(s);
        self.column += s.chars().count() as i128;
    }

    fn newline(&mut self, indent: i128) -> Option<()> {
        self.out.push('\n');
        self.column = 0;
        self.pad(indent.max(0))
    }

    fn pad(&mut self, indent: i128) -> Option<()> {
        let n = usize::try_from(indent - self.column).ok()?;
        self.out.extend(std::iter::repeat_n(' ', n));
        self.column = indent;
        Some(())
    }

    /// `be` with the string renderer's `MonadPrettyFormat` instance.
    fn render(mut self, width: i128) -> Option<String> {
        while let Some(&g) = self.groups.last() {
            if self.items.len() == g.base {
                self.groups.pop();
                continue;
            }
            let Item { f, indent } = self.items.pop().unwrap();
            let flat = g.fla == Fla::Allow(true);
            match f {
                Piece::Nil => {}
                Piece::Tag(inner) => self.items.push(Item { f: inner.piece()?, indent }),
                Piece::Append(a, b) => {
                    self.items.push(Item { f: b.piece()?, indent });
                    self.items.push(Item { f: a.piece()?, indent });
                }
                Piece::Nest(n, inner) => self.items.push(Item { f: inner.piece()?, indent: indent + i128::from(n) }),
                Piece::Text(s) => match s.split_once('\n') {
                    None => self.push(s),
                    Some((before, rest)) => {
                        self.push(before);
                        self.newline(indent)?;
                        self.items.push(Item { f: Piece::Text(rest), indent });
                        if g.fla != Fla::Disallow { self.set_flatten(width)?; }
                    }
                },
                Piece::Line => match g.flb {
                    Flatten::AllOrNone if flat => self.push(" "),
                    Flatten::AllOrNone => self.newline(indent)?,
                    Flatten::Fill => {
                        if flat && self.fits((width - 1).max(0))? {
                            self.push(" ");
                        } else {
                            self.newline(indent)?;
                            self.set_flatten(width)?;
                        }
                    }
                },
                Piece::Align(force) => {
                    if !flat || force {
                        if self.column < indent { self.pad(indent)?; } else { self.newline(indent)?; }
                    }
                }
                Piece::Group(inner, flb) => {
                    let base = self.items.len();
                    self.items.push(Item { f: inner.piece()?, indent });
                    if !flat {
                        self.groups.push(Group { base, fla: Fla::Allow(false), flb });
                        self.set_flatten(width)?;
                    }
                }
            }
        }
        Some(self.out)
    }
}

/// Widths and columns are natural numbers, but nested indentation and differences
/// are signed. Keep the sum of machine-sized offsets in a wider signed type.
pub(crate) fn pretty<'a, D: Document<'a>>(f: D, width: usize, indent: usize, column: usize) -> Option<String> {
    Layout {
        items: vec![Item { f: f.piece()?, indent: indent as i128 }],
        groups: vec![Group { base: 0, fla: Fla::Disallow, flb: Flatten::AllOrNone }],
        pending: Vec::new(),
        out: String::new(),
        column: column as i128,
    }.render(width as i128)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_measures_and_renders_a_deep_append_spine() {
        let n = 32_768;
        let x = Rc::new(Format::text("λ"));
        let mut spine = vec![Rc::new(Format::Line)];
        for _ in 0..n {
            spine.push(Rc::new(Format::Append(spine.last().unwrap().clone(), x.clone())));
        }
        let doc = Format::Group(spine.last().unwrap().clone(), Flatten::AllOrNone);
        let flat = doc.pretty(n + 1, 0, 0);
        let broken = doc.pretty(n, 0, 0);
        // Keep the drop of the test input off the call stack too.
        drop(doc);
        while spine.pop().is_some() {}
        let suffix = "λ".repeat(n);
        assert_eq!(flat, format!(" {suffix}"));
        assert_eq!(broken, format!("\n{suffix}"));
    }

    #[test]
    fn layout_measures_the_continuation_up_to_its_first_break() {
        let pair = Format::text("α").append(Format::Line).append(Format::text("β"));
        let doc = Format::group(pair.clone()).append(Format::text("γ\nδ"));
        assert_eq!(doc.pretty(4, 0, 0), "α βγ\nδ");
        assert_eq!(doc.pretty(3, 0, 0), "α\nβγ\nδ");
        let body = Format::text("x\n").append(pair);
        assert_eq!(Format::group(body).pretty(3, 0, 0), "x\nα β");
        let fill = Format::fill(Format::join_sep(vec![Format::text("α"); 5], Format::Line));
        assert_eq!(fill.pretty(3, 0, 0), "α α\nα α\nα");
    }
}
