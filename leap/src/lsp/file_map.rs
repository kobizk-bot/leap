//! UTF-8 <-> LSP UTF-16 position mapping, CRLF normalization, incremental document edits,
//! and first-difference scanning (matching `Lean.FileMap` and `Lean.Server.Utils`).
use crate::lsp::protocol::{Position, Range, TextDocumentContentChangeEvent};

/// Normalize `\r\n` to `\n`, matching `String.crlfToLf` in Lean core.
pub fn crlf_to_lf(text: &str) -> String {
    if !text.contains("\r\n") {
        return text.to_owned();
    }
    text.replace("\r\n", "\n")
}

/// First UTF-8 byte offset (on a valid character boundary) where `a` and `b` differ,
/// or `None` if identical. Matches `String.firstDiffPos`.
pub fn first_diff_pos(a: &str, b: &str) -> Option<usize> {
    let common = a.as_bytes().iter().zip(b.as_bytes()).take_while(|(x, y)| x == y).count();
    if common == a.len() && common == b.len() {
        return None;
    }
    let mut pos = common;
    while pos > 0 && !a.is_char_boundary(pos) {
        pos -= 1;
    }
    Some(pos)
}

#[derive(Clone, Debug)]
pub struct FileMap {
    text: String,
    /// Byte offset of the first byte of each line (`line_starts[0] == 0`).
    line_starts: Vec<usize>,
}

impl FileMap {
    pub fn new(raw: &str) -> Self {
        let text = crlf_to_lf(raw);
        let line_starts = compute_line_starts(&text);
        Self { text, line_starts }
    }

    pub fn text(&self) -> &str {
        &self.text
    }

    #[allow(dead_code)]
    pub fn line_count(&self) -> usize {
        self.line_starts.len()
    }

    pub fn end_position(&self) -> Position {
        self.utf8_to_lsp(self.text.len())
    }

    /// Convert a Lean 1-based `(line, char_column)` position into a 0-based LSP UTF-16 `Position`.
    /// Matches `Lean.FileMap.leanPosToLspPos` (`Lean/Data/Lsp/Utf16.lean`).
    pub fn lean_pos_to_lsp(&self, line: usize, col: usize) -> Position {
        let lsp_line = line.saturating_sub(1);
        let line_start = if lsp_line < self.line_starts.len() {
            self.line_starts[lsp_line]
        } else {
            *self.line_starts.last().unwrap_or(&0)
        };
        let mut utf16: u32 = 0;
        let mut chars = self.text[line_start..].chars();
        for _ in 0..col {
            match chars.next() {
                Some(ch) => utf16 += ch.len_utf16() as u32,
                None => utf16 += 1,
            }
        }
        Position { line: lsp_line as u32, character: utf16 }
    }

    /// Convert a UTF-8 byte offset into a 0-based LSP `(line, utf16_character)` position.
    pub fn utf8_to_lsp(&self, byte_pos: usize) -> Position {
        let mut pos = byte_pos.min(self.text.len());
        while pos > 0 && !self.text.is_char_boundary(pos) {
            pos -= 1;
        }
        let line = match self.line_starts.binary_search(&pos) {
            Ok(i) => i,
            Err(i) => i.saturating_sub(1),
        };
        let start = self.line_starts[line];
        let character: u32 = self.text[start..pos].chars().map(|c| c.len_utf16() as u32).sum();
        Position { line: line as u32, character }
    }

    /// Convert a 0-based LSP `(line, utf16_character)` position into a UTF-8 byte offset.
    pub fn lsp_to_utf8(&self, pos: Position) -> usize {
        let line = pos.line as usize;
        if line >= self.line_starts.len() {
            return self.text.len();
        }
        let line_start = self.line_starts[line];
        let line_end = if line + 1 < self.line_starts.len() {
            // Exclude the trailing '\n' of this line.
            self.line_starts[line + 1].saturating_sub(1)
        } else {
            self.text.len()
        };
        let mut utf16_col: u32 = 0;
        for (rel, ch) in self.text[line_start..line_end].char_indices() {
            if utf16_col >= pos.character {
                return line_start + rel;
            }
            utf16_col += ch.len_utf16() as u32;
        }
        line_end
    }

    pub fn replace_lsp_range(&mut self, range: Range, new_text: &str) {
        let start = self.lsp_to_utf8(range.start);
        let end = self.lsp_to_utf8(range.end).max(start);
        let normalized = crlf_to_lf(new_text);
        self.text.replace_range(start..end, &normalized);
        self.line_starts = compute_line_starts(&self.text);
    }

    pub fn apply_change(&mut self, change: &TextDocumentContentChangeEvent) {
        match change.range {
            Some(range) => self.replace_lsp_range(range, &change.text),
            None => {
                self.text = crlf_to_lf(&change.text);
                self.line_starts = compute_line_starts(&self.text);
            }
        }
    }

    pub fn apply_changes(&mut self, changes: &[TextDocumentContentChangeEvent]) {
        for change in changes {
            self.apply_change(change);
        }
    }
}

fn compute_line_starts(text: &str) -> Vec<usize> {
    let mut starts = vec![0];
    for (idx, byte) in text.bytes().enumerate() {
        if byte == b'\n' {
            starts.push(idx + 1);
        }
    }
    starts
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utf16_ascii_bmp_and_surrogate_roundtrip() {
        // Line 0: "α → ℕ" (UTF-8: 2+1+3+1+3 = 10 bytes; UTF-16: 5 code units)
        // Line 1: "a😀b"  (UTF-8: 1+4+1 = 6 bytes; UTF-16: 1+2+1 = 4 code units)
        let fm = FileMap::new("α → ℕ\r\na😀b");
        assert_eq!(fm.text(), "α → ℕ\na😀b");
        assert_eq!(fm.utf8_to_lsp(0), Position { line: 0, character: 0 });
        // After "α " (3 UTF-8 bytes, 2 UTF-16 units)
        assert_eq!(fm.utf8_to_lsp(3), Position { line: 0, character: 2 });
        assert_eq!(fm.lsp_to_utf8(Position { line: 0, character: 2 }), 3);
        // End of line 0 ("α → ℕ" = 10 bytes, 5 UTF-16 units)
        assert_eq!(fm.utf8_to_lsp(10), Position { line: 0, character: 5 });
        assert_eq!(fm.lsp_to_utf8(Position { line: 0, character: 5 }), 10);
        // Start of line 1 ('a' at byte 11)
        assert_eq!(fm.lsp_to_utf8(Position { line: 1, character: 0 }), 11);
        // After 'a' (byte 12, col 1)
        assert_eq!(fm.lsp_to_utf8(Position { line: 1, character: 1 }), 12);
        // After "a😀" (byte 16, col 3 because 😀 is 2 UTF-16 code units!)
        assert_eq!(fm.utf8_to_lsp(16), Position { line: 1, character: 3 });
        assert_eq!(fm.lsp_to_utf8(Position { line: 1, character: 3 }), 16);
        assert_eq!(fm.end_position(), Position { line: 1, character: 4 });
    }

    #[test]
    fn incremental_edit_and_first_diff_pos() {
        let mut fm = FileMap::new("def α : ℕ := 1\ndef β : ℕ := 2\n");
        let before = fm.text().to_owned();
        // Replace "2" on line 1 (after "def β : ℕ := ", 13 UTF-16 units) with "42"
        fm.apply_change(&TextDocumentContentChangeEvent {
            range: Some(Range {
                start: Position { line: 1, character: 13 },
                end: Position { line: 1, character: 14 },
            }),
            text: "42".into(),
        });
        assert_eq!(fm.text(), "def α : ℕ := 1\ndef β : ℕ := 42\n");
        assert_eq!(first_diff_pos(&before, fm.text()), Some(before.len() - 2));
        assert_eq!(first_diff_pos(fm.text(), fm.text()), None);
    }

    #[test]
    fn first_diff_pos_respects_utf8_char_boundary() {
        // "α" = [0xCE, 0xB1], "β" = [0xCE, 0xB2]: share leading byte 0xCE!
        assert_eq!(first_diff_pos("α", "β"), Some(0));
        assert_eq!(first_diff_pos("xα", "xβ"), Some(1));
    }

    #[test]
    fn lean_pos_to_lsp_handles_bmp_and_surrogates() {
        let fm = FileMap::new("α → ℕ\na😀b");
        assert_eq!(fm.lean_pos_to_lsp(1, 0), Position { line: 0, character: 0 });
        assert_eq!(fm.lean_pos_to_lsp(1, 2), Position { line: 0, character: 2 });
        assert_eq!(fm.lean_pos_to_lsp(2, 1), Position { line: 1, character: 1 });
        // Codepoint index 2 on line 2 ("a😀b") is after '😀', which is UTF-16 column 3.
        assert_eq!(fm.lean_pos_to_lsp(2, 2), Position { line: 1, character: 3 });
        assert_eq!(fm.lean_pos_to_lsp(2, 3), Position { line: 1, character: 4 });
    }
}
