/// Read `input` on a separate thread and pass its lines to `consume` in
/// order, each with its number. `consume` gets the input from the start of
/// a line to the end of its block and returns the length of the line. Stops
/// at the first error, from reading or from `consume`.
pub(crate) fn lines(
    input: impl Read + Send,
    mut consume: impl FnMut(u64, &[u8]) -> Result<usize>,
) -> Result<()> {
    let mut line_no = 0;
    blocks(input, |bytes| {
        let mut start = 0;
        loop {
            line_no += 1;
            start += consume(line_no, &bytes[start..])?;
            if start >= bytes.len() {
                break;
            }
            start += 1;
        }
        Ok(())
    })
}

mod tests {
    use super::*;

    #[test]
    fn naturals_read_as_decimal() {
        for text in ["0", "7", "10", "1234567", "12345678", "123456789", "1234567890", "999999999999999", "1000000000000000", "18446744073709551615", "9999999999999999999"] {
            for tail in ["", "}", ",\"fn\":12345678}", "]}"] {
                let line = format!("{text}{tail}");
                let mut c = Exact::new(line.as_bytes());
                let expected = text.parse::<u64>().ok().filter(|_| text.len() <= 19);
                assert_eq!(c.natural(), expected, "{line}");
                if expected.is_some() {
                    assert_eq!(line.len() - c.remaining().len(), text.len());
                }
            }
        }
        for text in ["", "01", "00", "01234567", "012345678", "x1", "20000000000000000000"] {
            assert_eq!(Exact::new(format!("{text}}}").as_bytes()).natural(), None, "{text}");
        }
    }

    /// A reader returning at most `sizes[k % sizes.len()]` bytes on its `k`th read.
    struct ShortReads<'a> {
        data: &'a [u8],
        sizes: &'a [usize],
        reads: usize,
    }

    impl Read for ShortReads<'_> {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            let n = self.sizes[self.reads % self.sizes.len()]
                .min(buf.len())
                .min(self.data.len());
            buf[..n].copy_from_slice(&self.data[..n]);
            self.data = &self.data[n..];
            self.reads += 1;
            Ok(n)
        }
    }

    /// The input's lines as (number, start, length): separated by newlines, numbered from 1, the
    /// last one ending at the end of the input or at a final newline.
    fn expected(input: &[u8]) -> Vec<(u64, usize, usize)> {
        let mut lines = Vec::new();
        let mut start = 0;
        while start < input.len() {
            let len = memchr::memchr(b'\n', &input[start..]).unwrap_or(input.len() - start);
            lines.push((lines.len() as u64 + 1, start, len));
            start += len + 1;
        }
        lines
    }

    /// The lines `lines` hands over for `input` read through `reader`, checking that each gets
    /// the input from the start of its line up to a newline at or after its end, or to the end
    /// of the input. The input up to the end of a block is compared once per block.
    fn received(input: &[u8], reader: impl Read + Send) -> Vec<(u64, usize, usize)> {
        let mut lines_seen = Vec::new();
        let (mut at, mut block_end) = (0, 0);
        lines(reader, |line_no, rest| {
            let end = at + rest.len();
            assert!(
                matches!(input.get(end), None | Some(b'\n')),
                "line {line_no} gets a block that does not end at a line end"
            );
            if end != block_end {
                assert_eq!(&input[at..end], rest, "line {line_no} does not get its input");
                block_end = end;
            }
            let len = memchr::memchr(b'\n', rest).unwrap_or(rest.len());
            assert_eq!(&input[at..at + len], &rest[..len], "line {line_no} does not get its input");
            lines_seen.push((line_no, at, len));
            at += len + 1;
            Ok(len)
        })
        .unwrap();
        lines_seen
    }

    /// Lines of the given lengths, separated by newlines.
    fn input_of(lengths: &[usize], final_newline: bool) -> Vec<u8> {
        let mut input = Vec::new();
        for (i, &len) in lengths.iter().enumerate() {
            input.extend(std::iter::repeat_n(b'a' + (i % 26) as u8, len));
            if final_newline || i + 1 < lengths.len() {
                input.push(b'\n');
            }
        }
        input
    }

    /// Check `lines` on `input`, read whole and in short reads of each of `sizes` in turn.
    fn check_lines(input: &[u8], sizes: &[usize]) {
        let lines = expected(input);
        assert_eq!(received(input, input), lines);
        let reader = ShortReads { data: input, sizes, reads: 0 };
        assert_eq!(received(input, reader), lines);
    }

    const SIZES: [usize; 7] = [1, 2, 3, 4093, 1 << 16, BLOCK_BYTES - 1, BLOCK_BYTES + 5];

    #[test]
    fn lines_straddling_block_boundaries_arrive_once_in_order() {
        let mut lengths = Vec::new();
        let (mut total, mut state) = (0, 0x9e37_79b9_7f4a_7c15u64);
        while total < 3 * BLOCK_BYTES + 1000 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let len = (state % 3000) as usize;
            lengths.push(len);
            total += len + 1;
        }
        check_lines(&input_of(&lengths, true), &SIZES);
        check_lines(&input_of(&lengths, false), &SIZES);
        // The first line's newline at either side of the first block's end.
        for first in BLOCK_BYTES - 3..BLOCK_BYTES + 2 {
            for final_newline in [true, false] {
                check_lines(&input_of(&[first, 0, 5, 7], final_newline), &SIZES);
            }
        }
    }

    #[test]
    fn lines_longer_than_a_block_arrive_whole() {
        let lengths = [5, 2 * BLOCK_BYTES + 17, 0, 3, BLOCK_BYTES * 3 / 2, 1];
        check_lines(&input_of(&lengths, true), &SIZES);
        check_lines(&input_of(&lengths, false), &SIZES);
        check_lines(&input_of(&[3 * BLOCK_BYTES], false), &SIZES);
    }

    #[test]
    fn the_final_newline_may_be_missing() {
        for input in [&b"a"[..], b"a\nbc", b"\na", b"a\n\nb"] {
            check_lines(input, &[1]);
        }
        check_lines(&input_of(&[10, BLOCK_BYTES, 3], false), &SIZES);
    }

    #[test]
    fn empty_lines_arrive_as_lines() {
        for input in [&b""[..], b"\n", b"\n\n", b"a\n\n\nb\n\n"] {
            check_lines(input, &[1]);
        }
        check_lines(&vec![b'\n'; BLOCK_BYTES + 10], &[1 << 16, BLOCK_BYTES - 1]);
    }

    #[test]
    fn single_byte_reads_across_a_block_boundary() {
        check_lines(&input_of(&[BLOCK_BYTES - 10, 4, 30, 0, 2], false), &[1]);
    }

    #[test]
    fn reading_stops_at_the_first_error() {
        let input = input_of(&[1; 10], true);
        let mut calls = 0;
        let result = lines(&input[..], |line_no, rest| {
            calls += 1;
            if line_no == 3 {
                return Err("rejected".into());
            }
            Ok(memchr::memchr(b'\n', rest).unwrap_or(rest.len()))
        });
        assert!(result.is_err());
        assert_eq!(calls, 3);
        struct Failing;
        impl Read for Failing {
            fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("unreadable"))
            }
        }
        assert!(lines(Failing, |_, _| Ok(0)).is_err());
    }

    #[test]
    fn exact_natural_handles_boundaries_leading_zeros_and_short_slices() {
        let cases: &[(&[u8], Option<(u64, &[u8])>)] = &[
            (b"0,rest_padding", Some((0, b",rest_padding"))),
            (b"0", Some((0, b""))),
            (b"00,rest_padding", None),
            (b"01,rest_padding", None),
            (b"012345678,pad", None),
            (b"7,rest_padding", Some((7, b",rest_padding"))),
            (b"9999999,rest_pad", Some((9_999_999, b",rest_pad"))),
            (b"10000000,rest_pad", Some((10_000_000, b",rest_pad"))),
            (b"99999999}trailing", Some((99_999_999, b"}trailing"))),
            (b"100000000}trailing", Some((100_000_000, b"}trailing"))),
            (b"107037711}", Some((107_037_711, b"}"))),
            (b"123456789", Some((123_456_789, b""))),
            (b"1234567890,pad", Some((1_234_567_890, b",pad"))),
            (b"9999999999999999999}", Some((9_999_999_999_999_999_999, b"}"))),
            (b"10000000000000000000}", None),
            (b"abc,rest_padding", None),
            (b"", None),
        ];
        for &(input, expected) in cases {
            let mut c = Exact::new(input);
            let got = c.natural().map(|n| (n, c.remaining()));
            assert_eq!(got, expected, "input={:?}", std::str::from_utf8(input));
        }
    }
}
