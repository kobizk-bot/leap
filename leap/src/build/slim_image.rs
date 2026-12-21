//! A kernel image as a pack carries it (`kernel.slim`): each section without the prefix it shares with the same section
//! of a base image, the toolchain set's kernel image, which a consumer of the same binary has, and the rest of each
//! section byte-transposed by its records where that compresses better; the bytes outside the sections (the header and
//! the sections' padding) as they are. [`rebuild`] makes the image again over the same base, which its BLAKE3 names, and
//! checks the image's BLAKE3.
//!
//! The file, little-endian: `MAGIC`, the base's and the image's BLAKE3, the image's length, the number of sections,
//! then per section its offset in the image, its length, its record width, its offset in the base, the length of the
//! prefix taken from there and whether the rest is transposed; then the bytes outside the sections in order, then each
//! section's rest in order.

use std::io::Write;
use std::path::Path;

const MAGIC: &[u8; 16] = b"leap-slim-image1";
/// A flat kernel image's envelope (`kernel/src/flat.rs`): its magic, then its version, hash name, fingerprint, length,
/// stamp, declaration count, section count and file length, then a directory of `(id, width, count, offset)` words.
const IMAGE_MAGIC: &[u8; 8] = b"leapbase";
const DIRECTORY: usize = 88;
const SECTION_COUNT: usize = 72;
/// The bytes a section's rest is written out in.
const CHUNK: usize = 1 << 20;

/// A section of an image: its offset, length and record width.
#[derive(Clone, Copy)]
struct Section {
    offset: usize,
    len: usize,
    width: usize,
}

/// The sections of the flat kernel image `image`, in the order of its directory, each inside it after its directory.
fn sections(image: &[u8]) -> Result<Vec<Section>, String> {
    let word = |at: usize| -> Result<u64, String> {
        image.get(at..at + 8).map(|b| u64::from_le_bytes(b.try_into().expect("8 bytes"))).ok_or_else(|| "a truncated header".to_string())
    };
    if image.get(..8) != Some(IMAGE_MAGIC.as_slice()) { return Err("not a flat kernel image".into()); }
    let count = usize::try_from(word(SECTION_COUNT)?).map_err(|_| "a section count out of range".to_string())?;
    let directory_end = count.checked_mul(32).and_then(|n| n.checked_add(DIRECTORY)).ok_or("a section count out of range")?;
    let mut out = Vec::with_capacity(count);
    for k in 0..count {
        let at = DIRECTORY + 32 * k;
        let (width, n, offset) = (word(at + 8)?, word(at + 16)?, word(at + 24)?);
        let len = width.checked_mul(n).ok_or("a section size out of range")?;
        let (offset, len, width) = (usize::try_from(offset), usize::try_from(len), usize::try_from(width));
        let (Ok(offset), Ok(len), Ok(width)) = (offset, len, width) else { return Err("a section out of range".into()) };
        if width == 0 || offset < directory_end || offset.checked_add(len).is_none_or(|end| end > image.len()) {
            return Err(format!("section {}: out of the image", k + 1));
        }
        out.push(Section { offset, len, width });
    }
    let mut sorted = out.clone();
    sorted.sort_by_key(|s| s.offset);
    if sorted.windows(2).any(|w| w[0].offset + w[0].len > w[1].offset) { return Err("overlapping sections".into()); }
    Ok(out)
}

/// The records of `bytes` (of `width` bytes each) byte-transposed: every record's first byte, then every second byte, ...
fn transposed(bytes: &[u8], width: usize) -> Vec<u8> {
    let n = bytes.len() / width;
    let mut out = Vec::with_capacity(bytes.len());
    for j in 0..width {
        out.extend((0..n).map(|r| bytes[r * width + j]));
    }
    out
}

/// The size of `bytes` compressed as a pack's zstd would at a fast level: what decides whether a section's rest is
/// transposed.
fn compressed_size(bytes: &[u8]) -> Result<u64, String> {
    struct Count(u64);
    impl Write for Count {
        fn write(&mut self, b: &[u8]) -> std::io::Result<usize> { self.0 += b.len() as u64; Ok(b.len()) }
        fn flush(&mut self) -> std::io::Result<()> { Ok(()) }
    }
    let mut encoder = zstd::stream::write::Encoder::new(Count(0), 3).map_err(|e| e.to_string())?;
    encoder.window_log(super::dependency_cache::WINDOW_LOG).map_err(|e| e.to_string())?;
    encoder.write_all(bytes).map_err(|e| e.to_string())?;
    Ok(encoder.finish().map_err(|e| e.to_string())?.0)
}

/// Write the slim form of the flat kernel image `image` over the base image `base` to `out`.
pub(crate) fn write(image: &[u8], base: &[u8], out: &mut impl Write) -> Result<(), String> {
    let own = sections(image)?;
    let theirs = sections(base)?;
    if own.len() != theirs.len() { return Err("the image and the toolchain image have different sections".into()); }
    let mut entries = Vec::with_capacity(own.len());
    let mut rests = Vec::with_capacity(own.len());
    for (s, b) in own.iter().zip(&theirs) {
        let (mine, from) = (&image[s.offset..s.offset + s.len], &base[b.offset..b.offset + b.len]);
        let common = mine.iter().zip(from).take_while(|(x, y)| x == y).count();
        let shared = if s.width == b.width { common - common % s.width } else { 0 };
        let rest = &mine[shared..];
        let swap = s.width > 1 && !rest.is_empty() && {
            let t = transposed(rest, s.width);
            let better = compressed_size(&t)? < compressed_size(rest)?;
            if better { rests.push(t); }
            better
        };
        if !swap { rests.push(rest.to_vec()); }
        entries.push([s.offset, s.len, s.width, b.offset, shared, usize::from(swap)]);
    }
    let mut by_offset: Vec<Section> = own.clone();
    by_offset.sort_by_key(|s| s.offset);
    let mut outside = Vec::new();
    let mut at = 0;
    for s in &by_offset {
        outside.extend_from_slice(&image[at..s.offset]);
        at = s.offset + s.len;
    }
    outside.extend_from_slice(&image[at..]);
    let w = |out: &mut dyn Write, b: &[u8]| out.write_all(b).map_err(|e| e.to_string());
    w(out, MAGIC)?;
    w(out, blake3::hash(base).as_bytes())?;
    w(out, blake3::hash(image).as_bytes())?;
    w(out, &(image.len() as u64).to_le_bytes())?;
    w(out, &(entries.len() as u64).to_le_bytes())?;
    for e in &entries {
        for v in e { w(out, &(*v as u64).to_le_bytes())?; }
    }
    w(out, &outside)?;
    for r in &rests { w(out, r)?; }
    Ok(())
}

/// The image whose slim form is `slim` ([`write`]), made over the base image `base`, into `out`: refused when `base` is
/// not the base it was made over or the result is not the image it was made of.
pub(crate) fn rebuild(slim: &[u8], base: &[u8], out: &mut impl Write) -> Result<(), String> {
    let mut at = 0usize;
    let mut take = |n: usize| -> Result<&[u8], String> {
        let b = slim.get(at..at.checked_add(n).ok_or("out of range")?).ok_or("a truncated slim image")?;
        at += n;
        Ok(b)
    };
    if take(MAGIC.len())? != MAGIC { return Err("not a slim kernel image".into()); }
    if take(32)? != blake3::hash(base).as_bytes() { return Err("made over another toolchain image than this binary's".into()); }
    let digest: [u8; 32] = take(32)?.try_into().expect("32 bytes");
    let word = |b: &[u8]| usize::try_from(u64::from_le_bytes(b.try_into().expect("8 bytes"))).map_err(|_| "a size out of range".to_string());
    let len = word(take(8)?)?;
    let count = word(take(8)?)?;
    let mut entries = Vec::with_capacity(count.min(1 << 16));
    for _ in 0..count {
        let mut e = [0usize; 6];
        for v in &mut e { *v = word(take(8)?)?; }
        entries.push(e);
    }
    let covered = entries.iter().try_fold(0usize, |sum, e| sum.checked_add(e[1])).ok_or("a size out of range")?;
    let outside = take(len.checked_sub(covered).ok_or("sections longer than the image")?)?;
    let mut order: Vec<usize> = (0..entries.len()).collect();
    order.sort_by_key(|&k| entries[k][0]);
    let mut rests = Vec::with_capacity(entries.len());
    for e in &entries {
        let [_, size, _, _, shared, _] = *e;
        rests.push(take(size.checked_sub(shared).ok_or("a prefix longer than its section")?)?);
    }
    if at != slim.len() { return Err("trailing bytes".into()); }
    let mut hasher = blake3::Hasher::new();
    let mut put = |b: &[u8]| -> Result<(), String> {
        hasher.update(b);
        out.write_all(b).map_err(|e| e.to_string())
    };
    let (mut written, mut from_outside) = (0usize, 0usize);
    for k in order {
        let [offset, size, width, base_offset, shared, swap] = entries[k];
        let gap = offset.checked_sub(written).ok_or("overlapping sections")?;
        put(outside.get(from_outside..from_outside + gap).ok_or("a truncated slim image")?)?;
        from_outside += gap;
        put(base.get(base_offset..base_offset.checked_add(shared).ok_or("out of range")?).ok_or("a prefix outside the toolchain image")?)?;
        let rest = rests[k];
        match swap {
            0 => put(rest)?,
            1 => {
                if width == 0 || rest.len() % width != 0 { return Err("a transposed section of partial records".into()); }
                let n = rest.len() / width;
                let mut buf = Vec::with_capacity(CHUNK);
                for r in 0..n {
                    buf.extend((0..width).map(|j| rest[j * n + r]));
                    if buf.len() >= CHUNK { put(&buf)?; buf.clear(); }
                }
                put(&buf)?;
            }
            _ => return Err("an unknown section form".into()),
        }
        written = offset + size;
    }
    put(&outside[from_outside..])?;
    if written + outside.len() - from_outside != len { return Err("not the image's length".into()); }
    if hasher.finalize().as_bytes() != &digest { return Err("not the image it was made of".into()); }
    Ok(())
}

/// [`rebuild`] of the file `slim` over the image file `base` into the new file `out`.
pub(crate) fn rebuild_file(slim: &Path, base: &Path, out: &Path) -> Result<(), String> {
    let map = |p: &Path| std::fs::File::open(p).and_then(|f| crate::artifact::map_immutable(&f)).map_err(|e| format!("{}: {e}", p.display()));
    let (slim, base) = (map(slim)?, map(base)?);
    let file = std::fs::File::create_new(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let mut writer = std::io::BufWriter::with_capacity(CHUNK, file);
    rebuild(&slim, &base, &mut writer)?;
    writer.into_inner().map_err(|e| e.to_string())?.sync_all().map_err(|e| format!("{}: {e}", out.display()))
}

/// [`write`] of the image file `image` over the image file `base` into the new file `out`.
pub(crate) fn write_file(image: &Path, base: &Path, out: &Path) -> Result<(), String> {
    let map = |p: &Path| std::fs::File::open(p).and_then(|f| crate::artifact::map_immutable(&f)).map_err(|e| format!("{}: {e}", p.display()));
    let (image, base) = (map(image)?, map(base)?);
    let file = std::fs::File::create_new(out).map_err(|e| format!("{}: {e}", out.display()))?;
    let mut writer = std::io::BufWriter::with_capacity(CHUNK, file);
    write(&image, &base, &mut writer)?;
    writer.into_inner().map_err(|e| e.to_string())?.sync_all().map_err(|e| format!("{}: {e}", out.display()))
}

/// A flat image of `sections` (width, bytes), each 8-aligned after the directory with zero padding.
#[cfg(test)]
pub(crate) fn fixture_image(sections: &[(usize, Vec<u8>)]) -> Vec<u8> {
    let mut out = vec![0u8; DIRECTORY + 32 * sections.len()];
    out[..8].copy_from_slice(IMAGE_MAGIC);
    out[SECTION_COUNT..SECTION_COUNT + 8].copy_from_slice(&(sections.len() as u64).to_le_bytes());
    for (k, (width, bytes)) in sections.iter().enumerate() {
        while out.len() % 8 != 0 { out.push(0); }
        let at = DIRECTORY + 32 * k;
        for (i, v) in [k as u64 + 1, *width as u64, (bytes.len() / width) as u64, out.len() as u64].into_iter().enumerate() {
            out[at + 8 * i..at + 8 * i + 8].copy_from_slice(&v.to_le_bytes());
        }
        out.extend_from_slice(bytes);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::fixture_image as image;

    fn records(width: usize, n: usize, seed: u8) -> Vec<u8> {
        (0..width * n).map(|i| ((i / width) as u8).wrapping_mul(7).wrapping_add((i % width) as u8 ^ seed)).collect()
    }

    #[test]
    fn a_slim_image_rebuilds_over_its_base_alone() {
        let base = image(&[(16, records(16, 40, 1)), (1, b"abc".to_vec()), (4, records(4, 9, 3))]);
        let mut grown = records(16, 40, 1);
        grown.extend(records(16, 300, 5));
        let mut changed = records(4, 9, 3);
        changed[0] ^= 1;
        changed.extend(records(4, 50, 9));
        let full = image(&[(16, grown), (1, b"abcdefgh".to_vec()), (4, changed)]);
        let mut slim = Vec::new();
        super::write(&full, &base, &mut slim).unwrap();
        assert!(slim.len() < full.len());
        let mut again = Vec::new();
        super::rebuild(&slim, &base, &mut again).unwrap();
        assert_eq!(again, full);
        // Over another base, or damaged, it is refused.
        let other = image(&[(16, records(16, 40, 2)), (1, b"abc".to_vec()), (4, records(4, 9, 3))]);
        assert!(super::rebuild(&slim, &other, &mut Vec::new()).unwrap_err().contains("another toolchain image"));
        let mut damaged = slim.clone();
        *damaged.last_mut().unwrap() ^= 1;
        assert!(super::rebuild(&damaged, &base, &mut Vec::new()).unwrap_err().contains("not the image"));
        assert!(super::rebuild(&slim[..slim.len() - 1], &base, &mut Vec::new()).is_err());
    }

    #[test]
    fn only_a_flat_image_slims() {
        let base = image(&[(8, records(8, 4, 0))]);
        assert!(super::write(b"leapbasX-not-an-image", &base, &mut Vec::new()).is_err());
        let two = image(&[(8, records(8, 4, 0)), (8, records(8, 4, 0))]);
        assert!(super::write(&two, &base, &mut Vec::new()).unwrap_err().contains("different sections"));
    }
}
