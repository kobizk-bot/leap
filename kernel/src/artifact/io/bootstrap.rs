//! Registry accompanying the mapped stores of a dependency replay image.

use super::super::{Digest, Input, Installed, InstalledRows, Provenance, Reader, Writer, index32};
use crate::check::Result;
use crate::flat::{BOOTSTRAP, DECL_INDEX, DECLS, Image, LEVELS, NAMES, PACKED_NODES};
use crate::storage::packed::{DenseIndex, MappedArtifactRows, OwnerMap};
use std::ops::Range;
use std::sync::Arc;

const MAGIC: &[u8] = b"leap-stock-bootstrp2";
const IDENTITY_WIDTH: usize = 4 + 32 + 1;

pub(crate) fn encode_bootstrap_registry_head(
    input: &Input,
    sections: &[(u32, Digest)],
    toolchain: Digest,
) -> Result<Vec<u8>> {
    if !input.bootstrap_layout_writable(sections) {
        return Err(
            "kernel bootstrap image must contain exactly the requested modules in replay order"
                .into(),
        );
    }
    let mut writer = Writer::default();
    writer.bytes.extend_from_slice(MAGIC);
    writer.bytes.extend_from_slice(&toolchain);
    writer.count(sections.len())?;
    for &(module, hash) in sections {
        let installed = &input.views.artifacts[&module];
        if installed.hash != hash || installed.toolchain != toolchain {
            return Err("kernel bootstrap image section identity mismatch".into());
        }
        writer.u32(module);
        writer.bytes.extend_from_slice(&hash);
        writer.byte(match installed.provenance {
            Provenance::Source => 0,
            Provenance::StandIn => 1,
            Provenance::StockBootstrap => 2,
        });
    }
    // Pad to 4-byte boundary so the `(ordinal, row)` owner table can be mmap-sliced directly as `&[u32]`.
    while writer.bytes.len() % 4 != 0 {
        writer.byte(0);
    }
    // Collect `(name, ordinal, row)` for every declaration and sort by `name` to match `DECLS` / `DECL_INDEX`.
    let mut owners: Vec<(u32, u32, u32)> = Vec::with_capacity(input.env.decls().len());
    for (ordinal, &(module, _)) in sections.iter().enumerate() {
        let ordinal = index32(ordinal)?;
        let installed = &input.views.artifacts[&module];
        let count = installed.rows.0.declaration_count();
        for row in 0..count {
            let name = installed
                .rows
                .0
                .declaration(row)
                .ok_or("kernel bootstrap image declaration missing")?;
            owners.push((name, ordinal, index32(row)?));
        }
    }
    owners.sort_unstable_by_key(|&(name, _, _)| name);
    writer.count(owners.len())?;
    for &(_, ordinal, row) in &owners {
        writer.u32(ordinal);
        writer.u32(row);
    }
    drop(owners);
    for &(module, _) in sections {
        let installed = &input.views.artifacts[&module];
        let _ = index32(installed.name.as_bytes().len())?;
        let _ = index32(installed.direct.len())?;
    }
    Ok(writer.bytes)
}

pub(crate) fn stream_bootstrap_modules<W: std::io::Write + std::io::Seek>(
    out: &mut crate::flat::Writer<W>,
    input: &Input,
    sections: &[(u32, Digest)],
) -> std::io::Result<()> {
    const CHUNK: usize = 60 * 1024;
    let mut buf: Vec<u8> = Vec::new();
    for &(module, _) in sections {
        let installed = &input.views.artifacts[&module];
        let name = installed.name.as_bytes();
        let name_len = u32::try_from(name.len()).expect("validated bootstrap module name length");
        out.put(BOOTSTRAP, &name_len.to_le_bytes())?;
        out.put(BOOTSTRAP, name)?;
        let direct_len =
            u32::try_from(installed.direct.len()).expect("validated bootstrap direct length");
        buf.extend_from_slice(&direct_len.to_le_bytes());
        for &id in &installed.direct {
            buf.extend_from_slice(&id.to_le_bytes());
            if buf.len() >= CHUNK {
                out.put(BOOTSTRAP, &buf)?;
                buf.clear();
            }
        }
        if !buf.is_empty() {
            out.put(BOOTSTRAP, &buf)?;
            buf.clear();
        }
        out.put(BOOTSTRAP, installed.rows.0.encoded_tables())?;
    }
    Ok(())
}

#[cfg(test)]
pub(crate) fn materialize_bootstrap_registry_reference(
    input: &Input,
    sections: &[(u32, Digest)],
    toolchain: Digest,
) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&toolchain);
    out.extend_from_slice(&u32::try_from(sections.len()).unwrap().to_le_bytes());
    for &(module, hash) in sections {
        let installed = &input.views.artifacts[&module];
        assert_eq!(installed.hash, hash);
        assert_eq!(installed.toolchain, toolchain);
        out.extend_from_slice(&module.to_le_bytes());
        out.extend_from_slice(&hash);
        out.push(match installed.provenance {
            Provenance::Source => 0,
            Provenance::StandIn => 1,
            Provenance::StockBootstrap => 2,
        });
    }
    while out.len() % 4 != 0 {
        out.push(0);
    }
    let mut owners: Vec<(u32, u32, u32)> = Vec::new();
    for (ordinal, &(module, _)) in sections.iter().enumerate() {
        let installed = &input.views.artifacts[&module];
        let count = installed.rows.0.declaration_count();
        for row in 0..count {
            let name = installed.rows.0.declaration(row).unwrap();
            owners.push((name, u32::try_from(ordinal).unwrap(), u32::try_from(row).unwrap()));
        }
    }
    owners.sort_unstable_by_key(|&(name, _, _)| name);
    out.extend_from_slice(&u32::try_from(owners.len()).unwrap().to_le_bytes());
    for &(_, ordinal, row) in &owners {
        out.extend_from_slice(&ordinal.to_le_bytes());
        out.extend_from_slice(&row.to_le_bytes());
    }
    for &(module, _) in sections {
        let installed = &input.views.artifacts[&module];
        let name = installed.name.as_bytes();
        out.extend_from_slice(&u32::try_from(name.len()).unwrap().to_le_bytes());
        out.extend_from_slice(name);
        out.extend_from_slice(&u32::try_from(installed.direct.len()).unwrap().to_le_bytes());
        for &id in &installed.direct {
            out.extend_from_slice(&id.to_le_bytes());
        }
        out.extend_from_slice(installed.rows.0.encoded_tables());
    }
    out
}

fn table_range(reader: &mut Reader<'_>, length: usize, width: usize) -> Result<Range<usize>> {
    let count = reader.count(width)?;
    let start = length - reader.remaining_len();
    let bytes = reader.bytes(count * width)?;
    Ok(start..start + bytes.len())
}

fn read_id(reader: &mut Reader<'_>, bound: usize) -> Result<u32> {
    let id = reader.u32()?;
    if id as usize >= bound {
        return Err("kernel bootstrap image row out of bounds".into());
    }
    Ok(id)
}

#[inline]
fn is_seen(seen: &[u64], record: usize) -> bool {
    seen.get(record / 64).is_some_and(|&w| w & (1u64 << (record % 64)) != 0)
}

pub(crate) fn decode_bootstrap_registry(
    input: &mut Input,
    image: &Image,
    sections: &[(u32, Digest)],
    toolchain: Digest,
) -> Result<()> {
    let bootstrap = image.bootstrap();
    let length = bootstrap.len();
    let mut reader = Reader::new(bootstrap);
    if reader.bytes(MAGIC.len())? != MAGIC || reader.bytes(32)? != toolchain {
        return Err("kernel bootstrap image format or toolchain mismatch".into());
    }
    let count = reader.count(IDENTITY_WIDTH)?;
    if count != sections.len() {
        return Err("kernel bootstrap image section count mismatch".into());
    }
    let mut identities = Reader::new(reader.bytes(count * IDENTITY_WIDTH)?);
    let pad = (4 - ((length - reader.remaining_len()) % 4)) % 4;
    if reader.bytes(pad)?.iter().any(|&b| b != 0) {
        return Err("kernel bootstrap image owner table padding is non-zero".into());
    }
    let decl_count = reader.count(8)?;
    if decl_count != image.records(DECLS) {
        return Err("kernel bootstrap image declaration owner count mismatch".into());
    }
    let owners_start = length - reader.remaining_len();
    let owners_bytes = reader.bytes(decl_count * 8)?;
    let owners_range = owners_start..owners_start + owners_bytes.len();
    let mapped_owners: &[u32] = bytemuck::cast_slice(owners_bytes);

    // DECLS is in name order for prefix extension, and DECL_INDEX is its exact reverse lookup.
    let mut declaration_records = image.u32s(DECLS).chunks_exact(8).enumerate();
    for (name, &slot) in image.u32s(DECL_INDEX).iter().enumerate() {
        if slot == 0 {
            continue;
        }
        if !declaration_records.next().is_some_and(|(row, words)| {
            slot as usize == row + 1 && words[0] as usize == name
        }) {
            return Err("kernel bootstrap image declaration index mismatch".into());
        }
    }
    if declaration_records.next().is_some() {
        return Err("kernel bootstrap image declaration index mismatch".into());
    }

    let mut seen = vec![0u64; decl_count.div_ceil(64)];
    let mut seen_count = 0usize;
    for &(module, hash) in sections {
        if identities.u32()? != module || identities.bytes(32)? != hash {
            return Err("kernel bootstrap image section identity mismatch".into());
        }
        let provenance = match identities.byte()? {
            0 => Provenance::Source,
            1 => Provenance::StandIn,
            2 => Provenance::StockBootstrap,
            _ => return Err("invalid kernel bootstrap image section provenance".into()),
        };
        let installed = read_module(
            input,
            image,
            &mut reader,
            mapped_owners,
            &mut seen,
            &mut seen_count,
            module,
            hash,
            toolchain,
            provenance,
        )?;
        input.views.artifacts.insert(module, Arc::new(installed));
    }
    if seen_count != decl_count {
        return Err("kernel bootstrap image has incomplete declaration ownership".into());
    }
    let owners = OwnerMap::from_mapped(
        DenseIndex::new(image, DECL_INDEX),
        image.section(BOOTSTRAP),
        owners_range,
        decl_count,
    );
    input.finish_bootstrap_declarations(owners);
    if !input.bootstrap_layout_matches(sections) {
        return Err("kernel bootstrap image has incomplete declaration ownership".into());
    }
    reader.end()
}

#[allow(clippy::too_many_arguments)]
fn read_module(
    input: &mut Input,
    image: &Image,
    reader: &mut Reader<'_>,
    mapped_owners: &[u32],
    seen: &mut [u64],
    seen_count: &mut usize,
    module: u32,
    hash: Digest,
    toolchain: Digest,
    provenance: Provenance,
) -> Result<Installed> {
    let name: Arc<str> = Arc::from(reader.text()?);
    let count = reader.count(4)?;
    let mut direct = Vec::with_capacity(count);
    for _ in 0..count {
        direct.push(reader.u32()?);
    }
    let ordinal = input.restore_bootstrap_module(module, &name, &direct)?;
    let length = image.bootstrap().len();
    let names = table_range(reader, length, 4)?;
    let levels = table_range(reader, length, 5)?;
    let terms = table_range(reader, length, 4)?;
    let name_bound = image.records(NAMES);
    let count = reader.count(44)?;
    let start = length - reader.remaining_len();
    let declaration_index = image.u32s(DECL_INDEX);
    for row in 0..count {
        let name = read_id(reader, name_bound)?;
        let display = read_id(reader, name_bound)?;
        let Some(record) = declaration_index[name as usize].checked_sub(1) else {
            return Err("kernel bootstrap image row has no declaration".into());
        };
        let record = record as usize;
        if is_seen(seen, record) {
            return Err("duplicate declaration in kernel bootstrap image".into());
        }
        let row32 = index32(row)?;
        if mapped_owners[record * 2] != ordinal || mapped_owners[record * 2 + 1] != row32 {
            return Err("kernel bootstrap image owner table mismatch".into());
        }
        seen[record / 64] |= 1u64 << (record % 64);
        *seen_count += 1;
        let seen_display = declaration_index
            .get(display as usize)
            .copied()
            .and_then(|s| s.checked_sub(1))
            .is_some_and(|r| is_seen(seen, r as usize));
        input.restore_bootstrap_copy(name, display, seen_display);
        reader.bytes(36)?;
    }
    Ok(Installed {
        name,
        hash,
        toolchain,
        provenance,
        direct,
        rows: InstalledRows(MappedArtifactRows {
            data: image.section(BOOTSTRAP),
            names,
            levels,
            terms,
            declarations: start..length - reader.remaining_len(),
            name_bound,
            level_bound: image.records(LEVELS),
            term_bound: image.records(PACKED_NODES),
        }),
    })
}
