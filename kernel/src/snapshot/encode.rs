//! The encoder of a base: an input's tables, records and pools written section by section through the flat writer.
use super::*;

struct Pools {
    words_base: u32,
    bytes_base: u64,
    words: Vec<u32>,
    bytes: Vec<u8>,
}
fn narrow(n: usize) -> u32 {
    u32::try_from(n).expect("snapshot exceeds u32 representation")
}
impl Pools {
    fn new(words_base: u32, bytes_base: u64) -> Self {
        Self { words_base, bytes_base, words: Vec::new(), bytes: Vec::new() }
    }
    fn words_pos(&self) -> u32 {
        self.words_base
            .checked_add(narrow(self.words.len()))
            .expect("snapshot exceeds u32 representation")
    }
    fn words(&mut self, words: &[u32]) -> (u32, u32) {
        let start = self.words_pos();
        self.words.extend_from_slice(words);
        self.words_pos();
        (start, narrow(words.len()))
    }
    fn bytes(&mut self, bytes: &[u8]) -> [u32; 3] {
        let offset = self
            .bytes_base
            .checked_add(self.bytes.len() as u64)
            .expect("snapshot bytes overflow");
        self.bytes.extend_from_slice(bytes);
        [offset as u32, (offset >> 32) as u32, narrow(bytes.len())]
    }
}

/// If every core table of `input` shares one immutable flat image prefix (a loaded base extended with overlays),
/// return that image so [`encode`] can copy its unchanged prefix sections as bytes without decoding them.
fn shared_base_image(input: &Input) -> Option<&Arc<Image>> {
    let img = input.t.scope.image_prefix_all()?;
    let (l_img, n_levels) = input.t.u.levels.image_prefix()?;
    let (nm_img, n_names) = input.env.names().image_prefix()?;
    let (nk_img, n_name_keys) = input.env.name_keys().image_prefix()?;
    let (d_img, n_decls) = input.env.decls().image_prefix()?;
    if Arc::ptr_eq(img, l_img)
        && Arc::ptr_eq(img, nm_img)
        && Arc::ptr_eq(img, nk_img)
        && Arc::ptr_eq(img, d_img)
        && n_levels == img.records(LEVELS)
        && n_names == img.records(NAMES)
        && n_name_keys == img.records(NAMES)
        && n_decls == img.records(DECLS)
    {
        Some(img)
    } else {
        None
    }
}

fn encode_decl_record(name: u32, d: &Decl, pool: &mut Pools) -> [u32; 8] {
    let (ps, nps) = pool.words(&d.params);
    let (kind, mut payload) = match &d.kind {
        Kind::Axiom => (0, vec![]),
        Kind::Opaque => (2, vec![]),
        Kind::Definition { value, hints } => {
            let (tag, height) = match hints {
                Hints::Opaque => (0, 0),
                Hints::Abbrev => (1, 0),
                Hints::Regular(h) => (2, *h),
            };
            (1, vec![*value, tag, height])
        }
        Kind::Inductive {
            params,
            indices,
            ctors,
            recursive,
            reflexive,
            nested,
            all,
            result,
            index,
        } => {
            let (cs, ncs) = pool.words(ctors);
            let (all, nall) = pool.words(all);
            (
                3,
                vec![
                    narrow(*params),
                    narrow(*indices),
                    *recursive as u32,
                    cs,
                    ncs,
                    all,
                    nall,
                    *reflexive as u32,
                    narrow(*nested),
                    *result,
                    *index,
                ],
            )
        }
        Kind::Constructor {
            induct,
            params,
            fields,
        } => (4, vec![*induct, narrow(*params), narrow(*fields)]),
        Kind::Recursor {
            params,
            indices,
            motives,
            minors,
            rules,
            k,
            induct,
        } => {
            let offset = pool.words_pos();
            for rule in rules {
                pool.words
                    .extend_from_slice(&[rule.ctor, narrow(rule.nfields), rule.rhs]);
            }
            pool.words_pos();
            (
                5,
                vec![
                    narrow(*params),
                    narrow(*indices),
                    narrow(*motives),
                    narrow(*minors),
                    *k as u32,
                    *induct,
                    offset,
                    narrow(rules.len()),
                ],
            )
        }
        Kind::Quot(s) => (6, pool.bytes(s.as_bytes()).to_vec()),
    };
    match d.identity.as_deref() {
        None => payload.push(0),
        Some(Identity::Body { value, theorem }) => payload.extend_from_slice(&[if *theorem { 2 } else { 1 }, *value]),
        Some(Identity::Theorem { fingerprint }) => payload.extend_from_slice(&[
            5, (fingerprint >> 96) as u32, (fingerprint >> 64) as u32, (fingerprint >> 32) as u32, *fingerprint as u32,
        ]),
        Some(Identity::Inductive { params, indices, ctors, all, nested, recursive, reflexive, unsafe_ }) => {
            let (cs, ncs) = pool.words(ctors);
            let (all, nall) = pool.words(all);
            payload.extend_from_slice(&[3, narrow(*params), narrow(*indices), narrow(*nested),
                *recursive as u32, *reflexive as u32, cs, ncs, all, nall, *unsafe_ as u32]);
        }
        Some(Identity::Constructor { induct, params, fields, unsafe_ }) =>
            payload.extend_from_slice(&[4, *induct, narrow(*params), narrow(*fields), *unsafe_ as u32]),
    }
    let (payload, n) = pool.words(&payload);
    [
        name,
        ps,
        nps,
        d.ty,
        kind,
        d.unsafe_ as u32 | (d.partial as u32) << 1,
        payload,
        n,
    ]
}

fn hashes_from_base_table(old_table: &[u64], base_len: usize, total_len: usize) -> Vec<u32> {
    let mut hashes = vec![0u32; total_len];
    let mut seen_bits = vec![0u64; base_len.div_ceil(64)];
    let mut seen = 0usize;
    for &entry in old_table {
        if entry != 0 {
            let id = (entry as u32).checked_sub(1).expect("invalid base table slot") as usize;
            assert!(id < base_len, "base table id out of range");
            let mask = 1u64 << (id & 63);
            assert!(seen_bits[id >> 6] & mask == 0, "duplicate base table id");
            seen_bits[id >> 6] |= mask;
            hashes[id] = (entry >> 32) as u32;
            seen += 1;
        }
    }
    assert_eq!(seen, base_len, "incomplete base hash table");
    hashes
}

#[inline]
fn old_hint_key(nk: u32, old_nodes: u32, node_count: u32, old_names: u32, name_count: u32) -> Option<u32> {
    if nk < old_nodes {
        Some(nk)
    } else if nk >= node_count && nk < node_count + old_names {
        Some(old_nodes + (nk - node_count))
    } else if nk == node_count + name_count {
        Some(old_nodes + old_names)
    } else {
        None
    }
}

/// Stream the `total_keys + 1` prefix-sum offsets of `HINT_TABLE` directly to `out` in 64 KiB chunks,
/// avoiding a multi-hundred-MiB in-memory `Vec<u32>` during restage.
fn stream_hint_table<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    total_keys: u32,
    mut bucket_len: impl FnMut(u32) -> u32,
) -> io::Result<u32> {
    const CHUNK: usize = 16_384;
    let mut buf = Vec::with_capacity(CHUNK);
    let mut offset = 0u32;
    for nk in 0..total_keys {
        buf.push(offset);
        if buf.len() == CHUNK {
            out.u32s(HINT_TABLE, &buf)?;
            buf.clear();
        }
        offset = offset.checked_add(bucket_len(nk)).expect("hint index exhausted");
    }
    buf.push(offset);
    out.u32s(HINT_TABLE, &buf)?;
    Ok(offset)
}

/// Write `input` as a base to `w`, from `source`, with `bootstrap` as the registry prefix followed by the
/// streamed per-module entries for `sections` (both empty for an export's base): the one encoder of every base.
/// When `input` extends a loaded flat image, its unchanged prefix sections are copied verbatim as bytes without
/// decoding old records; only newly added suffix records are encoded.
pub(super) fn encode<W: Write + Seek>(
    input: &Input,
    bootstrap: &[u8],
    sections: &[(u32, Digest)],
    source: (u64, u64),
    w: W,
) -> io::Result<W> {
    let mut out = flat::Writer::new(w)?;
    let base_img = shared_base_image(input);
    let mut pool = match base_img {
        Some(img) => Pools::new(narrow(img.records(WORDS)), img.records(BYTES) as u64),
        None => Pools::new(0, 0),
    };
    let (free_names, free_bounds) = write_packed_nodes(&mut out, input, base_img)?;
    write_extra(&mut out, input, base_img)?;
    write_level_args(&mut out, input, base_img)?;
    write_wide_masks(&mut out, input, base_img)?;
    write_nats(&mut out, input, base_img, &mut pool)?;
    write_strs(&mut out, input, base_img, &mut pool)?;
    let level_hashes = write_levels(&mut out, input, base_img)?;
    let total_names = input.env.names().len();
    let (name_hashes, display_hashes) = write_names(&mut out, input, base_img, &mut pool, total_names)?;
    let decl_index = write_decls(&mut out, input, base_img, &mut pool, total_names)?;

    // Section 10: WORDS, and Section 11: BYTES.
    if let Some(img) = base_img {
        out.put(WORDS, img.section_bytes(WORDS))?;
    }
    out.u32s(WORDS, &pool.words)?;
    if let Some(img) = base_img {
        out.put(BYTES, img.section_bytes(BYTES))?;
    }
    out.put(BYTES, &pool.bytes)?;
    drop(pool);

    // Section 12: HINTS, and Section 13: HINT_TABLE.
    // Every hinted node, the base's and the input's own, under its key in the image written here.
    let (node_count, name_count) = (narrow(input.t.node_len()), narrow(total_names));
    // A key for every node, every name and the other leaves: `HINT_TABLE` has an offset for each.
    let total_keys = node_count
        .checked_add(name_count)
        .expect("hint index exhausted")
        .checked_add(1)
        .expect("hint index exhausted");
    match base_img {
        Some(img) => write_hints_extending(&mut out, input, img, node_count, name_count, total_keys)?,
        None => write_hints_fresh(&mut out, input, node_count, name_count, total_keys)?,
    }
    out.u64s(LEVEL_TABLE, &table(&level_hashes))?;
    drop(level_hashes);
    out.u64s(NAME_TABLE, &table(&name_hashes))?;
    drop(name_hashes);
    out.u64s(DISPLAY_TABLE, &table(&display_hashes))?;
    drop(display_hashes);
    out.u32s(DECL_INDEX, &decl_index)?;
    drop(decl_index);
    out.u32s(FREE_NAMES, &free_names)?;
    drop(free_names);
    out.u32s(FREE_BOUNDS, &free_bounds)?;
    drop(free_bounds);
    out.put(BOOTSTRAP, bootstrap)?;
    stream_bootstrap_modules(&mut out, input, sections)?;
    out.finish(input.count, source)
}

/// Section 1: PACKED_NODES. Returns canonical `FREE_NAMES` and saturated `FREE_BOUNDS` pairs.
fn write_packed_nodes<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    input: &Input,
    base_img: Option<&Arc<Image>>,
) -> io::Result<(Vec<u32>, Vec<u32>)> {
    use crate::scope_backend::PackedKind;
    let mut free_names = Vec::new();
    let mut free_bounds = Vec::new();
    let nodes_start = match base_img {
        Some(img) => {
            out.put(PACKED_NODES, img.section_bytes(PACKED_NODES))?;
            for pair in img.u32s(FREE_NAMES).chunks_exact(2) {
                if input.t.scope.is_canonical_free(pair[0], pair[1]) {
                    free_names.extend_from_slice(pair);
                }
            }
            free_bounds.extend_from_slice(img.u32s(FREE_BOUNDS));
            img.records(PACKED_NODES)
        }
        None => 0,
    };
    for i in nodes_start..input.t.node_len() {
        let p = input.t.scope.packed_uncached(i);
        if p.kind() == PackedKind::Free && input.t.scope.is_canonical_free(p.unary(), i as u32) {
            free_names.extend_from_slice(&[p.unary(), i as u32]);
        }
        if p.is_free_saturated() {
            let bound = input.t.scope.free_bound_lookup(i as u32).expect("saturated free bound");
            free_bounds.extend_from_slice(&[i as u32, bound]);
        }
        out.u32s(PACKED_NODES, &p.to_raw_words())?;
    }
    Ok((free_names, free_bounds))
}

/// Section 2: EXTRA (`[u32; 2]` pairs for `Let` and `Proj`).
fn write_extra<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    input: &Input,
    base_img: Option<&Arc<Image>>,
) -> io::Result<()> {
    let start = match base_img {
        Some(img) => {
            out.put(EXTRA, img.section_bytes(EXTRA))?;
            img.records(EXTRA)
        }
        None => 0,
    };
    for i in start..input.t.scope.extra_len() {
        let pair = input.t.scope.extra_uncached(i);
        out.u32s(EXTRA, &pair)?;
    }
    Ok(())
}

/// Section 3: LEVEL_ARGS (`u32` words for pooled `Const` universe lists).
fn write_level_args<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    input: &Input,
    base_img: Option<&Arc<Image>>,
) -> io::Result<()> {
    let start = match base_img {
        Some(img) => {
            out.put(LEVEL_ARGS, img.section_bytes(LEVEL_ARGS))?;
            img.records(LEVEL_ARGS)
        }
        None => 0,
    };
    for i in start..input.t.scope.level_args_len() {
        let word = input.t.scope.level_args_uncached(i);
        out.u32s(LEVEL_ARGS, &[word])?;
    }
    Ok(())
}

/// Section 4: WIDE_MASKS (`u64` words for wide masks and saturated loose bounds).
fn write_wide_masks<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    input: &Input,
    base_img: Option<&Arc<Image>>,
) -> io::Result<()> {
    let start = match base_img {
        Some(img) => {
            out.put(WIDE_MASKS, img.section_bytes(WIDE_MASKS))?;
            img.records(WIDE_MASKS)
        }
        None => 0,
    };
    for i in start..input.t.scope.wide_masks_len() {
        let word = input.t.scope.wide_masks_uncached(i);
        out.u64s(WIDE_MASKS, &[word])?;
    }
    Ok(())
}

/// Section 5: NATS (`[u32; 3]` byte ranges into `BYTES`).
fn write_nats<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    input: &Input,
    base_img: Option<&Arc<Image>>,
    pool: &mut Pools,
) -> io::Result<()> {
    let start = match base_img {
        Some(img) => {
            out.put(NATS, img.section_bytes(NATS))?;
            img.records(NATS)
        }
        None => 0,
    };
    for i in start..input.t.scope.nats_len() {
        let nat = input.t.scope.nat_uncached(i);
        let rec = pool.bytes(&nat.as_ref().to_bytes_le());
        out.u32s(NATS, &rec)?;
    }
    Ok(())
}

/// Section 6: STRS (`[u32; 3]` byte ranges into `BYTES`).
fn write_strs<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    input: &Input,
    base_img: Option<&Arc<Image>>,
    pool: &mut Pools,
) -> io::Result<()> {
    let start = match base_img {
        Some(img) => {
            out.put(STRS, img.section_bytes(STRS))?;
            img.records(STRS)
        }
        None => 0,
    };
    for i in start..input.t.scope.strs_len() {
        let text = input.t.scope.str_uncached(i);
        let rec = pool.bytes(text.as_ref().as_bytes());
        out.u32s(STRS, &rec)?;
    }
    Ok(())
}

/// Section 5: LEVELS. Returns every level's stable hash, for `LEVEL_TABLE`.
fn write_levels<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    input: &Input,
    base_img: Option<&Arc<Image>>,
) -> io::Result<Vec<u32>> {
    let total_levels = input.t.u.levels.len();
    let (levels_start, mut level_hashes) = match base_img {
        Some(img) => {
            out.put(LEVELS, img.section_bytes(LEVELS))?;
            let base_len = img.records(LEVELS);
            (base_len, hashes_from_base_table(img.u64s(LEVEL_TABLE), base_len, total_levels))
        }
        None => (0, vec![0u32; total_levels]),
    };
    for i in levels_start..total_levels {
        let level = *input.t.u.levels.get_uncached(i).as_ref();
        out.u32s(LEVELS, &level_record(level))?;
        level_hashes[i] = level.stable_hash();
    }
    Ok(level_hashes)
}

/// Section 6: NAMES. Returns every name's and every display string's stable hash, for `NAME_TABLE` and
/// `DISPLAY_TABLE`.
fn write_names<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    input: &Input,
    base_img: Option<&Arc<Image>>,
    pool: &mut Pools,
    total_names: usize,
) -> io::Result<(Vec<u32>, Vec<u32>)> {
    let (names_start, mut name_hashes, mut display_hashes) = match base_img {
        Some(img) => {
            out.put(NAMES, img.section_bytes(NAMES))?;
            let base_len = img.records(NAMES);
            (
                base_len,
                hashes_from_base_table(img.u64s(NAME_TABLE), base_len, total_names),
                hashes_from_base_table(img.u64s(DISPLAY_TABLE), base_len, total_names),
            )
        }
        None => (0, vec![0u32; total_names], vec![0u32; total_names]),
    };
    for i in names_start..total_names {
        let key = input.env.name_keys().get_uncached(i);
        let display_str = input.env.names().get_uncached(i);
        let (tag, pre, component) = match key.as_ref() {
            NameKey::Root => (0, 0, [0, 0, 0]),
            NameKey::Str(pre, s) => (1, *pre, pool.bytes(s.as_bytes())),
            NameKey::Num(pre, n) => (2, *pre, pool.bytes(&n.to_bytes_le())),
        };
        let display = pool.bytes(display_str.as_ref().as_bytes());
        let record = [
            tag,
            pre,
            component[0],
            component[1],
            component[2],
            display[0],
            display[1],
            display[2],
        ];
        out.u32s(NAMES, &record)?;
        name_hashes[i] = key.as_ref().stable_hash();
        display_hashes[i] = display_str.as_ref().stable_hash();
    }
    Ok((name_hashes, display_hashes))
}

/// Section 7: DECLS. Returns `DECL_INDEX`: each name's one-based declaration record, or zero.
fn write_decls<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    input: &Input,
    base_img: Option<&Arc<Image>>,
    pool: &mut Pools,
    total_names: usize,
) -> io::Result<Vec<u32>> {
    let mut written = 0usize;
    let mut decl_index = vec![0; total_names];
    if let Some(img) = base_img {
        let base_decls = img.u32s(DECLS);
        let base_count = img.records(DECLS);
        let decls = input.env.decls();
        let local = decls.sorted_local_entries();
        let (mut bi, mut li) = (0usize, 0usize);
        while bi < base_count || li < local.len() {
            while bi < base_count && decls.is_overridden_or_removed(&base_decls[bi * 8]) {
                bi += 1;
            }
            if bi < base_count && (li == local.len() || base_decls[bi * 8] < *local[li].0) {
                let rec = &base_decls[bi * 8..bi * 8 + 8];
                written += 1;
                decl_index[rec[0] as usize] = narrow(written);
                out.u32s(DECLS, rec)?;
                bi += 1;
            } else if li < local.len() {
                let (&name, d) = local[li];
                let rec = encode_decl_record(name, d, pool);
                written += 1;
                decl_index[name as usize] = narrow(written);
                out.u32s(DECLS, &rec)?;
                li += 1;
            }
        }
    } else {
        let decls = input.env.decls();
        for (name, source) in decls.sorted_sources_uncached() {
            let d = decls.get_sorted_value_uncached(&name, source);
            let rec = encode_decl_record(name, d.as_ref(), pool);
            written += 1;
            decl_index[name as usize] = narrow(written);
            out.u32s(DECLS, &rec)?;
        }
    }
    Ok(decl_index)
}

/// Collect the mutable chains without keeping their cursor across the merge with the packed image.
fn new_hint_entries(input: &Input, node_count: u32, name_count: u32) -> Vec<(u32, u32)> {
    let mut new_entries: Vec<(u32, u32)> = Vec::new();
    let mut heads = input.t.hints.heads.local_entries();
    while let Some((_, head)) = heads.next() {
        let mut next = Some(head);
        while let Some(id) = next {
            let p = input.t.packed_uncached(id as usize);
            let key = packed_hint_key(p, node_count, name_count).expect("a hinted node of the image");
            new_entries.push((key, id));
            next = input.t.hints.previous.get(&id).copied();
        }
    }
    new_entries
}

/// The hint index uses only the primary payload of a packed node. For projections this is the structure.
fn packed_hint_key(p: crate::scope_backend::PackedNode, nodes: u32, names: u32) -> Option<u32> {
    use crate::scope_backend::PackedKind;
    match p.kind() {
        PackedKind::App | PackedKind::Lam | PackedKind::Pi | PackedKind::Let | PackedKind::Proj =>
            (p.unary() < nodes).then_some(p.unary()),
        PackedKind::Const => if p.unary() < names { nodes.checked_add(p.unary()) } else { None },
        _ => nodes.checked_add(names),
    }
}

/// A bucket shares one index key, so its first word is available for sorting by fingerprint.
/// Within a low-word tie, sort by high word and then by descending node ID, and restore the low word.
pub(super) fn order_hint_bucket(input: &Input, entries: &mut [(u32, u32)]) {
    let mut i = 0;
    while i < entries.len() {
        let id = entries[i].1;
        entries[i].0 = crate::verified_node_eq::fingerprint(&input.t.unpack_uncached(id)) as u32;
        i += 1;
    }
    entries.sort_unstable_by_key(|&(low, _)| low);
    let mut start = 0;
    while start < entries.len() {
        let low = entries[start].0;
        let mut end = start + 1;
        while end < entries.len() && entries[end].0 == low {
            end += 1;
        }
        if end > start + 1 {
            let group = &mut entries[start..end];
            let mut j = 0;
            while j < group.len() {
                let id = group[j].1;
                let hash = crate::verified_node_eq::fingerprint(&input.t.unpack_uncached(id));
                group[j].0 = (hash >> 32) as u32;
                j += 1;
            }
            group.sort_unstable_by_key(|&(high, id)| (u64::from(high) << 32) | u64::from(!id));
            fill_hint_word(group, low);
        }
        start = end;
    }
}

fn fill_hint_word(entries: &mut [(u32, u32)], word: u32) {
    let mut i = 0;
    while i < entries.len() {
        entries[i].0 = word;
        i += 1;
    }
}

/// Sections 12 and 13 of an input extending the loaded `img`: each key's hints merge the base's bucket with the
/// input's own hinted nodes under that key, in hint order.
fn write_hints_extending<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    input: &Input,
    img: &Image,
    node_count: u32,
    name_count: u32,
    total_keys: u32,
) -> io::Result<()> {
    let old_nodes = narrow(img.records(PACKED_NODES));
    let old_names = narrow(img.records(NAMES));
    let old_dir = img.u32s(HINT_TABLE);
    let old_hints = img.u32s(HINTS);
    let mut new_entries = new_hint_entries(input, node_count, name_count);
    new_entries.sort_unstable_by_key(|&(key, _)| key);
    let mut written_hints = 0u32;
    let mut ni = 0usize;
    for nk in 0..total_keys {
        let old_bucket = match old_hint_key(nk, old_nodes, node_count, old_names, name_count) {
            Some(ok) => {
                let lo = old_dir[ok as usize] as usize;
                let hi = old_dir[ok as usize + 1] as usize;
                &old_hints[lo * 2..hi * 2]
            }
            None => &[],
        };
        let mut ni_end = ni;
        while ni_end < new_entries.len() && new_entries[ni_end].0 == nk {
            ni_end += 1;
        }
        let bucket = &mut new_entries[ni..ni_end];
        order_hint_bucket(input, bucket);
        written_hints = write_hint_bucket(out, input, old_bucket, bucket, written_hints)?;
        // The directory pass needs each bucket's index key again.
        fill_hint_word(bucket, nk);
        ni = ni_end;
    }
    assert_eq!(ni, new_entries.len(), "a hinted node's key beyond the index");
    let mut dir_ni = 0usize;
    let dir_total = stream_hint_table(out, total_keys, |nk| {
        let old_count = match old_hint_key(nk, old_nodes, node_count, old_names, name_count) {
            Some(ok) => old_dir[ok as usize + 1] - old_dir[ok as usize],
            None => 0,
        };
        let start = dir_ni;
        while dir_ni < new_entries.len() && new_entries[dir_ni].0 == nk {
            dir_ni += 1;
        }
        old_count.checked_add((dir_ni - start) as u32).expect("hint index exhausted")
    })?;
    assert_eq!(dir_ni, new_entries.len(), "a hinted node's key beyond the index");
    assert_eq!(dir_total, written_hints, "hint directory total mismatch");
    Ok(())
}

/// One key's hints: the base's `old_bucket` (pairs of hash low word and node) merged with the input's own `new`
/// entries in hint order. Returns `written`, the hints written before this key, with this key's added.
fn write_hint_bucket<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    input: &Input,
    old_bucket: &[u32],
    new: &[(u32, u32)],
    mut written: u32,
) -> io::Result<u32> {
    if new.is_empty() {
        if !old_bucket.is_empty() {
            out.u32s(HINTS, old_bucket)?;
            written = written.checked_add((old_bucket.len() / 2) as u32).expect("hint index exhausted");
        }
        return Ok(written);
    }
    if old_bucket.is_empty() {
        for &(low, id) in new {
            out.u32s(HINTS, &[low, id])?;
        }
        return Ok(written.checked_add(new.len() as u32).expect("hint index exhausted"));
    }
    let old_pairs = old_bucket.len() / 2;
    let (mut oi, mut nj) = (0usize, 0usize);
    while oi < old_pairs && nj < new.len() {
        let (old_low, old_id) = (old_bucket[oi * 2], old_bucket[oi * 2 + 1]);
        let (new_low, new_id) = new[nj];
        let take_old = match old_low.cmp(&new_low) {
            std::cmp::Ordering::Less => true,
            std::cmp::Ordering::Greater => false,
            std::cmp::Ordering::Equal => {
                let old_hash = crate::verified_node_eq::fingerprint(&input.t.unpack_uncached(old_id));
                let new_hash = crate::verified_node_eq::fingerprint(&input.t.unpack_uncached(new_id));
                (old_hash, std::cmp::Reverse(old_id)) <= (new_hash, std::cmp::Reverse(new_id))
            }
        };
        if take_old {
            out.u32s(HINTS, &[old_low, old_id])?;
            oi += 1;
        } else {
            out.u32s(HINTS, &[new_low, new_id])?;
            nj += 1;
        }
        written = written.checked_add(1).expect("hint index exhausted");
    }
    if oi < old_pairs {
        out.u32s(HINTS, &old_bucket[oi * 2..])?;
        written = written.checked_add((old_pairs - oi) as u32).expect("hint index exhausted");
    }
    while nj < new.len() {
        let (new_low, new_id) = new[nj];
        out.u32s(HINTS, &[new_low, new_id])?;
        nj += 1;
        written = written.checked_add(1).expect("hint index exhausted");
    }
    Ok(written)
}

/// Sections 10 and 11 of an input with no loaded base: every hinted node, the packed index's and the input's own,
/// sorted into hint order and streamed in chunks.
fn write_hints_fresh<W: Write + Seek>(
    out: &mut flat::Writer<W>,
    input: &Input,
    node_count: u32,
    name_count: u32,
    total_keys: u32,
) -> io::Result<()> {
    let mut ids: Vec<u32> = input.t.hints.packed.as_ref().map_or_else(Vec::new, |packed| packed.ids().collect());
    let mut heads = input.t.hints.heads.local_entries();
    while let Some((_, head)) = heads.next() {
        let mut next = Some(head);
        while let Some(id) = next {
            ids.push(id);
            next = input.t.hints.previous.get(&id).copied();
        }
    }
    let mut entries: Vec<(u32, u64, u32)> = ids.into_iter().map(|id| {
        let node = input.t.unpack_uncached(id);
        let key = crate::hint_index::key(&node, node_count, name_count).expect("a hinted node of the image");
        (key, crate::verified_node_eq::fingerprint(&node), id)
    }).collect();
    entries.sort_unstable_by_key(|&(key, hash, id)| (key, hash as u32, hash, std::cmp::Reverse(id)));
    const HINT_CHUNK: usize = 16_384;
    let mut hint_buf = Vec::with_capacity(HINT_CHUNK);
    for &(_, hash, id) in &entries {
        hint_buf.push(hash as u32);
        hint_buf.push(id);
        if hint_buf.len() == HINT_CHUNK {
            out.u32s(HINTS, &hint_buf)?;
            hint_buf.clear();
        }
    }
    if !hint_buf.is_empty() {
        out.u32s(HINTS, &hint_buf)?;
    }
    let mut ei = 0usize;
    let dir_total = stream_hint_table(out, total_keys, |nk| {
        let start = ei;
        while ei < entries.len() && entries[ei].0 == nk {
            ei += 1;
        }
        (ei - start) as u32
    })?;
    assert_eq!(ei, entries.len(), "a hinted node's key beyond the index");
    assert_eq!(dir_total as usize, entries.len(), "hint directory total mismatch");
    Ok(())
}
