//! The module section of an artifact (`artifact::Section::Module`): a module's data besides its constants, records,
//! Lean entries and kernel section.

#[derive(serde::Serialize, serde::Deserialize)]
pub(crate) struct ModuleData {
    pub(crate) imports: Vec<crate::parse::state::Import>,
    pub(crate) parser: serde_json::Value,
    pub(crate) visibility: serde_json::Value,
    /// The checked pairs of stock's and our auxiliary declarations.
    pub(crate) renames: Vec<(serde_json::Value, serde_json::Value)>,
    pub(crate) recursion: serde_json::Value,
    /// Names of partial definitions exported as axioms in this module (so `Zygote::install` needs no constant decode).
    #[serde(default)]
    pub(crate) partial_axioms: Vec<serde_json::Value>,
    /// Whether `Section::Entries` contains no mutable cells (avoids walking the entire section on install).
    #[serde(default)]
    pub(crate) entries_immutable: Option<bool>,
    /// Whether `Section::Ir` contains no mutable cells.
    #[serde(default)]
    pub(crate) ir_immutable: Option<bool>,
    /// Extension names present in `Section::Ir` (empty for modules with no IR).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) ir_exts: Option<Vec<String>>,
    /// Names of `Lean.IR.declMapExt` declarations in `Section::Ir` (so IR lookups map only the owning module).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) ir_decls: Option<Vec<String>>,
    /// Whether `Section::ColdEntries` contains no mutable cells.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) cold_entries_immutable: Option<bool>,
    /// Extension names present in `Section::ColdEntries` (empty for modules with no cold entries).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) cold_entries_exts: Option<Vec<String>>,
    /// Per-level interface digests (`pub`, `meta`, `all`) for interface-only incremental caching.
    /// Must remain the final field with `skip_serializing_if = "Option::is_none"` so
    /// [`Self::splice_self_digests`] produces byte-for-byte identical JSON to serializing with `Some`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) self_digests: Option<super::interface::SelfDigests>,
}

impl ModuleData {
    /// Splice `self_digests` into the serialized bytes of a [`ModuleData`] whose `self_digests` was `None`,
    /// avoiding a second full `serde_json::to_vec` pass while producing byte-for-byte identical JSON.
    pub(crate) fn splice_self_digests(mut raw: Vec<u8>, self_digests: &super::interface::SelfDigests) -> Vec<u8> {
        assert_eq!(raw.last(), Some(&b'}'), "ModuleData JSON must end with '}}'");
        raw.pop();
        raw.extend_from_slice(b",\"self_digests\":");
        serde_json::to_writer(&mut raw, self_digests).expect("self digests");
        raw.push(b'}');
        raw
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn splice_self_digests_matches_full_serde_json_bytes() {
        let digests = super::super::interface::SelfDigests {
            pub_hash: [1u8; 32],
            meta_hash: [2u8; 32],
            all_hash: [3u8; 32],
            kernel_pub_hash: [4u8; 32],
        };
        for populated in [false, true] {
            let mut data = ModuleData {
                imports: Vec::new(),
                parser: serde_json::json!([]),
                visibility: serde_json::json!({"module": populated}),
                renames: Vec::new(),
                recursion: serde_json::json!([]),
                partial_axioms: Vec::new(),
                entries_immutable: populated.then_some(true),
                ir_immutable: populated.then_some(false),
                ir_exts: populated.then(|| vec!["Lean.IR.declMapExt".to_owned()]),
                ir_decls: populated.then(|| vec!["Foo.bar".to_owned()]),
                cold_entries_immutable: populated.then_some(true),
                cold_entries_exts: populated.then(|| vec!["Lean.docStringExt".to_owned()]),
                self_digests: None,
            };
            let raw = serde_json::to_vec(&data).expect("raw json");
            let spliced = ModuleData::splice_self_digests(raw, &digests);
            data.self_digests = Some(digests);
            let full = serde_json::to_vec(&data).expect("full json");
            assert_eq!(spliced, full, "populated={populated}");
        }
    }
}
