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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(crate) self_digests: Option<super::interface::SelfDigests>,
}
