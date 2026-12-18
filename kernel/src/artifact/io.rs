//! Bind the native artifact codec to the content hash of the file format.

use super::{Digest, Input, Module, ModuleCheckpoint, Provenance, Section, SectionHasher};
use crate::check::Result;

mod bootstrap;
pub(crate) use self::bootstrap::{
    decode_bootstrap_registry, encode_bootstrap_registry_head, stream_bootstrap_modules,
};
#[cfg(test)]
pub(crate) use self::bootstrap::materialize_bootstrap_registry_reference;

struct Blake3;

impl SectionHasher for Blake3 {
    fn hash(&self, bytes: &[u8]) -> Digest {
        section_hash(bytes)
    }
}

pub(super) fn section_hash(bytes: &[u8]) -> Digest {
    *blake3::hash(bytes).as_bytes()
}

impl Input {
    /// Commit an entered native module and write its kernel-owned section.
    pub fn commit_module_artifact(
        &mut self,
        checkpoint: ModuleCheckpoint,
        module: &Module<'_>,
        provenance: Provenance,
    ) -> Result<Section> {
        self.ensure_publishes()?;
        self.commit_hashed_artifact(checkpoint, module, provenance, &Blake3)
    }

    /// Validate and replay one section from the build's kernel artifact store.
    pub fn import_module_artifact(
        &mut self,
        module: &Module<'_>,
        bytes: &[u8],
        expected_hash: Digest,
    ) -> Result<Provenance> {
        self.import_hashed_artifact(module, bytes, expected_hash, &Blake3)
    }
}
