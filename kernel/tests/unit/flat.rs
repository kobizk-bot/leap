/// A file's bytes in 8-byte aligned heap storage.
struct Words(Vec<u64>, usize);

impl AsRef<[u8]> for Words {
    fn as_ref(&self) -> &[u8] {
        &bytemuck::cast_slice(self.0.as_slice())[..self.1]
    }
}

/// `bytes` as a backing for [`Image::load`]: a copy in 8-byte aligned heap storage.
pub(crate) fn owned(bytes: &[u8]) -> Backing {
    let mut words = vec![0u64; bytes.len().div_ceil(8)];
    bytemuck::cast_slice_mut::<u64, u8>(words.as_mut_slice())[..bytes.len()].copy_from_slice(bytes);
    Arc::new(Words(words, bytes.len()))
}
