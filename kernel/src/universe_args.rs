//! An empty universe list needs neither an allocation nor a reference count.
#![allow(clippy::manual_map)]
use std::sync::Arc;

#[derive(Debug, Hash, PartialEq, Eq)]
pub struct UniverseArgs(Option<Arc<Vec<u32>>>);

impl UniverseArgs {
    pub fn new(values: Vec<u32>) -> Self {
        if values.is_empty() {
            Self(None)
        } else {
            Self(Some(Arc::new(values)))
        }
    }

    pub fn as_slice(&self) -> &[u32] {
        match &self.0 {
            Some(values) => values.as_slice(),
            None => &[],
        }
    }

    pub fn same(&self, other: &Self) -> bool {
        match &self.0 {
            None => match &other.0 {
                None => true,
                Some(_) => false,
            },
            Some(a) => match &other.0 {
                None => false,
                Some(b) => {
                    if a.len() != b.len() {
                        return false;
                    }
                    let mut i = 0usize;
                    while i < a.len() {
                        if a[i] != b[i] {
                            return false;
                        }
                        i += 1;
                    }
                    true
                }
            },
        }
    }

    pub fn from_slice(values: &[u32]) -> Self {
        let mut copied = Vec::new();
        let mut i = 0usize;
        while i < values.len() {
            copied.push(values[i]);
            i += 1;
        }
        Self::new(copied)
    }
}

impl Clone for UniverseArgs {
    fn clone(&self) -> Self {
        Self(match &self.0 {
            Some(values) => Some(values.clone()),
            None => None,
        })
    }
}

impl std::ops::Deref for UniverseArgs {
    type Target = [u32];

    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl AsRef<[u32]> for UniverseArgs {
    fn as_ref(&self) -> &[u32] {
        self.as_slice()
    }
}

impl From<Vec<u32>> for UniverseArgs {
    fn from(values: Vec<u32>) -> Self {
        Self::new(values)
    }
}

#[cfg(test)]
include!("../tests/unit/universe_args.rs");
