use crate::term::{Level, Terms};
impl Terms {
    pub(crate) fn level_le(&self, a: Level, b: Level) -> bool {
        self.u.level_le(a, b)
    }
    pub(crate) fn level_eq(&self, a: Level, b: Level) -> bool {
        self.u.level_eq(a, b)
    }
}

#[cfg(test)]
include!("../tests/unit/universe.rs");
