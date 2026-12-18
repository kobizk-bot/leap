impl InstalledRows {
    fn table_len(&self, table: Table) -> usize {
        match table {
            Table::Names => self.0.names.len() / 4,
            Table::Levels => self.0.levels.len() / 5,
            Table::Terms => self.0.terms.len() / 4,
            Table::Declarations => self.0.declarations.len() / 44,
        }
    }

    fn is_mapped(&self) -> bool {
        matches!(self.0.data, crate::flat::Data::Loaded(..))
    }

    fn is_owned(&self) -> bool {
        matches!(self.0.data, crate::flat::Data::Bytes(..))
    }
}

use self::io::section_hash;

#[path = "artifact/tests.rs"]
pub(crate) mod tests;
