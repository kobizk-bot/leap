//! The format of a program executable `leap build` makes: the bytes of `leap-launch`, then its payload as JSON, the
//! payload's length (u64, little-endian), then [`MAGIC`]. The payload names the runtime that runs the program, the
//! toolchain dependency set the program was built over (its `DependencySet::key`), the program's root module and its
//! dependency set's `modules.txt` and base layer. `leap-launch` and leap-elab both read it from this one definition.
use serde::{Deserialize, Serialize};
use std::path::Path;

/// The last bytes of a program executable.
pub const MAGIC: &[u8; 8] = b"LEAPEXE1";

#[derive(Serialize, Deserialize, Debug, PartialEq)]
pub struct Payload {
    /// The leap-elab binary that runs the program (`run-program`).
    pub runtime: String,
    /// The toolchain dependency set's key, in hexadecimal.
    pub toolchain: String,
    /// The module whose `main` the program runs.
    pub root: String,
    /// The program's dependency set's `modules.txt`: the toolchain set's modules, then the program's.
    pub modules: String,
    /// The number of its first modules that are the set the workspace's own modules were built over (`Layers::base`).
    pub base: usize,
}

/// `bytes` followed by `payload`, as a program executable has them.
pub fn append(bytes: &mut Vec<u8>, payload: &Payload) {
    let json = serde_json::to_vec(payload).expect("encode an executable's payload");
    bytes.extend_from_slice(&json);
    bytes.extend_from_slice(&(json.len() as u64).to_le_bytes());
    bytes.extend_from_slice(MAGIC);
}

/// The payload of the program executable `file`.
pub fn read(file: &Path) -> Result<Payload, String> {
    let bytes = std::fs::read(file).map_err(|e| format!("{}: {e}", file.display()))?;
    payload(&bytes).ok_or_else(|| format!("{}: not a program executable leap built", file.display()))
}

fn payload(bytes: &[u8]) -> Option<Payload> {
    let rest = bytes.strip_suffix(MAGIC)?;
    let (rest, len) = rest.split_at_checked(rest.len().checked_sub(8)?)?;
    let len = usize::try_from(u64::from_le_bytes(len.try_into().ok()?)).ok()?;
    let json = rest.get(rest.len().checked_sub(len)?..)?;
    serde_json::from_slice(json).ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_payload_reads_back_from_after_the_launcher() {
        let p = Payload { runtime: "/opt/leap/leap-elab".into(), toolchain: "ab".repeat(32), root: "Main".into(),
            modules: "Init 00\nMain 11\n".into(), base: 1 };
        let mut bytes = b"\x7fELF launcher bytes".to_vec();
        append(&mut bytes, &p);
        assert_eq!(payload(&bytes), Some(p));
        assert_eq!(payload(b"\x7fELF launcher bytes"), None);
    }
}
