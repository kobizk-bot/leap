//! The format of a program executable `leap build` makes: the bytes of `leap-launch`, then its payload as JSON, the
//! payload's length (u64, little-endian), then [`MAGIC`]. The payload names the runtime that runs the program, the
//! toolchain dependency set the program was built over (its `DependencySet::key`), the program's root module and its
//! dependency set's `modules.txt` and base layer. `leap-launch` and leap-elab both read it from this one definition.
use serde::{Deserialize, Serialize};
use std::io::{Read, Seek, SeekFrom};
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
#[allow(dead_code)]
pub fn append(bytes: &mut Vec<u8>, payload: &Payload) {
    let json = serde_json::to_vec(payload).expect("encode an executable's payload");
    bytes.extend_from_slice(&json);
    bytes.extend_from_slice(&(json.len() as u64).to_le_bytes());
    bytes.extend_from_slice(MAGIC);
}

/// Read the appended payload of `file` if present, inspecting only its trailer first so plain binaries
/// without a payload pay O(1) I/O.
pub fn try_read(file: &Path) -> Result<Option<Payload>, String> {
    let mut f = std::fs::File::open(file).map_err(|e| format!("{}: {e}", file.display()))?;
    let file_len = f.metadata().map_err(|e| format!("{}: {e}", file.display()))?.len();
    if file_len < 16 {
        return Ok(None);
    }
    f.seek(SeekFrom::End(-16)).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut tail = [0u8; 16];
    f.read_exact(&mut tail).map_err(|e| format!("{}: {e}", file.display()))?;
    if &tail[8..16] != MAGIC {
        return Ok(None);
    }
    let len = u64::from_le_bytes(tail[0..8].try_into().unwrap());
    let Some(start) = file_len.checked_sub(16).and_then(|n| n.checked_sub(len)) else {
        return Ok(None);
    };
    let Ok(len_usize) = usize::try_from(len) else {
        return Ok(None);
    };
    f.seek(SeekFrom::Start(start)).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut json = vec![0u8; len_usize];
    f.read_exact(&mut json).map_err(|e| format!("{}: {e}", file.display()))?;
    Ok(serde_json::from_slice(&json).ok())
}

/// The payload of the program executable `file`.
#[allow(dead_code)]
pub fn read(file: &Path) -> Result<Payload, String> {
    try_read(file)?.ok_or_else(|| format!("{}: not a program executable leap built", file.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn payload(bytes: &[u8]) -> Option<Payload> {
        let rest = bytes.strip_suffix(MAGIC)?;
        let (rest, len) = rest.split_at_checked(rest.len().checked_sub(8)?)?;
        let len = usize::try_from(u64::from_le_bytes(len.try_into().ok()?)).ok()?;
        let json = rest.get(rest.len().checked_sub(len)?..)?;
        serde_json::from_slice(json).ok()
    }

    #[test]
    fn a_payload_reads_back_from_after_the_launcher() {
        let p = Payload { runtime: "/opt/leap/leap-elab".into(), toolchain: "ab".repeat(32), root: "Main".into(),
            modules: "Init 00\nMain 11\n".into(), base: 1 };
        let mut bytes = b"\x7fELF launcher bytes".to_vec();
        append(&mut bytes, &p);
        assert_eq!(payload(&bytes), Some(p));
        assert_eq!(payload(b"\x7fELF launcher bytes"), None);
    }

    #[test]
    fn try_read_distinguishes_plain_and_payload_files() {
        let dir = std::env::temp_dir().join(format!("leap-format-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let plain = dir.join("plain");
        std::fs::write(&plain, b"\x7fELF plain launcher binary with no trailer").unwrap();
        assert_eq!(try_read(&plain).unwrap(), None);

        let short = dir.join("short");
        std::fs::write(&short, b"tiny").unwrap();
        assert_eq!(try_read(&short).unwrap(), None);

        let prog = dir.join("prog");
        let p = Payload { runtime: "/opt/leap/leap-elab".into(), toolchain: "cd".repeat(32), root: "Main".into(),
            modules: "Init 00\nMain 11\n".into(), base: 1 };
        let mut bytes = b"\x7fELF launcher bytes".to_vec();
        append(&mut bytes, &p);
        std::fs::write(&prog, &bytes).unwrap();
        assert_eq!(try_read(&prog).unwrap(), Some(p));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
