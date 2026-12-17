#![forbid(unsafe_code)]

use lean_rt::obj::Obj;
use lean_rt::region::{Compactor, RegionArena};
use leap_sys::process;
use std::fs::File;
use std::io::{Read, Write};
use std::path::Path;

fn write_section(path: &Path, a: &str, b: &str) -> (File, usize) {
    let pair = Obj::ctor(0, [Obj::string(a), Obj::string(b)], 0);
    Compactor::new(0x5a5b_1000_0000, Vec::new())
        .save(path, pair.borrow(), &mut |_| unreachable!(), None)
        .unwrap();
    drop(pair);
    let file = File::open(path).unwrap();
    let len = file.metadata().unwrap().len() as usize;
    (file, len)
}

fn make_payload(tag: &[u8], seed: u8, len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    for (i, b) in out.iter_mut().enumerate() {
        *b = seed.wrapping_add((i & 0xff) as u8) ^ ((i >> 8) as u8);
    }
    out[..tag.len()].copy_from_slice(tag);
    out
}

fn write_payload(path: &Path, data: &[u8]) -> File {
    std::fs::write(path, data).unwrap();
    File::open(path).unwrap()
}

fn child_check(cond: bool, code: i32, msg: &str) {
    if !cond {
        let _ = writeln!(std::io::stderr(), "region_arena_fork child failed ({code}): {msg}");
        let _ = std::io::stderr().flush();
        process::exit_now(code);
    }
}

/// Run in a dedicated integration test binary so `fork()` executes with no sibling test threads.
///
/// Verifies that after `fork()`, neither child can overwrite inherited ranges or compete with
/// the parent or sibling children for offsets in either a section (`append_section`) or byte
/// (`append_bytes`) `RegionArena`, while inherited reads stay byte-identical and parent appends
/// continue to work cleanly.
#[test]
fn forked_children_cannot_write_inherited_region_arenas() {
    let dir = std::env::temp_dir().join(format!("leap-region-arena-fork-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    // Distinct compacted `.olean` sections for initial, parent post-fork, and two child attempts.
    let (sec_init_f, sec_init_len) =
        write_section(&dir.join("sec_init.olean"), "init-section-alpha", "init-section-beta");
    let (sec_parent_f, sec_parent_len) =
        write_section(&dir.join("sec_parent.olean"), "parent-post-fork-one", "parent-post-fork-two");
    let (sec_child1_f, sec_child1_len) =
        write_section(&dir.join("sec_child1.olean"), "child1-must-not-write", "child1-payload");
    let (sec_child2_f, sec_child2_len) =
        write_section(&dir.join("sec_child2.olean"), "child2-must-not-write", "child2-payload");

    // Multi-page raw byte payloads (> 2 pages each) for `append_bytes`.
    let bytes_init = make_payload(b"INIT-BYTES-PAYLOAD", 0x11, 9_000);
    let bytes_parent = make_payload(b"PARENT-POST-FORK!!", 0x22, 9_000);
    let bytes_child1 = make_payload(b"CHILD1-OVERWRITE!!", 0xa1, 9_000);
    let bytes_child2 = make_payload(b"CHILD2-OVERWRITE!!", 0xb2, 9_000);
    let bytes_init_f = write_payload(&dir.join("bytes_init.bin"), &bytes_init);
    let bytes_parent_f = write_payload(&dir.join("bytes_parent.bin"), &bytes_parent);
    let bytes_child1_f = write_payload(&dir.join("bytes_child1.bin"), &bytes_child1);
    let bytes_child2_f = write_payload(&dir.join("bytes_child2.bin"), &bytes_child2);

    // Prepopulate both arenas in the parent before forking.
    let mut sec_arena = RegionArena::open(&dir, 0x5a60_0000_0000, 1 << 24).unwrap();
    let mut byte_arena = RegionArena::open_bytes(&dir, 0x5a61_0000_0000, 1 << 24).unwrap();
    assert!(sec_arena.is_owner());
    assert!(byte_arena.is_owner());

    let init_reg = sec_arena
        .append_section(&sec_init_f, 0, sec_init_len, &[1u8; 32])
        .unwrap()
        .expect("parent initial append_section");
    let init_slice = byte_arena
        .append_bytes(&bytes_init_f, 0, bytes_init.len())
        .unwrap()
        .expect("parent initial append_bytes");

    assert_eq!(init_reg.root().field(0).str(), "init-section-alpha");
    assert_eq!(init_reg.root().field(1).str(), "init-section-beta");
    assert_eq!(init_slice, bytes_init.as_slice());

    let used_sec_before = sec_arena.used_range().expect("non-empty section arena").size();
    let used_bytes_before = byte_arena.used_range().expect("non-empty byte arena").size();

    // Fork two sibling children and synchronize across two phases:
    //   Phase 1: both children verify inherited reads and attempt writes to both arenas.
    //   Parent : appends distinct post-fork payloads to both arenas and verifies both old and new data.
    //   Phase 2: both children attempt writes again and re-verify inherited reads remain byte-identical.
    let child_inputs = [
        (&sec_child1_f, sec_child1_len, [11u8; 32], &bytes_child1_f, bytes_child1.len()),
        (&sec_child2_f, sec_child2_len, [12u8; 32], &bytes_child2_f, bytes_child2.len()),
    ];
    let mut children = Vec::with_capacity(2);
    for (idx, (c_sec_f, c_sec_len, c_hash, c_bytes_f, c_bytes_len)) in child_inputs.iter().enumerate() {
        let (p1_read, mut p1_write) = std::io::pipe().unwrap();
        let (mut p2_read, p2_write) = std::io::pipe().unwrap();
        if let Some((pid, _pidfd)) = process::fork_child_pidfd("testing RegionArena fork isolation").unwrap() {
            drop(p1_write);
            drop(p2_read);
            children.push((pid, p1_read, p2_write));
            continue;
        }
        drop(p1_read);
        drop(p2_write);
        for &(other_pid, _, _) in &children {
            let _ = other_pid;
        }
        // Drop inherited pipe ends from earlier siblings.
        children.clear();

        // Phase 1 in child: verify non-ownership and inherited reads before attempting writes.
        child_check(!sec_arena.is_owner(), 8, "child must not own section arena");
        child_check(!byte_arena.is_owner(), 9, "child must not own byte arena");
        child_check(init_reg.root().field(0).str() == "init-section-alpha", 10, "phase1 init_reg[0]");
        child_check(init_reg.root().field(1).str() == "init-section-beta", 11, "phase1 init_reg[1]");
        child_check(init_slice == bytes_init.as_slice(), 12, "phase1 init_slice");

        let sec_attempt = sec_arena.append_section(c_sec_f, 0, *c_sec_len, c_hash).unwrap();
        child_check(sec_attempt.is_none(), 13, "phase1 child append_section must return None");
        let bytes_attempt = byte_arena.append_bytes(c_bytes_f, 0, *c_bytes_len).unwrap();
        child_check(bytes_attempt.is_none(), 14, "phase1 child append_bytes must return None");

        child_check(
            sec_arena.used_range().map(|r| r.size()) == Some(used_sec_before),
            15,
            "phase1 section used_range changed in child",
        );
        child_check(
            byte_arena.used_range().map(|r| r.size()) == Some(used_bytes_before),
            16,
            "phase1 byte used_range changed in child",
        );

        let _ = p1_write.write_all(&[idx as u8]);
        let mut go = [0u8; 1];
        child_check(p2_read.read_exact(&mut go).is_ok(), 17, "wait for parent phase2 signal");

        // Phase 2 in child: after parent appended post-fork data, attempt writes again and re-check inherited data.
        let sec_attempt2 = sec_arena.append_section(c_sec_f, 0, *c_sec_len, c_hash).unwrap();
        child_check(sec_attempt2.is_none(), 18, "phase2 child append_section must return None");
        let bytes_attempt2 = byte_arena.append_bytes(c_bytes_f, 0, *c_bytes_len).unwrap();
        child_check(bytes_attempt2.is_none(), 19, "phase2 child append_bytes must return None");

        child_check(init_reg.root().field(0).str() == "init-section-alpha", 20, "phase2 init_reg[0]");
        child_check(init_reg.root().field(1).str() == "init-section-beta", 21, "phase2 init_reg[1]");
        child_check(init_slice == bytes_init.as_slice(), 22, "phase2 init_slice");
        process::exit_now(0);
    }

    // Wait for both sibling children to finish Phase 1 (including their attempted writes).
    let mut ready = [0u8; 1];
    for (_, p1_read, _) in &mut children {
        p1_read.read_exact(&mut ready).expect("child phase1 completion");
    }

    // Parent appends post-fork data to both arenas while both children are alive.
    let parent_reg = sec_arena
        .append_section(&sec_parent_f, 0, sec_parent_len, &[2u8; 32])
        .unwrap()
        .expect("parent post-fork append_section");
    let parent_slice = byte_arena
        .append_bytes(&bytes_parent_f, 0, bytes_parent.len())
        .unwrap()
        .expect("parent post-fork append_bytes");

    assert!(parent_reg.begin >= init_reg.begin + used_sec_before);
    assert!(parent_slice.as_ptr() as usize >= init_slice.as_ptr() as usize + used_bytes_before);
    assert!(sec_arena.used_range().unwrap().size() > used_sec_before);
    assert!(byte_arena.used_range().unwrap().size() > used_bytes_before);

    assert_eq!(init_reg.root().field(0).str(), "init-section-alpha");
    assert_eq!(init_reg.root().field(1).str(), "init-section-beta");
    assert_eq!(parent_reg.root().field(0).str(), "parent-post-fork-one");
    assert_eq!(parent_reg.root().field(1).str(), "parent-post-fork-two");
    assert_eq!(init_slice, bytes_init.as_slice());
    assert_eq!(parent_slice, bytes_parent.as_slice());

    // Release both children for Phase 2 and verify clean exit.
    for (_, _, p2_write) in &mut children {
        p2_write.write_all(b"G").expect("signal child phase2");
    }
    for (pid, _, _) in children {
        let status = process::wait(pid).expect("wait for child");
        assert_eq!(status, 0, "child {pid} exited with non-zero status {status:#x}");
    }

    // Final parent integrity check after both children completed Phase 2 and exited.
    assert_eq!(init_reg.root().field(0).str(), "init-section-alpha");
    assert_eq!(init_reg.root().field(1).str(), "init-section-beta");
    assert_eq!(parent_reg.root().field(0).str(), "parent-post-fork-one");
    assert_eq!(parent_reg.root().field(1).str(), "parent-post-fork-two");
    assert_eq!(init_slice, bytes_init.as_slice());
    assert_eq!(parent_slice, bytes_parent.as_slice());

    std::fs::remove_dir_all(&dir).unwrap();
}
