#![forbid(unsafe_code)]

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// Run in a separate test binary so the build worker forks without other tests running.
#[test]
fn child_heap_grows_across_arenas() {
    use leap_sys::process;
    if let Some((pid, _pidfd)) = process::fork_child_pidfd("testing heap growth").unwrap() {
        assert_eq!(process::wait(pid).unwrap(), 0);
        return;
    }
    leap_sys::allocator::after_fork();
    // Keep more than 8 GiB reserved, touching only one byte per allocation.
    let mut blocks = Vec::new();
    for _ in 0..144 {
        let mut block = Vec::<u8>::new();
        if block.try_reserve_exact(64 << 20).is_err() {
            process::exit_now(1);
        }
        block.push(1);
        blocks.push(block);
    }
    std::hint::black_box(&blocks);
    process::exit_now(0)
}
