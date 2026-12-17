fn main() {
    println!("cargo:rerun-if-changed=src/allocator.c");
    println!("cargo:rerun-if-changed=src/profile.c");
    let mimalloc = std::env::var_os("DEP_MIMALLOC_INCLUDE_DIR").expect("mimalloc headers");
    cc::Build::new()
        .include(mimalloc)
        .file("src/allocator.c")
        .file("src/profile.c")
        .compile("leap_build_allocator");
}
