use std::{fs, path::Path};
fn main() {
    fn hash_dir(path: &Path, h: &mut u64) {
        let mut paths: Vec<_> = fs::read_dir(path)
            .unwrap()
            .map(|e| e.unwrap().path())
            .collect();
        paths.sort();
        for path in paths {
            if path.is_dir() {
                hash_dir(&path, h);
            } else if path.extension().is_some_and(|e| e == "rs") {
                println!("cargo:rerun-if-changed={}", path.display());
                for b in fs::read(&path).unwrap() {
                    *h = (*h ^ b as u64).wrapping_mul(0x100000001b3);
                }
            }
        }
    }
    println!("cargo:rerun-if-changed=src");
    let mut h = 0xcbf29ce484222325;
    hash_dir(Path::new("src"), &mut h);
    println!("cargo:rustc-env=KERNEL_BASE_ABI={h:016x}");
}
