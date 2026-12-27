//! Hash the ratchet-derive expander source at compile time
//! so the frontend's derive-expansion cache key changes
//! exactly when the expander code does (no manual version
//! bump discipline to forget).

use std::io::Read;

fn main() {
    let manifest = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    let derive_src = std::path::Path::new(&manifest)
        .join("../../crates/ratchet-derive/src/lib.rs");
    println!("cargo:rerun-if-changed={}", derive_src.display());
    let mut buf = Vec::new();
    let hash = match std::fs::File::open(&derive_src).and_then(|mut f| f.read_to_end(&mut buf)) {
        Ok(_) => {
            // FNV-1a 64; build-time only, input is our source.
            let mut h: u64 = 0xcbf2_9ce4_8422_2325;
            for b in &buf {
                h ^= *b as u64;
                h = h.wrapping_mul(0x0000_0100_0000_01b3);
            }
            h
        }
        Err(_) => 0,
    };
    println!("cargo:rustc-env=RATCHET_EXPANDER_HASH={hash:016x}");
}
