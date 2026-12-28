//! Hash the ratchet-derive expander source at compile time
//! so the frontend's derive-expansion cache key changes
//! exactly when the expander code does (no manual version
//! bump discipline to forget).
//!
//! Also stamps the binary version: release version from
//! RATCHET_RELEASE_VERSION (set by the release workflow
//! from the tag) or CARGO_PKG_VERSION, plus the git hash
//! from RATCHET_GIT_HASH or `git rev-parse`. The version
//! is printed by `--version` and included in the emit
//! manifest version, so a frontend upgrade never takes
//! the manifest fast path with stale output.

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

    println!("cargo:rerun-if-env-changed=RATCHET_RELEASE_VERSION");
    println!("cargo:rerun-if-env-changed=RATCHET_GIT_HASH");
    let version = std::env::var("RATCHET_RELEASE_VERSION")
        .ok()
        .filter(|v| !v.trim().is_empty())
        .unwrap_or_else(|| std::env::var("CARGO_PKG_VERSION").unwrap());
    let git_hash = std::env::var("RATCHET_GIT_HASH")
        .ok()
        .filter(|v| !v.trim().is_empty())
        .or_else(|| {
            let out = std::process::Command::new("git")
                .args(["rev-parse", "--short=12", "HEAD"])
                .current_dir(&manifest)
                .output()
                .ok()?;
            if !out.status.success() {
                return None;
            }
            let s = String::from_utf8(out.stdout).ok()?;
            let s = s.trim().to_string();
            (!s.is_empty()).then_some(s)
        })
        .unwrap_or_else(|| "unknown".to_string());
    // Rebuild when HEAD moves so the stamp stays honest.
    let git_head = std::path::Path::new(&manifest).join("../../.git/HEAD");
    if git_head.exists() {
        println!("cargo:rerun-if-changed={}", git_head.display());
    }
    println!("cargo:rustc-env=RATCHET_RELEASE_VERSION={}", version.trim());
    let git_hash = git_hash.trim();
    let git_hash = &git_hash[..git_hash.len().min(12)];
    println!("cargo:rustc-env=RATCHET_GIT_HASH={git_hash}");
}
