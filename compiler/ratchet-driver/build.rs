fn main() {
    // librustc_driver and libLLVM live in the pinned nightly sysroot;
    // make sure the linker searches there.
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    if let Ok(out) = std::process::Command::new(rustc)
        .args(["--print", "sysroot"])
        .output()
    {
        let sysroot = String::from_utf8_lossy(&out.stdout).trim().to_string();
        println!("cargo:rustc-link-search=native={sysroot}/lib");
        println!(
            "cargo:rustc-link-search=native={sysroot}/lib/rustlib/x86_64-unknown-linux-gnu/lib"
        );
    }
}
