use std::process::Command;

fn usage() -> ! {
    eprintln!("usage: cargo ratchet <emit|run|emit-tree|run-tree|check> <model.rs> <out_dir> [extra.rs]");
    eprintln!("       cargo ratchet test <model.rs> <out_dir> [extra.rs]   (alias for run)");
    eprintln!("       cargo ratchet build <model.rs> <out_dir> [extra.rs]  (alias for emit)");
    std::process::exit(2);
}

fn main() {
    let mut args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("ratchet") {
        args.remove(0);
    }
    if args.is_empty() || matches!(args[0].as_str(), "-h" | "--help" | "help") {
        usage();
    }
    match args[0].as_str() {
        "test" => args[0] = "run".to_string(),
        "build" => args[0] = "emit".to_string(),
        _ => {}
    }
    let exe = std::env::current_exe().expect("current exe");
    let dir = exe.parent().expect("exe dir");
    let frontend = dir.join("ratchet-frontend");
    let status = Command::new(&frontend)
        .args(&args)
        .status()
        .unwrap_or_else(|e| {
            eprintln!("error: cannot run {}: {e}", frontend.display());
            std::process::exit(1);
        });
    if !status.success() {
        std::process::exit(status.code().unwrap_or(1));
    }
}
