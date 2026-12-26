mod check;
mod codegen;
mod hash;
mod layouts;
mod model;
mod parse_cache;
mod stub;
mod types;

use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

fn usage() -> ! {
    eprintln!("usage: ratchet-frontend emit <model.rs> <out_dir> [extra.rs]");
    eprintln!("       ratchet-frontend run  <model.rs> <out_dir> [extra.rs]");
    eprintln!("       ratchet-frontend emit-tree <lib.rs> <out_dir>");
    eprintln!("       ratchet-frontend run-tree  <lib.rs> <out_dir>");
    eprintln!("       ratchet-frontend emit-tb <model.rs> <out_dir> [extra.rs]");
    eprintln!("       ratchet-frontend run-tb  <model.rs> <out_dir> [extra.rs]");
    eprintln!("       ratchet-frontend emit-tree-tb <lib.rs> <out_dir>");
    eprintln!("       ratchet-frontend run-tree-tb  <lib.rs> <out_dir>");
    eprintln!("       ratchet-frontend check <model.rs> [extra.rs]");
    std::process::exit(2);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let cmd = args.get(1).map(String::as_str).unwrap_or("");
    let model = args
        .get(2)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("../../crates/ratchet-stdlib/src/pipeline.rs"));
    let out_dir = args
        .get(3)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("/tmp/retire_m0"));
    let extra = args.get(4).map(PathBuf::from);

    let mut paths: Vec<&std::path::Path> = vec![model.as_path()];
    if let Some(e) = &extra {
        paths.push(e.as_path());
    }

    match cmd {
        "emit" => {
            let t = Instant::now();
            if let Err(e) = check::check_paths(&paths) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            if std::env::var_os("RATCHET_FRONTEND_TIMING").is_some() {
                eprintln!("timing check: {:.3}s", t.elapsed().as_secs_f64());
            }
            if let Err(e) = stub::emit_crate(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            println!("emitted {}", out_dir.display());
        }
        "emit-tb" => {
            if let Err(e) = stub::emit_crate_tb(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            println!("emitted {}", out_dir.display());
        }
        "run-tb" => {
            if let Err(e) = stub::emit_crate_tb(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            let status = Command::new("cargo")
                .arg("test")
                .current_dir(&out_dir)
                .status()
                .expect("spawn cargo test");
            if !status.success() {
                std::process::exit(status.code().unwrap_or(1));
            }
        }
        "emit-tree-tb" => {
            if let Err(e) = stub::emit_crate_tree_tb(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            println!("emitted {}", out_dir.display());
        }
        "run-tree-tb" => {
            if let Err(e) = stub::emit_crate_tree_tb(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            let status = Command::new("cargo")
                .arg("test")
                .current_dir(&out_dir)
                .status()
                .expect("spawn cargo test");
            if !status.success() {
                std::process::exit(status.code().unwrap_or(1));
            }
        }
        "emit-tree" => {
            let t = Instant::now();
            if let Err(e) = check::check_paths(&paths) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            if std::env::var_os("RATCHET_FRONTEND_TIMING").is_some() {
                eprintln!("timing check: {:.3}s", t.elapsed().as_secs_f64());
            }
            if let Err(e) = stub::emit_crate_tree(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            println!("emitted {}", out_dir.display());
        }
        "check" => {
            if let Err(e) = check::check_paths(&paths) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            println!("ok");
        }
        "run-tree" => {
            if let Err(e) = stub::emit_crate_tree(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            let status = Command::new("cargo")
                .arg("test")
                .current_dir(&out_dir)
                .status()
                .expect("spawn cargo test");
            if !status.success() {
                std::process::exit(status.code().unwrap_or(1));
            }
        }
        "run" => {
            if let Err(e) = stub::emit_crate(&paths, &out_dir) {
                eprintln!("error: {e}");
                std::process::exit(1);
            }
            let status = Command::new("cargo")
                .arg("test")
                .current_dir(&out_dir)
                .status()
                .expect("spawn cargo test");
            if !status.success() {
                std::process::exit(status.code().unwrap_or(1));
            }
        }
        _ => usage(),
    }
}
