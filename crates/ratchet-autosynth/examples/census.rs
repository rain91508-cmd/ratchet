//! Phase 0 census tool: `cargo run -p ratchet-autosynth
//! --example census -- <label>=<path> [...]` where each path
//! is a `.rs` file or a directory censused recursively.
//! Prints the per-class counts table per corpus; `--sites`
//! also lists every site.

use ratchet_autosynth::{census_dir, census_paths};
use std::path::PathBuf;

fn main() {
    let mut show_sites = false;
    let mut corpora: Vec<(String, PathBuf)> = Vec::new();
    for arg in std::env::args().skip(1) {
        if arg == "--sites" {
            show_sites = true;
        } else if let Some((label, path)) = arg.split_once('=') {
            corpora.push((label.to_string(), PathBuf::from(path)));
        } else {
            eprintln!("usage: census [--sites] <label>=<path> [...]");
            std::process::exit(2);
        }
    }
    if corpora.is_empty() {
        eprintln!("usage: census [--sites] <label>=<path> [...]");
        std::process::exit(2);
    }
    for (label, path) in &corpora {
        let report = if path.is_dir() {
            census_dir(label, path)
        } else {
            census_paths(label, std::slice::from_ref(path))
        };
        match report {
            Ok(report) => {
                print!("{}", report.render_markdown());
                if show_sites {
                    for site in &report.sites {
                        println!(
                            "- {} {} [{}] {}",
                            site.class.name(),
                            site.location,
                            site.context,
                            site.detail
                        );
                    }
                }
                println!();
            }
            Err(e) => {
                eprintln!("{e}");
                std::process::exit(1);
            }
        }
    }
}
