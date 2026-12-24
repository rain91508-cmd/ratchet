//! Transform one tier-3 CL source file to synth CL:
//! `cargo run -p ratchet-autosynth --example transform --
//! <in.rs> [out.rs] [report.md] [--comb-delay-fallback]`.
//! Without output paths, source goes to stdout and the
//! obligations/delta report to stderr.

use ratchet_autosynth::transform::transform_source;
use ratchet_autosynth::AutoConfig;

fn main() {
    let mut args: Vec<String> = Vec::new();
    let mut config = AutoConfig::default();
    for arg in std::env::args().skip(1) {
        if arg == "--comb-delay-fallback" {
            config.allow_comb_delay_fallback = true;
        } else {
            args.push(arg);
        }
    }
    if args.is_empty() || args.len() > 3 {
        eprintln!("usage: transform <in.rs> [out.rs] [report.md] [--comb-delay-fallback]");
        std::process::exit(2);
    }
    let source = std::fs::read_to_string(&args[0]).unwrap_or_else(|e| {
        eprintln!("{}: {e}", args[0]);
        std::process::exit(1);
    });
    match transform_source(&args[0], &source, &config) {
        Ok(out) => {
            if let Some(path) = args.get(1) {
                std::fs::write(path, &out.source).expect("write transformed source");
            } else {
                print!("{}", out.source);
            }
            if let Some(path) = args.get(2) {
                std::fs::write(path, out.report.render_markdown())
                    .expect("write report");
            } else {
                eprint!("{}", out.report.render_markdown());
            }
        }
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(1);
        }
    }
}
