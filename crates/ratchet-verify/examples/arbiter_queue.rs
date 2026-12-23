fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut knobs = ratchet_verify::Knobs::new();
    if let Err(e) = knobs.parse_cli(&args) {
        eprintln!("{e}");
        std::process::exit(2);
    }
    let seed = knobs.get_u64("seed", 1).unwrap_or(1);
    let result = ratchet_verify::example::run_arbiter_queue(seed, knobs);
    println!("{}", result.report);
    std::process::exit(if result.passed { 0 } else { 1 });
}
