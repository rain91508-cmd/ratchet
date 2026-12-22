//! G2 safety discharge over the stdlib corpus: per-component
//! verdict table (auto-invariant induction + obligation
//! safety under invariant; per-class attribution on SAT;
//! BMC reachability check on SAT-under-invariant).
use ratchet_formal::corpus::*;
use ratchet_formal::smt::{check_both, Expr, Query};
use std::time::Instant;

fn verdict(r: &ratchet_formal::smt::SolverResult) -> &'static str {
    if r.is_unsat() {
        "UNSAT"
    } else if r.is_sat() {
        "SAT"
    } else {
        "UNKNOWN"
    }
}

fn main() {
    let only: Vec<String> = std::env::args().skip(1).collect();
    for entry in STDLIB_CORPUS {
        if !only.is_empty() && !only.iter().any(|n| n == entry.name) {
            continue;
        }
        let t0 = Instant::now();
        let enc = match encode_corpus_entry(entry) {
            Ok(e) => e,
            Err(e) => {
                println!("{} REFUSED {e}", entry.name);
                continue;
            }
        };
        let ts = &enc.ts;
        let inv = ts.auto_invariant.clone().unwrap_or(Expr::Bool(true));
        let bad = ts.obligations_bad();
        if ts.obligations.is_empty() {
            // Still discharge the auto-invariant.
            let (base, step) = ts.prove_invariant(&inv);
            println!(
                "{} NO-OBLIGATIONS inv-base {} ({:.3}/{:.3}s) inv-step {} ({:.3}/{:.3}s) total {:.1}s",
                entry.name,
                verdict(&base.0),
                base.0.elapsed.as_secs_f64(),
                base.1.elapsed.as_secs_f64(),
                verdict(&step.0),
                step.0.elapsed.as_secs_f64(),
                step.1.elapsed.as_secs_f64(),
                t0.elapsed().as_secs_f64()
            );
            continue;
        }
        let proof = ts.prove_safety(&inv, &bad);
        println!(
            "{} classes={:?} {} total {:.1}s",
            entry.name,
            ts.obligation_classes(),
            proof.summary(),
            t0.elapsed().as_secs_f64()
        );
        if proof.safety.0.is_sat() {
            // Per-class attribution under the invariant.
            for (class, expr) in &ts.obligations {
                let mut q = Query::new();
                ts.unroll_tick(&mut q, 0);
                q.assert(ts.state_at(&inv, 0));
                q.assert(ts.at_cycle(expr, 0));
                let (z, c) = check_both(&q);
                println!(
                    "  class {class}: {} (z3 {:.3}s cvc5 {:.3}s)",
                    verdict(&z),
                    z.elapsed.as_secs_f64(),
                    c.elapsed.as_secs_f64()
                );
            }
            // Reachability from init, bounded.
            let (z, c) = ts.bmc(6, &bad);
            println!(
                "  BMC-6 obligations: {} (z3 {:.3}s cvc5 {:.3}s)",
                verdict(&z),
                z.elapsed.as_secs_f64(),
                c.elapsed.as_secs_f64()
            );
        }
    }
}
