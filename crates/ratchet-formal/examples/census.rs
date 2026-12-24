//! Corpus census probe: encode every stdlib corpus entry at
//! its corpus specialization and print state/input/step
//! sizes, obligation classes, and shape count. The corpus
//! table is `ratchet_formal::corpus::STDLIB_CORPUS` (single
//! enumeration site; this example carries no second list).
//! `ONLY=<name>` restricts to one component.
use ratchet_formal::corpus::{encode_corpus_entry, STDLIB_CORPUS};

fn main() {
    let only = std::env::var("ONLY").unwrap_or_default();
    let (mut ok, mut refused) = (0usize, Vec::new());
    for entry in STDLIB_CORPUS {
        if !only.is_empty() && entry.name != only {
            continue;
        }
        eprintln!("== {}", entry.name);
        match encode_corpus_entry(entry) {
            Ok(enc) => {
                ok += 1;
                println!(
                    "OK {} state={} inputs={} step={} oblig={:?} shapes={} contracts={:?}",
                    entry.name,
                    enc.ts.state.len(),
                    enc.ts.inputs.len(),
                    enc.ts.step.len(),
                    enc.ts.obligation_classes(),
                    enc.ts.shapes.len(),
                    enc.contracts
                        .iter()
                        .map(|c| c.method.as_str())
                        .collect::<Vec<_>>()
                );
            }
            Err(e) => {
                refused.push(entry.name);
                println!("REFUSED {}: {e}", entry.name);
            }
        }
    }
    println!(
        "census: {ok}/{} encoded, refused {refused:?}",
        STDLIB_CORPUS.len()
    );
}
