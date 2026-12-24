// Throwaway re-verification census: hash every discharge input
// of every corpus encoding + StorageManager fixture.
use ratchet_formal::corpus::{encode_corpus_entry, STDLIB_CORPUS};
use ratchet_formal::{encode, EncodeConfig, Encoded};

fn hash(s: &str) -> String {
    // FNV-1a 64
    let mut h: u64 = 0xcbf29ce484222325;
    for b in s.as_bytes() {
        h ^= *b as u64;
        h = h.wrapping_mul(0x100000001b3);
    }
    format!("{h:016x}")
}

fn report(name: &str, enc: &Encoded) {
    let ts = &enc.ts;
    println!(
        "{name} ts={} step={} oblig={} invariant={} props={} assumes={} covers={} contracts={} sites={} methods={} dag={} ghost={} faults={}",
        hash(&format!("{:?}", ts)),
        ts.step.len(),
        hash(&format!("{:?}", ts.obligations)),
        hash(&format!("{:?}", enc.invariant)),
        hash(&format!("{:?}", enc.props)),
        hash(&format!("{:?}", enc.assumes)),
        hash(&format!("{:?}", enc.covers)),
        hash(&format!("{:?}", enc.contracts)),
        hash(&format!("{:?}", enc.caller_sites)),
        hash(&format!("{:?}", enc.methods)),
        hash(&format!("{:?}", enc.schedule_dag)),
        hash(&format!("{:?}", enc.ghost_leaves)),
        hash(&format!("{:?}", enc.action_faults)),
    );
}

fn main() {
    for entry in STDLIB_CORPUS {
        match encode_corpus_entry(entry) {
            Ok(enc) => report(entry.name, &enc),
            Err(e) => println!("{} REFUSED {}", entry.name, hash(&e)),
        }
    }
    let src = include_str!("../tests/corpus/storage_manager.rs");
    let cfg = EncodeConfig::new("StorageManager")
        .type_param("T", "u64")
        .const_param("DEPTH", 4)
        .const_param("NUM_THREADS", 1)
        .const_param("MAX_ALLOCS", 1)
        .const_param("MAX_INSERTS", 1)
        .const_param("MAX_SQUASHES", 1)
        .const_param("MAX_RELEASES", 1)
        .const_param("MAX_POPS", 1)
        .const_param("MAX_CLEARS", 1)
        .const_param("MAX_RESETS", 1)
        .const_param("MAX_WRITE_ENTRIES", 1)
        .const_param("MAX_PEEK_ADVANCES", 1)
        .bool_param("SUPPORT_SQUASH_AT_IDX", false)
        .bool_param("ENABLE_PEEK_PORT", false)
        .order_before("alloc", "insert_after")
        .order_before("insert_after", "push_back")
        .order_before("push_back", "count")
        .order_before("push_back", "is_full")
        .order_before("insert_after", "get_by_index");
    match encode(&[src], &cfg) {
        Ok(enc) => report("StorageManager", &enc),
        Err(e) => println!("StorageManager REFUSED {}", hash(&e)),
    }
}
