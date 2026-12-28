//! Fast non-cryptographic hashing (fxhash-style, as used by
//! rustc): rotate-xor-multiply over 8-byte chunks. Used for
//! cache keys, file/source fingerprints, and HashMap/HashSet
//! in hot paths, replacing byte-at-a-time FNV-1a and SipHash.
//! Not suitable where adversarial inputs matter; cache keys
//! here are over the user's own model sources, the same trust
//! level as the previous FNV-1a keys.

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

const SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;

/// Process id for temp-file uniqueness. Wasm targets have
/// no pids (`std::process::id` panics there); a constant is
/// fine because the temp names also carry atomic counters
/// and a wasm instance is single-process by construction.
pub fn process_id() -> u32 {
    #[cfg(target_arch = "wasm32")]
    {
        0
    }
    #[cfg(not(target_arch = "wasm32"))]
    {
        std::process::id()
    }
}

#[derive(Clone, Default)]
pub struct FastHasher {
    hash: u64,
    // Tail bytes not yet forming a full 8-byte chunk, so
    // incremental writes hash the same as one large write.
    tail: [u8; 8],
    tail_len: usize,
}

impl FastHasher {
    pub fn new() -> Self {
        Self::default()
    }

    #[inline]
    fn add(&mut self, word: u64) {
        self.hash = (self.hash.rotate_left(5) ^ word).wrapping_mul(SEED);
    }

    pub fn write_bytes(&mut self, mut bytes: &[u8]) {
        if self.tail_len > 0 {
            let need = 8 - self.tail_len;
            let take = need.min(bytes.len());
            self.tail[self.tail_len..self.tail_len + take].copy_from_slice(&bytes[..take]);
            self.tail_len += take;
            bytes = &bytes[take..];
            if self.tail_len == 8 {
                let word = u64::from_le_bytes(self.tail);
                self.add(word);
                self.tail_len = 0;
            } else {
                return;
            }
        }
        let mut chunks = bytes.chunks_exact(8);
        for c in &mut chunks {
            self.add(u64::from_le_bytes(c.try_into().unwrap()));
        }
        let rem = chunks.remainder();
        if !rem.is_empty() {
            self.tail[..rem.len()].copy_from_slice(rem);
            self.tail_len = rem.len();
        }
    }

    pub fn write_str(&mut self, s: &str) {
        self.write_bytes(s.as_bytes());
        // Length separator so ("ab","c") != ("a","bc") when
        // hashing field sequences.
        self.add(s.len() as u64);
    }

    pub fn write_u64(&mut self, v: u64) {
        self.add(v);
    }

    pub fn finish(&self) -> u64 {
        let mut h = self.clone();
        if h.tail_len > 0 {
            let mut buf = [0u8; 8];
            buf[..h.tail_len].copy_from_slice(&h.tail[..h.tail_len]);
            // Include tail length so trailing zero bytes differ.
            h.add(u64::from_le_bytes(buf) ^ (h.tail_len as u64).rotate_left(32));
        }
        h.hash
    }
}

impl Hasher for FastHasher {
    #[inline]
    fn finish(&self) -> u64 {
        FastHasher::finish(self)
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        self.write_bytes(bytes);
    }
    #[inline]
    fn write_u8(&mut self, n: u8) {
        self.add(n as u64);
    }
    #[inline]
    fn write_u16(&mut self, n: u16) {
        self.add(n as u64);
    }
    #[inline]
    fn write_u32(&mut self, n: u32) {
        self.add(n as u64);
    }
    #[inline]
    fn write_u64(&mut self, n: u64) {
        self.add(n);
    }
    #[inline]
    fn write_usize(&mut self, n: usize) {
        self.add(n as u64);
    }
    #[inline]
    fn write_i8(&mut self, n: i8) {
        self.add(n as u64);
    }
    #[inline]
    fn write_i16(&mut self, n: i16) {
        self.add(n as u64);
    }
    #[inline]
    fn write_i32(&mut self, n: i32) {
        self.add(n as u64);
    }
    #[inline]
    fn write_i64(&mut self, n: i64) {
        self.add(n as u64);
    }
    #[inline]
    fn write_isize(&mut self, n: isize) {
        self.add(n as u64);
    }
}

pub type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FastHasher>>;
pub type FastSet<K> = HashSet<K, BuildHasherDefault<FastHasher>>;

/// One-shot hash of a byte slice.
pub fn fast_hash(bytes: &[u8]) -> u64 {
    let mut h = FastHasher::new();
    h.write_bytes(bytes);
    h.finish()
}

pub fn fast_hash_str(s: &str) -> u64 {
    fast_hash(s.as_bytes())
}
