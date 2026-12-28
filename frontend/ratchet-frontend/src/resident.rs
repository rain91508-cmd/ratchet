//! Resident (serve/watch) in-memory caches.
//!
//! One-shot emits pay, every time: stat+read+hash of every
//! source and generated file (manifest check), fragment
//! loads, header syn parses, expand/module/deps/meta cache
//! file reads, and write_if_changed read-backs. In serve
//! mode the process stays alive across emits, so those
//! become memos keyed by exact content hashes (or, for the
//! stat cache, by (dev, inode, mtime, len) — the same
//! trust level as cargo's fingerprint; `emit force` in the
//! serve protocol clears it).
//!
//! Everything here is gated on `enabled()`, set only by
//! the serve/watch commands, so one-shot behavior and
//! output are unchanged. Memos never change results: keys
//! are the same content hashes the disk caches use, and a
//! memo miss falls through to the existing disk path.

use crate::hash::{fast_hash, FastMap};
use std::cell::{Cell, RefCell};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::SystemTime;

/// Two-generation bounded memo: current + previous maps,
/// each capped by entries and approximate bytes. A hit in
/// the previous generation promotes into current; when
/// current fills, it becomes previous and the old previous
/// is dropped. Total size is bounded by ~2x the caps, a
/// miss falls through to the disk/recompute path, and
/// eviction never changes results (keys are exact content
/// hashes / stat tuples, as before).
pub struct BoundedMemo<K, V> {
    cur: FastMap<K, (V, usize)>,
    prev: FastMap<K, (V, usize)>,
    cur_bytes: usize,
    prev_bytes: usize,
    max_entries: usize,
    max_bytes: usize,
}

/// Cap override for tests (force eviction in a short
/// session): RATCHET_FRONTEND_MEMO_MAX_ENTRIES /
/// RATCHET_FRONTEND_MEMO_MAX_BYTES shrink every memo cap.
fn memo_caps(entries: usize, bytes: usize) -> (usize, usize) {
    let e = std::env::var("RATCHET_FRONTEND_MEMO_MAX_ENTRIES")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .map(|v| v.min(entries))
        .unwrap_or(entries)
        .max(1);
    let b = std::env::var("RATCHET_FRONTEND_MEMO_MAX_BYTES")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .map(|v| v.min(bytes))
        .unwrap_or(bytes)
        .max(1);
    (e, b)
}

impl<K, V> BoundedMemo<K, V>
where
    K: Clone + std::hash::Hash + Eq,
    V: Clone,
{
    pub fn new(max_entries: usize, max_bytes: usize) -> Self {
        let (max_entries, max_bytes) = memo_caps(max_entries, max_bytes);
        BoundedMemo {
            cur: FastMap::default(),
            prev: FastMap::default(),
            cur_bytes: 0,
            prev_bytes: 0,
            max_entries,
            max_bytes,
        }
    }

    pub fn get(&mut self, key: &K) -> Option<V> {
        if let Some((v, _)) = self.cur.get(key) {
            return Some(v.clone());
        }
        let (v, bytes) = self.prev.remove(key)?;
        self.prev_bytes = self.prev_bytes.saturating_sub(bytes);
        let out = v.clone();
        self.insert_inner(key.clone(), v, bytes);
        Some(out)
    }

    pub fn insert(&mut self, key: K, value: V, bytes: usize) {
        if bytes > self.max_bytes {
            // Single oversize entry: never stored (the
            // caller still has the value; next lookup
            // recomputes / re-reads).
            self.remove(&key);
            return;
        }
        if let Some((_, old)) = self.prev.remove(&key) {
            self.prev_bytes = self.prev_bytes.saturating_sub(old);
        }
        self.insert_inner(key, value, bytes);
    }

    fn insert_inner(&mut self, key: K, value: V, bytes: usize) {
        if let Some((_, old)) = self.cur.get(&key) {
            let old = *old;
            self.cur_bytes = self.cur_bytes.saturating_sub(old);
        } else if !self.cur.is_empty()
            && (self.cur.len() >= self.max_entries
                || self.cur_bytes.saturating_add(bytes) > self.max_bytes)
        {
            // Rotate: current becomes previous, old
            // previous is evicted wholesale.
            self.prev = std::mem::take(&mut self.cur);
            self.prev_bytes = self.cur_bytes;
            self.cur_bytes = 0;
        }
        self.cur.insert(key, (value, bytes));
        self.cur_bytes = self.cur_bytes.saturating_add(bytes);
    }

    pub fn remove(&mut self, key: &K) {
        if let Some((_, b)) = self.cur.remove(key) {
            self.cur_bytes = self.cur_bytes.saturating_sub(b);
        }
        if let Some((_, b)) = self.prev.remove(key) {
            self.prev_bytes = self.prev_bytes.saturating_sub(b);
        }
    }

    pub fn clear(&mut self) {
        self.cur.clear();
        self.prev.clear();
        self.cur_bytes = 0;
        self.prev_bytes = 0;
    }

    #[allow(dead_code)] // exercised by unit tests
    pub fn len(&self) -> usize {
        self.cur.len() + self.prev.len()
    }

    #[allow(dead_code)] // exercised by unit tests
    pub fn approx_bytes(&self) -> usize {
        self.cur_bytes + self.prev_bytes
    }
}

thread_local! {
    static ENABLED: Cell<bool> = const { Cell::new(false) };
    /// (dev, inode, mtime, len) -> content hash, for
    /// manifest/source/generated file hashing.
    static STAT_HASH: RefCell<BoundedMemo<PathBuf, (u64, u64, SystemTime, u64, u64)>> =
        RefCell::new(BoundedMemo::new(4096, 1 << 20));
    /// Source file texts by canonical path, validated by
    /// the same stat tuple.
    static SOURCE_TEXT: RefCell<BoundedMemo<PathBuf, (u64, u64, SystemTime, u64, u64, Rc<str>)>> =
        RefCell::new(BoundedMemo::new(1024, 64 << 20));
    /// write_if_changed memo: path -> (len, mtime, hash of
    /// content last known to be on disk).
    static WRITTEN: RefCell<BoundedMemo<PathBuf, (u64, SystemTime, u64)>> =
        RefCell::new(BoundedMemo::new(4096, 1 << 20));
}

pub fn set_enabled(v: bool) {
    ENABLED.with(|e| e.set(v));
}

pub fn enabled() -> bool {
    ENABLED.with(|e| e.get())
}

thread_local! {
    /// Last emit took the manifest fast path (no model
    /// built, memos cold): serve/watch warm the session
    /// before printing ready so the first edit does not
    /// pay collect/model/layouts/module-cache fill.
    static LAST_MANIFEST_HIT: Cell<bool> = const { Cell::new(false) };
}

pub fn note_manifest_hit() {
    LAST_MANIFEST_HIT.with(|e| e.set(true));
}

pub fn take_manifest_hit() -> bool {
    LAST_MANIFEST_HIT.with(|e| e.replace(false))
}

/// Drop stat-validated memos (`emit force`): next emit
/// re-reads and re-hashes everything, like a one-shot.
pub fn clear_stat_caches() {
    STAT_HASH.with(|m| m.borrow_mut().clear());
    SOURCE_TEXT.with(|m| m.borrow_mut().clear());
    WRITTEN.with(|m| m.borrow_mut().clear());
}

fn stat_key(md: &std::fs::Metadata) -> (u64, u64, SystemTime, u64) {
    #[cfg(unix)]
    let (dev, ino) = {
        use std::os::unix::fs::MetadataExt;
        (md.dev(), md.ino())
    };
    #[cfg(not(unix))]
    let (dev, ino) = (0u64, 0u64);
    (
        dev,
        ino,
        md.modified().unwrap_or(SystemTime::UNIX_EPOCH),
        md.len(),
    )
}

/// Content hash of a file, stat-cached when resident.
pub fn file_hash(path: &Path) -> Option<u64> {
    if enabled() {
        if let Ok(md) = std::fs::metadata(path) {
            let key = stat_key(&md);
            let hit = STAT_HASH.with(|m| {
                m.borrow_mut()
                    .get(&path.to_path_buf())
                    .filter(|(d, i, t, l, _)| (*d, *i, *t, *l) == key)
                    .map(|e| e.4)
            });
            if let Some(h) = hit {
                return Some(h);
            }
            let bytes = std::fs::read(path).ok()?;
            // Re-stat after read: only cache if the file
            // did not change under us.
            if let Ok(md2) = std::fs::metadata(path) {
                if stat_key(&md2) == key {
                    let h = fast_hash(&bytes);
                    STAT_HASH.with(|m| {
                        m.borrow_mut().insert(
                            path.to_path_buf(),
                            (key.0, key.1, key.2, key.3, h),
                            128,
                        );
                    });
                    return Some(h);
                }
            }
            return Some(fast_hash(&bytes));
        }
        return None;
    }
    std::fs::read(path).ok().map(|b| fast_hash(&b))
}

/// Read a source file, reusing the resident text when the
/// stat tuple is unchanged. Returns (text, content hash).
pub fn read_source(canon: &Path, path: &Path) -> Result<(Rc<str>, u64), String> {
    if enabled() {
        if let Ok(md) = std::fs::metadata(path) {
            let key = stat_key(&md);
            let hit = SOURCE_TEXT.with(|m| {
                m.borrow_mut()
                    .get(&canon.to_path_buf())
                    .filter(|(d, i, t, l, _, _)| (*d, *i, *t, *l) == key)
                    .map(|e| (e.5.clone(), e.4))
            });
            if let Some(v) = hit {
                return Ok(v);
            }
            let src = std::fs::read_to_string(path)
                .map_err(|e| format!("read {}: {e}", path.display()))?;
            let h = fast_hash(src.as_bytes());
            let rc: Rc<str> = Rc::from(src.as_str());
            if let Ok(md2) = std::fs::metadata(path) {
                if stat_key(&md2) == key {
                    SOURCE_TEXT.with(|m| {
                        m.borrow_mut().insert(
                            canon.to_path_buf(),
                            (key.0, key.1, key.2, key.3, h, rc.clone()),
                            rc.len() + 128,
                        );
                    });
                    STAT_HASH.with(|m| {
                        m.borrow_mut().insert(
                            path.to_path_buf(),
                            (key.0, key.1, key.2, key.3, h),
                            128,
                        );
                    });
                }
            }
            return Ok((rc, h));
        }
    }
    let src = std::fs::read_to_string(path)
        .map_err(|e| format!("read {}: {e}", path.display()))?;
    let h = fast_hash(src.as_bytes());
    Ok((Rc::from(src.as_str()), h))
}

/// True when `content` is already on disk at `path`
/// (resident memo; caller falls back to read-compare).
pub fn written_matches(path: &Path, content: &str) -> bool {
    if !enabled() {
        return false;
    }
    let h = fast_hash(content.as_bytes());
    let Ok(md) = std::fs::metadata(path) else {
        return false;
    };
    if md.len() != content.len() as u64 {
        return false;
    }
    let mtime = md.modified().unwrap_or(SystemTime::UNIX_EPOCH);
    WRITTEN.with(|m| {
        m.borrow_mut()
            .get(&path.to_path_buf())
            .map(|(len, t, wh)| len == md.len() && t == mtime && wh == h)
            .unwrap_or(false)
    })
}

/// Record that `content` is now on disk at `path`
/// (after a write or a read-compare hit).
pub fn note_written(path: &Path, content: &str) {
    if !enabled() {
        return;
    }
    if let Ok(md) = std::fs::metadata(path) {
        let mtime = md.modified().unwrap_or(SystemTime::UNIX_EPOCH);
        WRITTEN.with(|m| {
            m.borrow_mut().insert(
                path.to_path_buf(),
                (md.len(), mtime, fast_hash(content.as_bytes())),
                128,
            );
        });
    }
}

#[cfg(test)]
mod tests {
    use super::BoundedMemo;

    #[test]
    fn bounded_memo_evicts_by_entries() {
        let mut m: BoundedMemo<u32, u32> = BoundedMemo::new(4, 1 << 20);
        for i in 0..100 {
            m.insert(i, i * 2, 16);
            assert!(m.len() <= 8, "len {} over bound", m.len());
        }
        // Recent entries survive; old ones evicted.
        assert_eq!(m.get(&99), Some(198));
        assert_eq!(m.get(&0), None);
    }

    #[test]
    fn bounded_memo_evicts_by_bytes_and_promotes() {
        let mut m: BoundedMemo<u32, String> = BoundedMemo::new(100, 100);
        m.insert(1, "a".into(), 60);
        m.insert(2, "b".into(), 60); // rotates 1 to prev
        assert_eq!(m.get(&1).as_deref(), Some("a")); // promote
        m.insert(3, "c".into(), 60); // rotates again
        assert!(m.approx_bytes() <= 200);
        assert_eq!(m.get(&3).as_deref(), Some("c"));
        // Oversize single entry is not stored.
        m.insert(4, "d".into(), 101);
        assert_eq!(m.get(&4), None);
    }
}
