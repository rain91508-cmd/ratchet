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

thread_local! {
    static ENABLED: Cell<bool> = const { Cell::new(false) };
    /// (dev, inode, mtime, len) -> content hash, for
    /// manifest/source/generated file hashing.
    static STAT_HASH: RefCell<FastMap<PathBuf, (u64, u64, SystemTime, u64, u64)>> =
        RefCell::new(FastMap::default());
    /// Source file texts by canonical path, validated by
    /// the same stat tuple.
    static SOURCE_TEXT: RefCell<FastMap<PathBuf, (u64, u64, SystemTime, u64, u64, Rc<str>)>> =
        RefCell::new(FastMap::default());
    /// write_if_changed memo: path -> (len, mtime, hash of
    /// content last known to be on disk).
    static WRITTEN: RefCell<FastMap<PathBuf, (u64, SystemTime, u64)>> =
        RefCell::new(FastMap::default());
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
                m.borrow()
                    .get(path)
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
                        m.borrow_mut()
                            .insert(path.to_path_buf(), (key.0, key.1, key.2, key.3, h));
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
                m.borrow()
                    .get(canon)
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
                        );
                    });
                    STAT_HASH.with(|m| {
                        m.borrow_mut()
                            .insert(path.to_path_buf(), (key.0, key.1, key.2, key.3, h));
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
        m.borrow()
            .get(path)
            .map(|(len, t, wh)| *len == md.len() && *t == mtime && *wh == h)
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
            );
        });
    }
}
