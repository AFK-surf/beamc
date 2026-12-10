//! Usage records of a cache directory: which entries builds read or wrote, and when, for
//! `beamc cache gc` (`cache_gc`).
//!
//! A build never writes on a read. Each pack keeps an in-memory bitmap of the entries it
//! returned, and at the end of the build (`Pack::flush`, also when it added nothing) writes
//! one record naming the segments it read with their bitmaps, and its own new segment;
//! loose entries are recorded by `Cas::flush_usage`. A record is one file
//! `<root>/usage/<nanos>-<pid>-<seq>.use`, written to a temp file and renamed, so readers only
//! see complete records:
//!
//! `MAGIC`, `u64 time` (ns since the Unix epoch), `u32 sections`, then per section a kind
//! byte and
//! * `KIND_BITS`: `u16 len`, segment file name, `u32 count`, `ceil(count / 8)` bytes: bit `i`
//!   (LSB first) set iff entry `i` of that segment was used at `time`;
//! * `KIND_TIMES`: `u16 len`, segment file name, `u32 count`, `count × u64`: when entry `i`
//!   was last used (0: unknown), as merged by `gc`;
//! * `KIND_LOOSE`: `u32 count`, `count × {key[32], u64 time}`;
//!
//! followed by `pack_sum` of everything before it. A record that fails to parse makes `gc`
//! stop: it never collects on the strength of a record it could not read.

use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::cas::{pack_sum, write_atomic_with, CacheKey, PACK_SUM};

const MAGIC: &[u8] = b"beamc-usage-v1\0\0";
const KIND_BITS: u8 = 1;
const KIND_TIMES: u8 = 2;
const KIND_LOOSE: u8 = 3;

/// Subdirectory of the cache root holding the records.
pub const DIR: &str = "usage";
/// File extension of a record.
pub const EXT: &str = "use";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Section {
    Bits { segment: String, count: u32, bits: Vec<u8> },
    Times { segment: String, times: Vec<u64> },
    Loose(Vec<(CacheKey, u64)>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Record {
    pub time: u64,
    pub sections: Vec<Section>,
}

fn put_name(out: &mut Vec<u8>, name: &str) {
    let b = name.as_bytes();
    out.extend_from_slice(&(b.len().min(u16::MAX as usize) as u16).to_le_bytes());
    out.extend_from_slice(&b[..b.len().min(u16::MAX as usize)]);
}

pub fn encode(r: &Record) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&r.time.to_le_bytes());
    out.extend_from_slice(&(r.sections.len() as u32).to_le_bytes());
    for s in &r.sections {
        match s {
            Section::Bits { segment, count, bits } => {
                out.push(KIND_BITS);
                put_name(&mut out, segment);
                out.extend_from_slice(&count.to_le_bytes());
                let mut b = bits.clone();
                b.resize((*count as usize).div_ceil(8), 0);
                out.extend_from_slice(&b);
            }
            Section::Times { segment, times } => {
                out.push(KIND_TIMES);
                put_name(&mut out, segment);
                out.extend_from_slice(&(times.len() as u32).to_le_bytes());
                for t in times {
                    out.extend_from_slice(&t.to_le_bytes());
                }
            }
            Section::Loose(keys) => {
                out.push(KIND_LOOSE);
                out.extend_from_slice(&(keys.len() as u32).to_le_bytes());
                for (k, t) in keys {
                    out.extend_from_slice(&k.0);
                    out.extend_from_slice(&t.to_le_bytes());
                }
            }
        }
    }
    let sum = pack_sum(&out);
    out.extend_from_slice(&sum);
    out
}

struct Reader<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.at.checked_add(n)?;
        let s = self.b.get(self.at..end)?;
        self.at = end;
        Some(s)
    }
    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }
    fn u16(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes(self.take(2)?.try_into().ok()?))
    }
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?))
    }
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn name(&mut self) -> Option<String> {
        let n = self.u16()? as usize;
        String::from_utf8(self.take(n)?.to_vec()).ok()
    }
}

/// `None`: not a complete, intact record.
pub fn decode(bytes: &[u8]) -> Option<Record> {
    let body = bytes.len().checked_sub(PACK_SUM)?;
    if !bytes.starts_with(MAGIC) || pack_sum(&bytes[..body]) != bytes[body..] {
        return None;
    }
    let mut r = Reader { b: &bytes[..body], at: MAGIC.len() };
    let time = r.u64()?;
    let n = r.u32()?;
    let mut sections = Vec::new();
    for _ in 0..n {
        sections.push(match r.u8()? {
            KIND_BITS => {
                let segment = r.name()?;
                let count = r.u32()?;
                let bits = r.take((count as usize).div_ceil(8))?.to_vec();
                Section::Bits { segment, count, bits }
            }
            KIND_TIMES => {
                let segment = r.name()?;
                let count = r.u32()? as usize;
                // Bounded by the record's size before allocating.
                if count > body / 8 {
                    return None;
                }
                let times = (0..count).map(|_| r.u64()).collect::<Option<Vec<_>>>()?;
                Section::Times { segment, times }
            }
            KIND_LOOSE => {
                let count = r.u32()? as usize;
                if count > body / 40 {
                    return None;
                }
                let keys = (0..count)
                    .map(|_| Some((CacheKey(r.take(32)?.try_into().ok()?), r.u64()?)))
                    .collect::<Option<Vec<_>>>()?;
                Section::Loose(keys)
            }
            _ => return None,
        });
    }
    (r.at == body).then_some(Record { time, sections })
}

/// Write `r` as a new record of the cache directory `root` (atomically: temp file + rename).
pub fn write(root: &Path, r: &Record) -> std::io::Result<()> {
    write_with(root, r, false)
}

/// `write`, with `sync`: the record reaches the disk before it is renamed into place.
pub fn write_with(root: &Path, r: &Record, sync: bool) -> std::io::Result<()> {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let name = format!(
        "{:020}-{}-{}.{EXT}",
        r.time,
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    );
    write_atomic_with(&root.join(DIR), &name, &encode(r), sync)
}

/// The records of `root` (path and contents), oldest first. `Err`: a record (a `.use` file
/// that is not a temp file) cannot be read or parsed.
pub fn read_all(root: &Path) -> Result<Vec<(std::path::PathBuf, Record)>, String> {
    let dir = root.join(DIR);
    let mut paths: Vec<_> = match fs::read_dir(&dir) {
        Ok(rd) => rd
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.extension().is_some_and(|x| x == EXT)
                    && !p.file_name().is_some_and(|n| n.to_string_lossy().starts_with(".tmp-"))
            })
            .collect(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Vec::new(),
        Err(e) => return Err(format!("{}: {e}", dir.display())),
    };
    paths.sort();
    let mut out = Vec::with_capacity(paths.len());
    for p in paths {
        let bytes = fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        let r = decode(&bytes)
            .ok_or_else(|| {
                format!(
                    "{}: damaged usage record (a crash while it was written?); remove that file \
                     to collect again (the uses it recorded are then forgotten)",
                    p.display()
                )
            })?;
        out.push((p, r));
    }
    Ok(out)
}

/// More records than this and a build merges them (`compact`).
pub const MAX_RECORDS: usize = 64;

/// Bound the records of a directory `gc` never runs on: when there are more than
/// `MAX_RECORDS`, merge every readable one into a single record (each entry's last use, as
/// `gc` merges them) and remove them. Sections of segments and loose entries that no longer
/// exist are dropped, so the merged record holds at most one time per entry of a live
/// segment plus the live loose keys. A damaged record is left alone (`gc` reports it).
/// It takes `gc.lock` without waiting and skips the merge when a `gc` or another merge holds
/// it; the merged record is synced to the disk before the records it replaces are removed.
pub fn compact(root: &Path) {
    let dir = root.join(DIR);
    let Ok(rd) = fs::read_dir(&dir) else { return };
    let records = rd.flatten().filter(|e| {
        let p = e.path();
        p.extension().is_some_and(|x| x == EXT)
            && !p.file_name().is_some_and(|n| n.to_string_lossy().starts_with(".tmp-"))
    });
    if records.count() <= MAX_RECORDS {
        return;
    }
    // Not while a `gc` runs (it holds `gc.lock` from before it lists the records until it is
    // done: removing a record it listed would make it fail), nor beside another merge.
    let Ok(lock) = fs::File::options()
        .create(true)
        .truncate(false)
        .write(true)
        .open(root.join("gc.lock"))
    else {
        return;
    };
    if lock.try_lock().is_err() {
        return;
    }
    // Records written meanwhile are not in this merge; list again under the lock.
    let Ok(rd) = fs::read_dir(&dir) else { return };
    let mut paths: Vec<std::path::PathBuf> = rd
        .flatten()
        .map(|e| e.path())
        .filter(|p| {
            p.extension().is_some_and(|x| x == EXT)
                && !p.file_name().is_some_and(|n| n.to_string_lossy().starts_with(".tmp-"))
        })
        .collect();
    paths.sort();
    let live = |segment: &str| root.join("packs").join(segment).is_file();
    let loose_live = |k: &CacheKey| {
        let h = k.hex();
        root.join(&h[..2]).join(format!("{}.o", &h[2..])).is_file()
    };
    let mut time = 0u64;
    // Per live segment, each entry's last use; per live loose key, its last use.
    let mut segs: std::collections::BTreeMap<String, Vec<u64>> = Default::default();
    let mut loose: std::collections::BTreeMap<CacheKey, u64> = Default::default();
    let mut merged = Vec::new();
    for p in paths {
        let Some(r) = fs::read(&p).ok().and_then(|b| decode(&b)) else { continue };
        time = time.max(r.time);
        for s in r.sections {
            let (segment, times): (String, Vec<u64>) = match s {
                Section::Bits { segment, count, bits } => {
                    let times = (0..count as usize)
                        .map(|i| if bits[i / 8] >> (i % 8) & 1 != 0 { r.time } else { 0 })
                        .collect();
                    (segment, times)
                }
                Section::Times { segment, times } => (segment, times),
                Section::Loose(keys) => {
                    for (k, t) in keys {
                        if loose_live(&k) {
                            let e = loose.entry(k).or_insert(0);
                            *e = (*e).max(t);
                        }
                    }
                    continue;
                }
            };
            if !live(&segment) {
                continue;
            }
            let e = segs.entry(segment).or_insert_with(|| vec![0; times.len()]);
            if e.len() == times.len() {
                for (a, b) in e.iter_mut().zip(&times) {
                    *a = (*a).max(*b);
                }
            }
        }
        merged.push(p);
    }
    let mut sections: Vec<Section> =
        segs.into_iter().map(|(segment, times)| Section::Times { segment, times }).collect();
    if !loose.is_empty() {
        sections.push(Section::Loose(loose.into_iter().collect()));
    }
    // The merged record on the disk (contents and rename) before its sources go.
    let synced = write_with(root, &Record { time, sections }, true).is_ok()
        && fs::File::open(&dir).and_then(|d| d.sync_all()).is_ok();
    if synced {
        for p in merged {
            let _ = fs::remove_file(p);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compact_bounds_the_records_and_keeps_every_use() {
        use crate::cas::{Cas, Pack};
        let d = std::env::temp_dir().join(format!("beamc-usage-compact-{}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        let cas = Cas::open(&d).unwrap();
        let key = |i: u32| crate::cas::keyed(&[b"compact", &i.to_le_bytes()]);
        // Many builds, each reading one entry of the first segment.
        let p = Pack::load(&cas, "t");
        for i in 0..4 {
            p.put(key(i), vec![i as u8]);
        }
        p.flush().unwrap();
        let mut times = Vec::new();
        for n in 0..MAX_RECORDS as u32 + 5 {
            let p = Pack::load(&cas, "t");
            assert!(p.get(&key(n % 3)).is_some());
            p.flush().unwrap();
            times.push(crate::cas::now_nanos());
        }
        let count = || fs::read_dir(d.join(DIR)).unwrap().count();
        assert!(count() > MAX_RECORDS);
        // Not while a gc holds the lock.
        let lock = fs::File::options().create(true).truncate(false).write(true).open(d.join("gc.lock")).unwrap();
        lock.lock().unwrap();
        let before = count();
        cas.flush_usage().unwrap();
        assert_eq!(count(), before, "no merge under a gc");
        drop(lock);
        cas.flush_usage().unwrap();
        assert_eq!(count(), 1, "merged into one record");
        // Entries 0..3 were used, entry 3 only when written: gc after the first build keeps
        // exactly the ones read since.
        let r = crate::cache_gc::gc(
            &d,
            &crate::cache_gc::GcOptions { used_since: times[0], dry_run: false, force: false },
        )
        .unwrap();
        assert_eq!((r.kept_entries, r.removed_entries), (3, 1));
        let _ = fs::remove_dir_all(&d);
    }

    #[test]
    fn record_roundtrip_and_damage() {
        let r = Record {
            time: 1_700_000_000_123_456_789,
            sections: vec![
                Section::Bits { segment: "irc-1-2.pack".into(), count: 10, bits: vec![0b101, 0b10] },
                Section::Times { segment: "v3-3-4.pack".into(), times: vec![0, 5, 7] },
                Section::Loose(vec![(CacheKey([7; 32]), 9)]),
            ],
        };
        let b = encode(&r);
        assert_eq!(decode(&b), Some(r));
        for i in [0, MAGIC.len() + 3, b.len() / 2, b.len() - 1] {
            let mut d = b.clone();
            d[i] ^= 1;
            assert_eq!(decode(&d), None, "flipped byte {i}");
        }
        assert_eq!(decode(&b[..b.len() - 1]), None);
    }
}
