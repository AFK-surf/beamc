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

#[cfg(test)]
mod tests {
    use super::*;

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
