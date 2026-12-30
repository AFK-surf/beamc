//! `beamc cache gc --used-since T`: drop what no build used since `T` from a cache directory.
//!
//! What is kept, per entry:
//! * an entry some usage record (`usage`) says was read or written at or after `T`;
//! * every entry of a pack segment that no usage record names, if the segment was modified
//!   at or after `T` (a build still running when gc started, whose record is not written yet,
//!   or a crash before its record), and a loose entry modified at or after `T`.
//!
//! A segment named by a record is judged by the records alone, entry by entry: a build that
//! compacts writes a new segment holding everything it loaded, and its record says which of
//! those entries it actually used.
//!
//! Per namespace, the kept entries are rewritten into one new segment (temp file + rename, as
//! `Pack::flush` does) and the old segments are removed; a namespace that is already one
//! segment with nothing to drop is left as is. Loose entries not kept are removed, as are
//! damaged segments and temp files older than an hour. The records read are merged into one
//! record holding each kept entry's last use, written before anything is removed, and then
//! removed. A crash at any point therefore leaves at worst duplicate entries, extra files or
//! extra records, never a wrong entry: entries are only ever copied under their own key.
//!
//! Builds take no lock; `gc.lock` (`flock`) serializes gc runs. gc stops before it changes
//! anything in a directory without our `LAYOUT` (not a cache, or one no current build has
//! opened), on a usage record it cannot read, and when no build recorded a use since the
//! given time (a failed job would otherwise empty its cache; `force` overrides). It only
//! removes files by the names this cache gives them, never follows a symbolic link to a
//! directory, and syncs what it writes before it removes anything.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::cas::{self, CacheKey};
use crate::usage::{self, Record, Section};

/// Temp files older than this are left over by a crash (a build writes and renames its own
/// within seconds).
const STALE_TEMP: std::time::Duration = std::time::Duration::from_secs(3600);

#[derive(Debug, Clone, Copy)]
pub struct GcOptions {
    /// Keep what was used at or after this time (ns since the Unix epoch).
    pub used_since: u64,
    /// Report what would be removed, change nothing (not even a lock file).
    pub dry_run: bool,
    /// Collect even when no build recorded a use since `used_since` (otherwise refused: a
    /// job whose build failed before writing any record would empty its cache).
    pub force: bool,
}

#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct GcReport {
    pub before_bytes: u64,
    pub after_bytes: u64,
    pub kept_entries: u64,
    pub removed_entries: u64,
    pub kept_files: u64,
    pub removed_files: u64,
    pub segments_written: u64,
    pub damaged_segments: u64,
    pub stale_temp_files: u64,
    pub records_merged: u64,
}

impl GcReport {
    pub fn json(&self, dry_run: bool, used_since: u64) -> String {
        format!(
            "{{\"ok\":true,\"dry_run\":{dry_run},\"used_since_ns\":{used_since},\"before_bytes\":{},\"after_bytes\":{},\"removed_bytes\":{},\"kept_entries\":{},\"removed_entries\":{},\"kept_files\":{},\"removed_files\":{},\"segments_written\":{},\"damaged_segments\":{},\"stale_temp_files\":{},\"records_merged\":{}}}",
            self.before_bytes,
            self.after_bytes,
            self.before_bytes.saturating_sub(self.after_bytes),
            self.kept_entries,
            self.removed_entries,
            self.kept_files,
            self.removed_files,
            self.segments_written,
            self.damaged_segments,
            self.stale_temp_files,
            self.records_merged,
        )
    }
}

struct Segment {
    path: PathBuf,
    name: String,
    ns: String,
    mtime: u64,
    size: u64,
    bytes: Vec<u8>,
    entries: Vec<(CacheKey, u32, u32)>,
}

fn mtime_nanos(m: &fs::Metadata) -> u64 {
    m.modified()
        .ok()
        .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(0)
}

/// Namespace of a segment file name `<ns>-<nanos>-<pid>.pack`.
fn segment_ns(name: &str) -> Option<&str> {
    let stem = name.strip_suffix(".pack")?;
    let mut it = stem.rsplitn(3, '-');
    let pid = it.next()?;
    let nanos = it.next()?;
    let ns = it.next()?;
    (!ns.is_empty()
        && pid.bytes().all(|b| b.is_ascii_digit())
        && nanos.bytes().all(|b| b.is_ascii_digit()))
    .then_some(ns)
}

/// Where a temp file is, which names this cache writes there.
#[derive(Clone, Copy)]
enum TempKind {
    /// `write_atomic` of `LAYOUT`.
    Root,
    /// `write_atomic` of a usage record.
    Usage,
    /// `Pack::flush` (`.tmp-<segment>`) and `write_atomic` of a segment.
    Packs,
    /// `Cas::put_with`: `.tmp-<pid>-<16 hex>`.
    Shard,
}

fn digits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit())
}

/// `name` is a temp file this cache writes in a directory of `kind` (nothing else is ever
/// removed as one).
fn is_temp(kind: TempKind, name: &str) -> bool {
    let Some(rest) = name.strip_prefix(".tmp-") else {
        return false;
    };
    // `write_atomic`: `<file>-<pid>`.
    let atomic = |ext: &str| {
        rest.rsplit_once('-')
            .is_some_and(|(file, pid)| digits(pid) && file.ends_with(ext))
    };
    match kind {
        TempKind::Root => rest.strip_prefix("LAYOUT-").is_some_and(digits),
        TempKind::Usage => atomic(".use"),
        TempKind::Packs => {
            (rest.ends_with(".pack") && segment_ns(rest).is_some()) || atomic(".pack")
        }
        TempKind::Shard => rest.split_once('-').is_some_and(|(pid, hex)| {
            digits(pid) && hex.len() == 16 && hex.bytes().all(|b| b.is_ascii_hexdigit())
        }),
    }
}

/// Write `bytes` to `dir/name` durably (contents synced before the rename).
fn write_synced(dir: &Path, name: &str, bytes: &[u8]) -> Result<(), String> {
    cas::write_atomic_with(dir, name, bytes, true)
        .map_err(|e| format!("{}: {e}", dir.join(name).display()))
}

/// Sync a directory's entries (the renames into it) to the disk.
fn sync_dir(dir: &Path) -> Result<(), String> {
    match fs::File::open(dir) {
        Ok(d) => d.sync_all().map_err(|e| format!("{}: {e}", dir.display())),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(format!("{}: {e}", dir.display())),
    }
}

/// A real directory (not a symbolic link to one).
fn real_dir(p: &Path) -> bool {
    fs::symlink_metadata(p).is_ok_and(|m| m.is_dir())
}

fn parse_hex_key(dir: &str, file: &str) -> Option<CacheKey> {
    let rest = file.strip_suffix(".o")?;
    let hex = format!("{dir}{rest}");
    if hex.len() != 64 {
        return None;
    }
    let mut k = [0u8; 32];
    for (i, b) in k.iter_mut().enumerate() {
        *b = u8::from_str_radix(hex.get(2 * i..2 * i + 2)?, 16).ok()?;
    }
    (CacheKey(k).hex() == hex).then_some(CacheKey(k))
}

/// Run gc on the cache directory `root`.
pub fn gc(root: &Path, opts: &GcOptions) -> Result<GcReport, String> {
    let t = opts.used_since;
    if !real_dir(root) {
        return Err(format!("{}: not a cache directory", root.display()));
    }
    // Only a directory a build has opened as a cache (which writes `LAYOUT`): gc removes
    // files by name, and must never do so in a directory given by mistake.
    match fs::read(root.join(cas::LAYOUT_FILE)) {
        Ok(b) if b == cas::LAYOUT => {}
        Ok(_) => {
            return Err(format!(
                "refusing to collect: {}",
                cas::check_layout(root, false).err().map(|e| e.to_string()).unwrap_or_default()
            ))
        }
        Err(e) => {
            return Err(format!(
                "refusing to collect {}: no {} file ({e}); it is not a beamc cache directory, \
                 or no build has used it since beamc wrote one",
                root.display(),
                cas::LAYOUT_FILE
            ))
        }
    }
    // A dry run takes no lock: it creates nothing.
    let _lock = if opts.dry_run {
        None
    } else {
        let path = root.join("gc.lock");
        let lock = fs::File::options()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&path)
            .map_err(|e| format!("{}: {e}", path.display()))?;
        lock.lock().map_err(|e| format!("gc.lock: {e}"))?;
        Some(lock)
    };

    let now = cas::now_nanos();
    let stale = |m: &fs::Metadata| {
        now.saturating_sub(mtime_nanos(m)) >= STALE_TEMP.as_nanos() as u64
    };
    let mut report = GcReport::default();
    let mut remove: Vec<PathBuf> = Vec::new();

    // Records first: a segment a record names existed before it was read.
    let records = usage::read_all(root)?;
    if !opts.force && !records.iter().any(|(_, r)| r.time >= t) {
        return Err(format!(
            "refusing to collect {}: no build recorded a use of it since the given time (a \
             failed or skipped build?), so everything would go; run gc only after the builds \
             succeeded, or pass --force",
            root.display()
        ));
    }
    for (p, _) in &records {
        report.before_bytes += fs::metadata(p).map(|m| m.len()).unwrap_or(0);
    }

    // Pack segments.
    let packs = root.join("packs");
    let mut segs: Vec<Segment> = Vec::new();
    if let Some(rd) = real_dir(&packs).then(|| fs::read_dir(&packs).ok()).flatten() {
        let mut paths: Vec<PathBuf> = rd.flatten().map(|e| e.path()).collect();
        paths.sort();
        for path in paths {
            let Some(name) = path.file_name().map(|n| n.to_string_lossy().into_owned()) else {
                continue;
            };
            let Ok(meta) = fs::symlink_metadata(&path) else { continue };
            if !meta.is_file() {
                continue;
            }
            if is_temp(TempKind::Packs, &name) {
                report.before_bytes += meta.len();
                if stale(&meta) {
                    report.stale_temp_files += 1;
                    remove.push(path);
                } else {
                    report.after_bytes += meta.len();
                }
                continue;
            }
            let Some(ns) = segment_ns(&name) else { continue };
            report.before_bytes += meta.len();
            let Ok(bytes) = fs::read(&path) else {
                // Removed by a concurrent compaction.
                continue;
            };
            let Some(entries) = cas::parse_segment(&bytes) else {
                report.damaged_segments += 1;
                remove.push(path);
                continue;
            };
            segs.push(Segment {
                ns: ns.to_string(),
                name,
                mtime: mtime_nanos(&meta),
                size: meta.len(),
                bytes,
                entries,
                path,
            });
        }
    }
    let by_name: HashMap<&str, usize> =
        segs.iter().enumerate().map(|(i, s)| (s.name.as_str(), i)).collect();

    // Last use of every key the records name; which segments they name.
    let mut last: HashMap<CacheKey, u64> = HashMap::new();
    let mut accounted: HashSet<&str> = HashSet::new();
    let mut bump = |k: CacheKey, time: u64| {
        let e = last.entry(k).or_insert(0);
        *e = (*e).max(time);
    };
    for (_, r) in &records {
        for s in &r.sections {
            match s {
                Section::Bits { segment, count, bits } => {
                    let Some(&i) = by_name.get(segment.as_str()) else { continue };
                    accounted.insert(segs[i].name.as_str());
                    if segs[i].entries.len() != *count as usize {
                        continue;
                    }
                    for (ord, e) in segs[i].entries.iter().enumerate() {
                        if bits.get(ord / 8).is_some_and(|b| b >> (ord % 8) & 1 != 0) {
                            bump(e.0, r.time);
                        }
                    }
                }
                Section::Times { segment, times } => {
                    let Some(&i) = by_name.get(segment.as_str()) else { continue };
                    accounted.insert(segs[i].name.as_str());
                    if segs[i].entries.len() != times.len() {
                        continue;
                    }
                    for (e, &time) in segs[i].entries.iter().zip(times) {
                        if time > 0 {
                            bump(e.0, time);
                        }
                    }
                }
                Section::Loose(keys) => {
                    for &(k, time) in keys {
                        bump(k, time);
                    }
                }
            }
        }
    }
    // Entries of unaccounted segments written since `t`, with when they were written.
    let mut fresh: HashMap<CacheKey, u64> = HashMap::new();
    for s in segs.iter().filter(|s| s.mtime >= t && !accounted.contains(s.name.as_str())) {
        for e in &s.entries {
            let m = fresh.entry(e.0).or_insert(0);
            *m = (*m).max(s.mtime);
        }
    }
    let used = |k: &CacheKey| last.get(k).is_some_and(|&time| time >= t);
    // When a kept entry was last used, as far as gc knows: from the records, else (kept only
    // because it was written since `t` by a build without a record yet) when it was written.
    let last_use = |k: &CacheKey| {
        last.get(k).copied().unwrap_or(0).max(fresh.get(k).copied().unwrap_or(0))
    };

    let mut merged: Vec<Section> = Vec::new();
    let mut new_segments: Vec<(PathBuf, Vec<u8>)> = Vec::new();
    let mut by_ns: BTreeMap<&str, Vec<usize>> = BTreeMap::new();
    for (i, s) in segs.iter().enumerate() {
        by_ns.entry(s.ns.as_str()).or_default().push(i);
    }
    for (ns, idx) in &by_ns {
        let mut seen: HashSet<CacheKey> = HashSet::new();
        let mut kept: Vec<(CacheKey, &[u8])> = Vec::new();
        let mut total = 0u64;
        for &i in idx {
            let s = &segs[i];
            for &(k, off, len) in &s.entries {
                total += 1;
                if !seen.insert(k) {
                    continue;
                }
                if used(&k) || fresh.contains_key(&k) {
                    kept.push((k, &s.bytes[off as usize..off as usize + len as usize]));
                }
            }
        }
        report.kept_entries += kept.len() as u64;
        report.removed_entries += total - kept.len() as u64;
        if idx.len() == 1 && kept.len() as u64 == total {
            // Already one segment with nothing to drop.
            let s = &segs[idx[0]];
            report.after_bytes += s.size;
            report.kept_files += 1;
            merged.push(Section::Times {
                segment: s.name.clone(),
                times: s.entries.iter().map(|e| last_use(&e.0)).collect(),
            });
            continue;
        }
        kept.sort_by_key(|e| e.0);
        if !kept.is_empty() {
            let bytes = cas::segment_bytes(kept.iter().map(|(k, v)| (k, *v)), kept.len());
            let name = format!("{ns}-{now:032}-{}.pack", std::process::id());
            report.after_bytes += bytes.len() as u64;
            report.kept_files += 1;
            report.segments_written += 1;
            merged.push(Section::Times {
                segment: name.clone(),
                times: kept.iter().map(|(k, _)| last_use(k)).collect(),
            });
            new_segments.push((packs.join(name), bytes));
        }
        for &i in idx {
            report.removed_files += 1;
            remove.push(segs[i].path.clone());
        }
    }

    // Loose entries (`<root>/<k[0..2]>/<k[2..]>.o`) and their temp files.
    let mut loose_kept: Vec<(CacheKey, u64)> = Vec::new();
    if let Ok(rd) = fs::read_dir(root) {
        for shard in rd.flatten() {
            let dir = shard.file_name().to_string_lossy().into_owned();
            if dir.len() != 2
                || !dir.bytes().all(|b| b.is_ascii_hexdigit())
                || !shard.file_type().is_ok_and(|t| t.is_dir())
            {
                continue;
            }
            let Ok(files) = fs::read_dir(shard.path()) else { continue };
            for f in files.flatten() {
                let name = f.file_name().to_string_lossy().into_owned();
                let Ok(meta) = fs::symlink_metadata(f.path()) else { continue };
                if !meta.is_file() {
                    continue;
                }
                if is_temp(TempKind::Shard, &name) {
                    report.before_bytes += meta.len();
                    if stale(&meta) {
                        report.stale_temp_files += 1;
                        remove.push(f.path());
                    } else {
                        report.after_bytes += meta.len();
                    }
                    continue;
                }
                let Some(k) = parse_hex_key(&dir, &name) else { continue };
                report.before_bytes += meta.len();
                let mtime = mtime_nanos(&meta);
                if used(&k) || mtime >= t {
                    report.after_bytes += meta.len();
                    report.kept_files += 1;
                    // Kept only for being written since `t`: that is its last use.
                    let time = last.get(&k).copied().unwrap_or(0).max(if mtime >= t { mtime } else { 0 });
                    loose_kept.push((k, time));
                } else {
                    report.removed_files += 1;
                    remove.push(f.path());
                }
            }
        }
    }
    if !loose_kept.is_empty() {
        loose_kept.sort();
        merged.push(Section::Loose(loose_kept));
    }
    // Temp files of records and of `LAYOUT`.
    for (dir, kind) in [(root.join(usage::DIR), TempKind::Usage), (root.to_path_buf(), TempKind::Root)] {
        if !real_dir(&dir) {
            continue;
        }
        let Ok(rd) = fs::read_dir(&dir) else { continue };
        for f in rd.flatten() {
            let name = f.file_name().to_string_lossy().into_owned();
            let Ok(meta) = fs::symlink_metadata(f.path()) else { continue };
            if meta.is_file() && is_temp(kind, &name) && stale(&meta) {
                report.stale_temp_files += 1;
                report.before_bytes += meta.len();
                remove.push(f.path());
            }
        }
    }
    report.records_merged = records.len() as u64;
    let merged = Record { time: now, sections: merged };
    report.after_bytes += usage::encode(&merged).len() as u64;

    if opts.dry_run {
        return Ok(report);
    }
    // 1. The kept entries in their new segments; 2. the merged record; both on the disk
    // (contents and renames) before anything is removed.
    for (path, bytes) in &new_segments {
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        write_synced(&packs, &name, bytes)?;
    }
    usage::write_with(root, &merged, true).map_err(|e| format!("usage record: {e}"))?;
    sync_dir(&packs)?;
    sync_dir(&root.join(usage::DIR))?;
    for p in remove.iter().chain(records.iter().map(|(p, _)| p)) {
        match fs::remove_file(p) {
            Ok(()) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => return Err(format!("{}: {e}", p.display())),
        }
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cas::{Cas, Pack};

    struct Dir(PathBuf);

    impl Drop for Dir {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn dir(name: &str) -> Dir {
        static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let seq = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let d = std::env::temp_dir().join(format!("beamc-gc-{name}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&d);
        fs::create_dir_all(&d).unwrap();
        Dir(d)
    }

    fn key(i: u32) -> CacheKey {
        cas::keyed(&[b"gc-test", &i.to_le_bytes()])
    }

    fn val(i: u32) -> Vec<u8> {
        format!("value {i}").into_bytes()
    }

    /// One build: read `reads` from namespace `t`, add `adds`, flush.
    fn build(cas: &Cas, reads: &[u32], adds: &[u32]) {
        let p = Pack::load(cas, "t");
        for &i in reads {
            assert_eq!(p.get(&key(i)), Some(val(i).as_slice()), "entry {i}");
        }
        for &i in adds {
            p.put(key(i), val(i));
        }
        p.flush().unwrap();
    }

    fn keys_in(cas: &Cas) -> Vec<u32> {
        let p = Pack::load(cas, "t");
        (0..100).filter(|&i| p.get(&key(i)).is_some_and(|v| v == val(i))).collect()
    }

    /// Set every file under `root` to an old modification time (a restored cache).
    fn age(root: &Path) {
        let old = std::time::UNIX_EPOCH + std::time::Duration::from_secs(1_000_000);
        for d in [root.join("packs"), root.to_path_buf()] {
            for f in fs::read_dir(d).into_iter().flatten().flatten() {
                if f.path().is_file() {
                    fs::File::options().write(true).open(f.path()).unwrap().set_modified(old).unwrap();
                }
            }
        }
    }

    fn gc_since(root: &Path, t: u64) -> GcReport {
        gc(root, &GcOptions { used_since: t, dry_run: false, force: false }).unwrap()
    }

    fn gc_forced(root: &Path, t: u64) -> GcReport {
        gc(root, &GcOptions { used_since: t, dry_run: false, force: true }).unwrap()
    }

    #[test]
    fn keeps_what_builds_used_since_t() {
        let d = dir("ci");
        let cas = Cas::open(&d.0).unwrap();
        build(&cas, &[], &[1, 2, 3, 4]);
        age(&d.0);
        let t0 = cas::now_nanos();
        // A build after T0 reads 1 and 2 and adds 5: only these stay.
        build(&cas, &[1, 2], &[5]);
        let dry = gc(&d.0, &GcOptions { used_since: t0, dry_run: true, force: false }).unwrap();
        assert_eq!(keys_in(&cas), [1, 2, 3, 4, 5], "a dry run changes nothing");
        assert!(!d.0.join("gc.lock").exists(), "a dry run creates nothing");
        let r = gc_since(&d.0, t0);
        assert_eq!(r, dry);
        assert_eq!((r.kept_entries, r.removed_entries), (3, 2));
        assert_eq!(keys_in(&cas), [1, 2, 5]);
        assert_eq!(Pack::load(&cas, "t").segments(), 1);
        // The merged record keeps their last use: a second gc with the same T0 keeps them.
        assert_eq!(gc_since(&d.0, t0).removed_entries, 0);
        assert_eq!(keys_in(&cas), [1, 2, 5]);
        // A build that only reads (adds nothing) still records its use.
        let t1 = cas::now_nanos();
        build(&cas, &[2], &[]);
        gc_since(&d.0, t1);
        assert_eq!(keys_in(&cas), [2]);
        // Nothing used since: refused, unless forced (then nothing is left).
        let later = cas::now_nanos();
        let refused = gc(&d.0, &GcOptions { used_since: later, dry_run: false, force: false });
        assert!(refused.unwrap_err().contains("no build recorded a use"));
        assert_eq!(keys_in(&cas), [2]);
        gc_forced(&d.0, later);
        assert_eq!(keys_in(&cas), Vec::<u32>::new());
    }

    #[test]
    fn a_compacting_build_keeps_only_what_it_used() {
        let d = dir("compact");
        let cas = Cas::open(&d.0).unwrap();
        for i in 0..cas::PACK_MAX_SEGMENTS as u32 - 1 {
            build(&cas, &[], &[i]);
        }
        age(&d.0);
        let t0 = cas::now_nanos();
        // This build compacts everything it loaded into a new segment written after T0.
        build(&cas, &[0], &[50]);
        assert_eq!(Pack::load(&cas, "t").segments(), 1);
        gc_since(&d.0, t0);
        assert_eq!(keys_in(&cas), [0, 50]);
    }

    #[test]
    fn segments_and_files_without_records_are_judged_by_mtime() {
        let d = dir("mtime");
        let cas = Cas::open(&d.0).unwrap();
        build(&cas, &[], &[1]);
        let loose_old = cas::keyed(&[b"old"]);
        cas.put_checked(&loose_old, b"old object").unwrap();
        // A cache from before usage records: no records at all.
        fs::remove_dir_all(d.0.join(usage::DIR)).unwrap();
        age(&d.0);
        // Written after T0 by a build whose record is not there yet.
        let t0 = cas::now_nanos();
        let p = Pack::load(&cas, "t");
        p.put(key(2), val(2));
        p.flush().unwrap();
        let loose_new = cas::keyed(&[b"new"]);
        cas.put_checked(&loose_new, b"new object").unwrap();
        fs::remove_dir_all(d.0.join(usage::DIR)).unwrap();
        let future = std::time::SystemTime::now() + std::time::Duration::from_secs(10);
        for f in fs::read_dir(d.0.join("packs")).unwrap().flatten() {
            let m = f.metadata().unwrap().modified().unwrap();
            if m > std::time::UNIX_EPOCH + std::time::Duration::from_secs(1_000_000) {
                fs::File::options().write(true).open(f.path()).unwrap().set_modified(future).unwrap();
            }
        }
        fs::File::options()
            .write(true)
            .open(cas.path_of(&loose_new))
            .unwrap()
            .set_modified(future)
            .unwrap();
        // No records at all: only with `force`.
        gc_forced(&d.0, t0);
        assert_eq!(keys_in(&cas), [2]);
        assert!(cas.get_checked(&loose_old).is_none());
        assert_eq!(cas.get_checked(&loose_new).unwrap(), b"new object");
        // What was kept for being written since T0 keeps that as its last use: a second gc
        // with the same T0 keeps it again.
        gc_since(&d.0, t0);
        assert_eq!(keys_in(&cas), [2]);
        assert_eq!(cas.get_checked(&loose_new).unwrap(), b"new object");
    }

    #[test]
    fn loose_entries_used_since_t_stay() {
        let d = dir("loose");
        let cas = Cas::open(&d.0).unwrap();
        let (a, b) = (cas::keyed(&[b"a"]), cas::keyed(&[b"b"]));
        cas.put_checked(&a, b"A").unwrap();
        cas.put_checked(&b, b"B").unwrap();
        cas.flush_usage().unwrap();
        age(&d.0);
        for e in fs::read_dir(&d.0).unwrap().flatten().filter(|e| e.path().is_dir()) {
            for f in fs::read_dir(e.path()).unwrap().flatten() {
                let old = std::time::UNIX_EPOCH + std::time::Duration::from_secs(1_000_000);
                fs::File::options().write(true).open(f.path()).unwrap().set_modified(old).unwrap();
            }
        }
        let t0 = cas::now_nanos();
        let later = Cas::open(&d.0).unwrap();
        assert_eq!(later.get_checked(&a).unwrap(), b"A");
        later.flush_usage().unwrap();
        gc_since(&d.0, t0);
        assert_eq!(later.get_checked(&a).unwrap(), b"A");
        assert!(later.get_checked(&b).is_none());
    }

    #[test]
    fn refuses_unknown_layouts_and_damaged_records() {
        let d = dir("refuse");
        let cas = Cas::open(&d.0).unwrap();
        assert_eq!(fs::read(d.0.join(cas::LAYOUT_FILE)).unwrap(), cas::LAYOUT);
        build(&cas, &[], &[1]);
        let rec = fs::read_dir(d.0.join(usage::DIR)).unwrap().next().unwrap().unwrap().path();
        let good = fs::read(&rec).unwrap();
        let mut bad = good.clone();
        bad[20] ^= 1;
        fs::write(&rec, &bad).unwrap();
        let far = GcOptions { used_since: u64::MAX, dry_run: false, force: true };
        assert!(gc(&d.0, &far).unwrap_err().contains("damaged usage record"));
        assert_eq!(keys_in(&cas), [1], "nothing removed");
        fs::write(&rec, &good).unwrap();

        fs::write(d.0.join(cas::LAYOUT_FILE), b"beamc-cache-layout 2\n").unwrap();
        assert!(gc(&d.0, &far).unwrap_err().contains("unknown cache layout"));
        assert_eq!(
            Cas::open(&d.0).unwrap_err().kind(),
            std::io::ErrorKind::Unsupported,
            "a build does not use it"
        );
        assert_eq!(keys_in(&cas), [1], "nothing removed");
        // Without `LAYOUT` (from before the file, until a build opens it): refused too.
        fs::remove_file(d.0.join(cas::LAYOUT_FILE)).unwrap();
        assert!(gc(&d.0, &far).unwrap_err().contains("no LAYOUT file"));
        assert_eq!(keys_in(&cas), [1], "nothing removed");
        Cas::open(&d.0).unwrap();
        assert_eq!(fs::read(d.0.join(cas::LAYOUT_FILE)).unwrap(), cas::LAYOUT);
        gc(&d.0, &far).unwrap();
        assert_eq!(keys_in(&cas), Vec::<u32>::new());
    }

    /// Every file and directory under `root`, with its contents (files) and mtime.
    fn snapshot(root: &Path) -> Vec<(PathBuf, Option<Vec<u8>>)> {
        let mut out = Vec::new();
        let mut stack = vec![root.to_path_buf()];
        while let Some(d) = stack.pop() {
            for e in fs::read_dir(&d).unwrap().flatten() {
                let p = e.path();
                if e.file_type().unwrap().is_dir() {
                    stack.push(p.clone());
                    out.push((p, None));
                } else {
                    out.push((p.clone(), Some(fs::read(&p).unwrap_or_default())));
                }
            }
        }
        out.sort();
        out
    }

    #[test]
    fn never_touches_what_is_not_the_caches_own() {
        let old = std::time::UNIX_EPOCH + std::time::Duration::from_secs(1_000_000);
        let plant = |p: PathBuf, bytes: &[u8]| {
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(&p, bytes).unwrap();
            fs::File::options().write(true).open(&p).unwrap().set_modified(old).unwrap();
        };
        let hex62 = "0".repeat(62);
        // A directory given by mistake: no `LAYOUT`. Refused, and nothing changes.
        let d = dir("foreign");
        plant(d.0.join(".tmp-foo"), b"user temp");
        plant(d.0.join(format!("ab/{hex62}.o")), b"user object");
        plant(d.0.join("packs/x-1-2.pack"), b"user file");
        let before = snapshot(&d.0);
        let force = GcOptions { used_since: u64::MAX, dry_run: false, force: true };
        assert!(gc(&d.0, &force).is_err());
        assert_eq!(snapshot(&d.0), before, "zero changes");

        // In a cache: old temp files of other names stay; its own go.
        let d = dir("names");
        let cas = Cas::open(&d.0).unwrap();
        build(&cas, &[], &[1]);
        plant(d.0.join(".tmp-foo"), b"user temp");
        plant(d.0.join("packs/.tmp-notes"), b"user temp");
        plant(d.0.join("ab/.tmp-foo"), b"user temp");
        plant(d.0.join(".tmp-LAYOUT-123"), b"ours");
        plant(d.0.join("packs/.tmp-t-00000000000000000000000000000001-9.pack"), b"ours");
        plant(d.0.join("ab/.tmp-77-0123456789abcdef"), b"ours");
        let r = gc_forced(&d.0, 0);
        assert_eq!(r.stale_temp_files, 3);
        assert!(d.0.join(".tmp-foo").exists());
        assert!(d.0.join("packs/.tmp-notes").exists());
        assert!(d.0.join("ab/.tmp-foo").exists());
        assert!(!d.0.join(".tmp-LAYOUT-123").exists());
        assert!(!d.0.join("ab/.tmp-77-0123456789abcdef").exists());
        assert_eq!(keys_in(&cas), [1]);
    }
}
