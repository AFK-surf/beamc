//! Global, thread-safe atom table.
//!
//! Atom ids `0..WELL_KNOWN_ATOM_COUNT` are pre-assigned by `beamc_core::abi` and seeded
//! here in exactly that order. A compiled program registers its own atom table right
//! after the well-known atoms (`register_program_atoms`) so that atom immediates baked
//! into machine code keep the ids the compiler chose. Runtime-internal atoms (e.g.
//! `'EXIT'`, `'DOWN'`) are interned lazily through [`atom!`] so they never shift program ids.
//!
//! Atoms are never garbage collected (same as OTP). Program names borrow the executable's
//! string table and names interned at runtime are leaked.

use crate::term::Eterm;
pub use beamc_core::abi_names::WELL_KNOWN_ATOM_NAMES as WELL_KNOWN_ATOMS;
use std::cell::Cell;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::sync::{OnceLock, RwLock};

/// OTP default `+t` atom table limit.
pub const MAX_ATOMS: usize = 1_048_576;
/// Maximum atom length in characters (OTP limit).
pub const MAX_ATOM_CHARS: usize = 255;

// The prefix is published after the executable's ids have been validated. Its
// entries borrow the existing atom strings and never need the interning lock.
static PROGRAM_NAMES: OnceLock<Box<[&'static str]>> = OnceLock::new();
static PROGRAM_ATOM_RANKS: OnceLock<Box<[u32]>> = OnceLock::new();

fn program_atom_ranks(names: &[&str]) -> Box<[u32]> {
    // Compiler ids are retained. This auxiliary index orders the immutable
    // prefix by the same UTF-8 byte order used for dynamically interned atoms.
    let mut sorted_ids: Vec<_> = (0..names.len()).collect();
    sorted_ids.sort_unstable_by_key(|&id| names[id].as_bytes());
    let mut ranks = vec![0u32; names.len()].into_boxed_slice();
    for (rank, id) in sorted_ids.into_iter().enumerate() {
        ranks[id] = rank as u32;
    }
    ranks
}

#[inline]
pub(crate) fn cmp_program_atoms(a: u32, b: u32) -> Option<Ordering> {
    let ranks = PROGRAM_ATOM_RANKS.get()?;
    let a = ranks.get(a as usize)?;
    let b = ranks.get(b as usize)?;
    Some(a.cmp(b))
}

struct Inner {
    names: Vec<&'static str>,
    index: HashMap<&'static str, u32>,
}

impl Inner {
    fn insert(&mut self, name: &'static str) -> u32 {
        let id = self.names.len() as u32;
        self.names.push(name);
        self.index.insert(name, id);
        id
    }
}

fn table() -> &'static RwLock<Inner> {
    static TABLE: OnceLock<RwLock<Inner>> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut names = Vec::with_capacity(4096);
        let mut index = HashMap::with_capacity(4096);
        for (i, n) in WELL_KNOWN_ATOMS.iter().enumerate() {
            names.push(*n);
            index.insert(*n, i as u32);
        }
        RwLock::new(Inner { names, index })
    })
}

/// Error returned when the atom table is full or a name is too long.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AtomLimit;

type NameEntry = (&'static str, u32);
const NAME_CACHE_SIZE: usize = 256;

thread_local! {
    static NAME_CACHE: [Cell<Option<NameEntry>>; NAME_CACHE_SIZE] =
        const { [const { Cell::new(None) }; NAME_CACHE_SIZE] };
}

#[inline]
fn name_length_ok(name: &str) -> bool {
    name.len() <= MAX_ATOM_CHARS
        || (name.len() <= MAX_ATOM_CHARS * 4 && name.chars().count() <= MAX_ATOM_CHARS)
}

#[inline]
fn name_cache_index(name: &str) -> usize {
    const MIX: u64 = 0x9E37_79B9_7F4A_7C15;
    let (words, rest) = name.as_bytes().as_chunks::<8>();
    let mut hash = name.len() as u64;
    for &word in words {
        hash = (hash.rotate_left(5) ^ u64::from_le_bytes(word)).wrapping_mul(MIX);
    }
    let last = rest
        .iter()
        .rev()
        .fold(0u64, |word, &byte| (word << 8) | u64::from(byte));
    hash = (hash.rotate_left(5) ^ last).wrapping_mul(MIX);
    (hash >> (64 - NAME_CACHE_SIZE.ilog2())) as usize
}

#[inline]
fn lookup_cached(name: &str, miss: impl FnOnce() -> Option<NameEntry>) -> Option<u32> {
    let index = name_cache_index(name);
    if let Ok(Some(id)) = NAME_CACHE.try_with(|cache| {
        let (known, id) = cache[index].get()?;
        (known == name).then_some(id)
    }) {
        return Some(id);
    }
    // Atom entries are immutable. A miss can become a hit as soon as another
    // thread interns the name, so only successful lookups populate the cache.
    let entry = miss()?;
    let _ = NAME_CACHE.try_with(|cache| cache[index].set(Some(entry)));
    Some(entry.1)
}

fn find_name(name: &str) -> Option<NameEntry> {
    let t = table().read().unwrap_or_else(|e| e.into_inner());
    t.index.get_key_value(name).map(|(&name, &id)| (name, id))
}

#[cold]
fn create_name(name: &str) -> Option<NameEntry> {
    let mut t = table().write().unwrap_or_else(|e| e.into_inner());
    if let Some((&known, &id)) = t.index.get_key_value(name) {
        return Some((known, id));
    }
    if t.names.len() >= MAX_ATOMS {
        return None;
    }
    let known = Box::leak(name.to_owned().into_boxed_str());
    Some((known, t.insert(known)))
}

/// Interns `name`, returning its atom id.
pub fn try_intern(name: &str) -> Result<u32, AtomLimit> {
    if !name_length_ok(name) {
        return Err(AtomLimit);
    }
    lookup_cached(name, || find_name(name).or_else(|| create_name(name))).ok_or(AtomLimit)
}

/// Interns `name` (panics only if the atom table overflows, which OTP treats as fatal too).
pub fn intern(name: &str) -> u32 {
    try_intern(name).expect("atom table full")
}

/// Interns `name` and returns the atom term.
pub fn atom(name: &str) -> Eterm {
    Eterm::from_atom(intern(name))
}

/// Looks up an existing atom (`list_to_existing_atom`).
pub fn lookup(name: &str) -> Option<u32> {
    if name.len() > MAX_ATOM_CHARS * 4 {
        return None;
    }
    lookup_cached(name, || find_name(name))
}

/// Returns the text of atom `id`.
#[inline]
pub fn name(id: u32) -> Option<&'static str> {
    let i = id as usize;
    if let Some(&name) = PROGRAM_NAMES.get().and_then(|names| names.get(i)) {
        return Some(name);
    }
    if let Some(&name) = WELL_KNOWN_ATOMS.get(i) {
        return Some(name);
    }
    dynamic_name(i)
}

#[cold]
fn dynamic_name(i: usize) -> Option<&'static str> {
    let t = table().read().unwrap_or_else(|e| e.into_inner());
    t.names.get(i).copied()
}

/// Number of atoms currently interned.
pub fn count() -> usize {
    table()
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .names
        .len()
}

/// Error from [`register_program_atoms`]: the atom already exists with a different id.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AtomIdMismatch {
    pub name: String,
    pub expected: u32,
    pub actual: u32,
}

/// Registers a compiled program's atom table. `names[i]` must receive id `first_id + i`
/// (the compiler's numbering). Must run before runtime-internal atoms are interned.
pub fn register_program_atoms(first_id: u32, names: &[&str]) -> Result<(), AtomIdMismatch> {
    for (i, n) in names.iter().enumerate() {
        let expected = first_id + i as u32;
        let actual = intern(n);
        if actual != expected {
            return Err(AtomIdMismatch {
                name: (*n).to_owned(),
                expected,
                actual,
            });
        }
    }
    Ok(())
}

/// Registers executable-backed names with their compiler-assigned ids, starting at zero.
pub(crate) fn register_static_program_atoms(
    names: impl ExactSizeIterator<Item = &'static str>,
) -> Result<(), String> {
    let len = names.len();
    if len > MAX_ATOMS {
        return Err("program atom table exceeds the atom limit".into());
    }
    let mut t = table().write().unwrap_or_else(|e| e.into_inner());
    let additional = len.saturating_sub(t.names.len());
    t.names.reserve(additional);
    t.index.reserve(additional);
    for (expected, name) in names.enumerate() {
        if !name_length_ok(name) {
            return Err(format!("program atom {expected} exceeds the length limit"));
        }
        match t.index.get(name).copied() {
            Some(actual) if actual as usize == expected => {}
            None if t.names.len() == expected => {
                t.insert(name);
            }
            actual => {
                return Err(format!(
                    "atom id mismatch for {name:?}: expected {expected}, got {actual:?}"
                ));
            }
        }
    }
    PROGRAM_NAMES.get_or_init(|| t.names[..len].into());
    PROGRAM_ATOM_RANKS.get_or_init(|| program_atom_ranks(&t.names[..len]));
    Ok(())
}

/// Lazily interned runtime atom: `atom!("EXIT")` evaluates to an `Eterm`.
#[macro_export]
macro_rules! atom {
    ($s:literal) => {{
        static A: ::std::sync::OnceLock<$crate::term::Eterm> = ::std::sync::OnceLock::new();
        *A.get_or_init(|| $crate::atom::atom($s))
    }};
}

#[cfg(test)]
mod tests {
    use super::*;
    use beamc_core::abi;

    #[test]
    fn program_atom_ranks_follow_lexical_order() {
        let names = ["東京", "prefix\0tail", "", "é", "prefix", "\0", "prefixA"];
        let ranks = program_atom_ranks(&names);
        for (a, name_a) in names.iter().enumerate() {
            for (b, name_b) in names.iter().enumerate() {
                assert_eq!(
                    ranks[a].cmp(&ranks[b]),
                    name_a.as_bytes().cmp(name_b.as_bytes())
                );
            }
        }
    }

    #[test]
    fn well_known_ids_match_abi() {
        assert_eq!(lookup("false"), Some(abi::ATOM_FALSE));
        assert_eq!(lookup("true"), Some(abi::ATOM_TRUE));
        assert_eq!(lookup("badrecord"), Some(abi::ATOM_BADRECORD));
        assert_eq!(
            lookup("dynamic_code_loading_disabled"),
            Some(abi::ATOM_DYNAMIC_CODE_DISABLED)
        );
        assert_eq!(name(abi::ATOM_NORMAL), Some("normal"));
    }

    #[test]
    fn intern_is_idempotent_across_threads() {
        let hs: Vec<_> = (0..8)
            .map(|_| {
                std::thread::spawn(|| {
                    (0..200)
                        .map(|i| intern(&format!("atom_t_{i}")))
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        let rs: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        for r in &rs[1..] {
            assert_eq!(r, &rs[0]);
        }
    }

    #[test]
    fn limits_count_unicode_characters_and_cache_does_not_remember_misses() {
        let ascii = "a".repeat(MAX_ATOM_CHARS);
        let unicode = "😀".repeat(MAX_ATOM_CHARS);
        for text in [ascii, unicode] {
            let id = try_intern(&text).expect("exact character limit");
            assert_eq!(lookup(&text), Some(id));
            assert_eq!(try_intern(&format!("{text}x")), Err(AtomLimit));
        }
        let pending = "atom_cache_concurrent_miss_test";
        assert_eq!(lookup(pending), None);
        let id = std::thread::spawn(move || intern(pending))
            .join()
            .expect("other thread inserted the atom");
        assert_eq!(lookup(pending), Some(id));
        assert_eq!(try_intern(pending), Ok(id));
    }
}
