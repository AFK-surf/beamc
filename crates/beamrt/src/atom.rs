//! Global, thread-safe atom table.
//!
//! Atom ids `0..WELL_KNOWN_ATOM_COUNT` are pre-assigned by `beamc_core::abi` and seeded
//! here in exactly that order. An executable publishes an immutable atom prefix
//! (`register_static_program_atoms`) so that atom immediates baked into machine
//! code keep the ids the compiler chose. Runtime-internal atoms (e.g.
//! `'EXIT'`, `'DOWN'`) are interned lazily through [`atom!`] so they never shift program ids.
//!
//! Atoms are never garbage collected (same as OTP). Program names borrow the executable's
//! string table and names interned at runtime are leaked.
//!
//! What a program makes at run time ([`try_intern`]) belongs to its scope: the root scope's
//! atoms follow the program's in [`TABLE`], every other scope has [`OwnAtoms`], whose ids start
//! at [`MAX_ATOMS`] and which end with it. The atoms the runtime itself makes ([`intern`],
//! [`atom!`]) are in [`TABLE`] whoever runs, and a scope takes a name of [`words`] from there.

use crate::term::Eterm;
pub use beamc_core::abi_names::WELL_KNOWN_ATOM_NAMES as WELL_KNOWN_ATOMS;
use std::cell::Cell;
use std::cmp::Ordering;
use std::collections::HashMap;
use std::hash::{BuildHasher, RandomState};
use std::sync::{LazyLock, OnceLock, RwLock};

/// OTP default `+t` atom table limit.
pub const MAX_ATOMS: usize = 1_048_576;
/// Maximum atom length in characters (OTP limit).
pub const MAX_ATOM_CHARS: usize = 255;

// Atom IDs fit in an occupied slot without using the empty sentinel.
const EMPTY_SLOT: u32 = u32::MAX;
const SLOT_ID_BITS: u32 = (MAX_ATOMS - 1).ilog2() + 1;
const SLOT_ID_MASK: u32 = (1 << SLOT_ID_BITS) - 1;
const SLOT_TAG_BITS: u32 = u32::BITS - 1 - SLOT_ID_BITS;
const _: () = assert!(SLOT_TAG_BITS > 0);

struct ProgramAtoms {
    names: Box<[&'static str]>,
    slots: Box<[u32]>,
    ranks: Box<[u32]>,
}

impl ProgramAtoms {
    fn new(names: impl ExactSizeIterator<Item = &'static str>) -> Result<Self, String> {
        let len = names.len();
        if len > MAX_ATOMS {
            return Err("program atom table exceeds the atom limit".into());
        }
        let names: Box<[_]> = names.collect();
        // Power-of-two capacity with at most 75% occupancy. Names always
        // stay in compiler order, so each slot needs only an ID and a tag.
        let capacity = (len + len.div_ceil(3)).next_power_of_two();
        let mut program = Self {
            names,
            slots: vec![EMPTY_SLOT; capacity].into_boxed_slice(),
            ranks: Box::new([]),
        };
        for (expected, &name) in program.names.iter().enumerate() {
            if !name_length_ok(name) {
                return Err(format!("program atom {expected} exceeds the length limit"));
            }
            let (slot, tag) = program.slot(name, name_hash(name));
            let word = program.slots[slot];
            if word != EMPTY_SLOT {
                return Err(id_mismatch(name, expected, Some(word & SLOT_ID_MASK)));
            }
            program.slots[slot] = tag | expected as u32;
        }
        program.ranks = program_atom_ranks(&program.names);
        Ok(program)
    }

    #[inline]
    fn slot(&self, name: &str, hash: u64) -> (usize, u32) {
        let mask = self.slots.len() - 1;
        // The 11 high hash bits avoid reading a different atom's string on
        // almost every collision. Keep the top bit clear for the sentinel.
        let tag = ((hash >> (u64::BITS - SLOT_TAG_BITS)) as u32) << SLOT_ID_BITS;
        let mut slot = hash as usize & mask;
        loop {
            let word = self.slots[slot];
            if word == EMPTY_SLOT
                || (word & !SLOT_ID_MASK == tag
                    && self.names[(word & SLOT_ID_MASK) as usize] == name)
            {
                return (slot, tag);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn find(&self, name: &str, hash: u64) -> Option<NameEntry> {
        let word = self.slots[self.slot(name, hash).0];
        if word == EMPTY_SLOT {
            return None;
        }
        let id = word & SLOT_ID_MASK;
        Some((self.names[id as usize], id))
    }
}

static TABLE: AtomTable = AtomTable::new();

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
    let ranks = &TABLE.program.get()?.ranks;
    let a = ranks.get(a as usize)?;
    let b = ranks.get(b as usize)?;
    Some(a.cmp(b))
}

/// A name that was not among the first `of` atoms. Atoms are only ever added: it need not be looked
/// for again before it is added to a table that still has as many.
#[derive(Clone, Copy)]
struct Unknown {
    of: usize,
}

struct Inner {
    first_id: usize,
    /// The id that is one too many.
    end: usize,
    names: Vec<&'static str>,
    index: HashMap<&'static str, u32>,
}

impl Inner {
    fn new() -> RwLock<Self> {
        let mut inner = Self {
            first_id: 0,
            end: MAX_ATOMS,
            names: Vec::with_capacity(WELL_KNOWN_ATOMS.len()),
            index: HashMap::with_capacity(WELL_KNOWN_ATOMS.len()),
        };
        for name in WELL_KNOWN_ATOMS {
            inner.insert(name);
        }
        RwLock::new(inner)
    }

    fn count(&self) -> usize {
        self.first_id + self.names.len()
    }

    fn name(&self, id: usize) -> Option<&'static str> {
        self.names.get(id.checked_sub(self.first_id)?).copied()
    }

    fn find(&self, name: &str) -> Result<NameEntry, Unknown> {
        match self.index.get_key_value(name) {
            Some((&known, &id)) => Ok((known, id)),
            None => Err(Unknown { of: self.count() }),
        }
    }

    /// Adds `name`, unless it is there by now.
    fn create(&mut self, name: &str, unknown: Unknown) -> Option<NameEntry> {
        if self.count() != unknown.of {
            if let Ok(entry) = self.find(name) {
                return Some(entry);
            }
        }
        if self.count() >= self.end {
            return None;
        }
        let known = Box::leak(name.to_owned().into_boxed_str());
        Some((known, self.insert(known)))
    }

    fn insert(&mut self, name: &'static str) -> u32 {
        let id = self.count() as u32;
        self.names.push(name);
        self.index.insert(name, id);
        id
    }
}

/// The atoms made in a scope other than the root's. The names belong to that
/// scope. An unpublished incoming fragment can retain their numeric ids between
/// visits; freeing that fragment does not read names or interpret those ids.
pub(crate) struct OwnAtoms(RwLock<Inner>);

impl OwnAtoms {
    pub(crate) fn new() -> Self {
        words();
        Self(RwLock::new(Inner { first_id: MAX_ATOMS, end: 2 * MAX_ATOMS, names: Vec::new(), index: HashMap::new() }))
    }

    fn find(&self, name: &str) -> Result<NameEntry, Unknown> {
        if let Some((&known, &id)) = words().get_key_value(name) {
            return Ok((known, id));
        }
        self.0.read().unwrap_or_else(|e| e.into_inner()).find(name)
    }

    #[cold]
    fn create(&self, account: &crate::account::Account, name: &str, unknown: Unknown) -> Option<NameEntry> {
        let mut own = self.0.write().unwrap_or_else(|e| e.into_inner());
        // Decoding a message can bill its allocations to a temporary account.
        // Interned names and both table buffers belong to this scope from the
        // instant they are visible, including frees when either buffer grows.
        let _owner = crate::account::switch(Some(account));
        own.create(name, unknown)
    }

    fn name(&self, id: usize) -> Option<&'static str> {
        self.0.read().unwrap_or_else(|e| e.into_inner()).name(id)
    }

    fn count(&self) -> usize {
        self.0.read().unwrap_or_else(|e| e.into_inner()).names.len()
    }

    /// Frees the names.
    ///
    /// # Safety
    /// No thread is in the scope or enters it again. Retained copies of atom
    /// IDs must be discarded without interpreting them.
    pub(crate) unsafe fn clear(&self) {
        let mut own = self.0.write().unwrap_or_else(|e| e.into_inner());
        own.index = HashMap::new();
        for name in std::mem::take(&mut own.names) {
            // SAFETY: `Inner::create` leaked it, and nothing refers to it (above).
            drop(unsafe { Box::from_raw(name as *const str as *mut str) });
        }
    }
}

/// Is `id` an atom only one scope knows?
#[inline]
pub(crate) fn is_own(id: u32) -> bool {
    id as usize >= MAX_ATOMS
}

/// The atoms the runtime makes of its own (its literals, the names of its builtins, those of OTP's
/// emulator), which mean the same in every scope.
fn words() -> &'static HashMap<&'static str, u32> {
    static WORDS: LazyLock<HashMap<&'static str, u32>> = LazyLock::new(|| crate::account::allocations::shared(|| {
        ERTS_ATOMS.lines().chain(RUNTIME_ATOMS.lines()).chain(crate::bif::names()).map(|name| (name, intern(name))).collect()
    }));
    &WORDS
}

struct AtomTable {
    program: OnceLock<ProgramAtoms>,
    dynamic: LazyLock<RwLock<Inner>>,
}

impl AtomTable {
    const fn new() -> Self {
        Self {
            program: OnceLock::new(),
            dynamic: LazyLock::new(Inner::new),
        }
    }

    #[inline]
    fn find(&self, name: &str, hash: u64) -> Result<NameEntry, Unknown> {
        let program = self.program.get();
        if let Some(entry) = program.and_then(|program| program.find(name, hash)) {
            return Ok(entry);
        }

        let dynamic = self.dynamic.read().unwrap_or_else(|e| e.into_inner());
        // A registration can publish while we are taking the lock. The
        // promoted entries have already been removed from the dynamic table.
        if program.is_none() {
            if let Some(entry) = self
                .program
                .get()
                .and_then(|program| program.find(name, hash))
            {
                return Ok(entry);
            }
        }
        dynamic.find(name)
    }

    #[cold]
    fn create(&self, name: &str, hash: u64, unknown: Unknown) -> Option<NameEntry> {
        let mut dynamic = self.dynamic.write().unwrap_or_else(|e| e.into_inner());
        if let Some(entry) = self
            .program
            .get()
            .and_then(|program| program.find(name, hash))
        {
            return Some(entry);
        }
        dynamic.create(name, unknown)
    }

    #[inline]
    fn program_name(&self, id: usize) -> Option<&'static str> {
        self.program.get()?.names.get(id).copied()
    }

    #[cold]
    fn dynamic_name(&self, id: usize) -> Option<&'static str> {
        let dynamic = self.dynamic.read().unwrap_or_else(|e| e.into_inner());
        dynamic.name(id).or_else(|| self.program_name(id))
    }

    fn register(&self, names: impl ExactSizeIterator<Item = &'static str>) -> Result<(), String> {
        let program = ProgramAtoms::new(names)?;
        let mut dynamic = self.dynamic.write().unwrap_or_else(|e| e.into_inner());
        let current = self.program.get();
        let existing = dynamic.count().min(program.names.len());
        for (expected, &name) in program.names[..existing].iter().enumerate() {
            let known = self
                .program_name(expected)
                .or_else(|| dynamic.name(expected));
            if known != Some(name) {
                let actual = current
                    .and_then(|prefix| prefix.find(name, name_hash(name)))
                    .or_else(|| dynamic.find(name).ok());
                return Err(id_mismatch(name, expected, actual.map(|(_, id)| id)));
            }
        }
        if current.is_some() {
            // Keep the first published prefix immutable. A subsequent
            // registration may validate existing IDs and extend the tail.
            for &name in &program.names[existing..] {
                dynamic.insert(name);
            }
        } else {
            let tail = dynamic.names.split_off(existing);
            dynamic.names = tail;
            dynamic.first_id = program.names.len();
            dynamic.index = dynamic
                .names
                .iter()
                .enumerate()
                .map(|(offset, &name)| (name, (dynamic.first_id + offset) as u32))
                .collect();
            // Readers taking the fallback lock see the publication before
            // they can access the shortened dynamic table.
            self.program.get_or_init(|| program);
        }
        Ok(())
    }
}

fn id_mismatch(name: &str, expected: usize, actual: Option<u32>) -> String {
    format!("atom id mismatch for {name:?}: expected {expected}, got {actual:?}")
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

/// What a thread remembers of the names of the scope it is in.
pub(crate) struct NameCache([Option<NameEntry>; NAME_CACHE_SIZE]);

/// Takes this thread's cache out, leaving it empty: the thread enters another scope.
pub(crate) fn take_name_cache() -> NameCache {
    NameCache(NAME_CACHE.with(|cache| std::array::from_fn(|i| cache[i].take())))
}

/// Puts a cache back in place of the present one.
pub(crate) fn put_name_cache(names: NameCache) {
    NAME_CACHE.with(|cache| cache.iter().zip(names.0).for_each(|(slot, entry)| slot.set(entry)));
}

#[inline]
fn name_length_ok(name: &str) -> bool {
    name.len() <= MAX_ATOM_CHARS
        || (name.len() <= MAX_ATOM_CHARS * 4 && name.chars().count() <= MAX_ATOM_CHARS)
}

#[inline]
fn name_hash(name: &str) -> u64 {
    const MIX: u64 = 0x9E37_79B9_7F4A_7C15;
    let (words, rest) = name.as_bytes().as_chunks::<8>();
    static SEED: LazyLock<u64> = LazyLock::new(|| RandomState::new().hash_one(0u8));
    let mut hash = *SEED ^ name.len() as u64;
    for &word in words {
        hash = (hash.rotate_left(5) ^ u64::from_le_bytes(word)).wrapping_mul(MIX);
    }
    let last = rest
        .iter()
        .rev()
        .fold(0u64, |word, &byte| (word << 8) | u64::from(byte));
    hash = (hash.rotate_left(5) ^ last).wrapping_mul(MIX);
    // The static index uses low bits for the bucket and high bits for the
    // tag. Mix both ends after processing strings with common prefixes.
    let hash = (hash ^ (hash >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let hash = (hash ^ (hash >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    hash ^ (hash >> 31)
}

#[inline]
fn lookup_cached(name: &str, miss: impl FnOnce(u64) -> Option<NameEntry>) -> Option<u32> {
    let hash = name_hash(name);
    let index = (hash >> (64 - NAME_CACHE_SIZE.ilog2())) as usize;
    if let Ok(Some(id)) = NAME_CACHE.try_with(|cache| {
        let (known, id) = cache[index].get()?;
        (known == name).then_some(id)
    }) {
        return Some(id);
    }
    // Atom entries are immutable. A miss can become a hit as soon as another
    // thread interns the name, so only successful lookups populate the cache.
    let entry = miss(hash)?;
    let _ = NAME_CACHE.try_with(|cache| cache[index].set(Some(entry)));
    Some(entry.1)
}

/// `name` as the running process knows it, if it does.
#[inline]
fn find(name: &str, hash: u64) -> Result<NameEntry, Unknown> {
    match crate::scope::running() {
        Some(scope) => match &scope.atoms {
            None => TABLE.find(name, hash),
            Some(own) => match TABLE.program.get().and_then(|program| program.find(name, hash)) {
                Some(entry) => Ok(entry),
                None => own.find(name),
            },
        },
        None => TABLE.find(name, hash),
    }
}

#[cold]
fn create(name: &str, hash: u64, unknown: Unknown) -> Option<NameEntry> {
    if let Some(scope) = crate::scope::running() {
        if let Some(own) = &scope.atoms {
            return own.create(scope.account(), name, unknown);
        }
    }
    TABLE.create(name, hash, unknown)
}

/// Interns the text `name` of the running process in its scope, returning its atom id.
pub fn try_intern(name: &str) -> Result<u32, AtomLimit> {
    if !name_length_ok(name) {
        return Err(AtomLimit);
    }
    lookup_cached(name, |hash| find(name, hash).map_or_else(|unknown| create(name, hash, unknown), Some)).ok_or(AtomLimit)
}

/// The atom of a name of the runtime's own or of the program, the same in every scope (panics only
/// if the atom table overflows, which OTP treats as fatal too). Text that a process gives goes to
/// [`try_intern`].
pub fn intern(name: &str) -> u32 {
    if !name_length_ok(name) {
        panic!("atom name too long");
    }
    lookup_cached(name, |hash| {
        TABLE.find(name, hash).map_or_else(|unknown| {
            debug_assert!(crate::scope::running().is_none_or(|scope| scope.atoms.is_none() || words().contains_key(name)), "{name} is not in `words`");
            TABLE.create(name, hash, unknown)
        }, Some)
    })
    .expect("atom table full")
}

/// The term of [`intern`].
pub fn atom(name: &str) -> Eterm {
    Eterm::from_atom(intern(name))
}

/// Atoms that OTP 29.1.2's emulator makes before anything runs, sorted, one a line: those of its tables, the
/// names of HTTP headers and methods, those of the network driver (`scripts/specfuzz/erts-atoms.py`).
const ERTS_ATOMS: &str = include_str!("erts_atoms.txt");
/// The other atoms the runtime's sources name, sorted, one a line.
const RUNTIME_ATOMS: &str = include_str!("runtime_atoms.txt");

/// The atom `name`, if a program may take it to be there (`list_to_existing_atom`). The runtime makes the
/// atoms of its own words when it first needs them, so one that OTP always has is made here at the latest.
pub fn lookup_existing(name: &str) -> Option<u32> {
    lookup(name).or_else(|| is_erts_atom(name).then(|| intern(name)))
}

fn is_erts_atom(name: &str) -> bool {
    let (mut lo, mut hi) = (0, ERTS_ATOMS.len());
    while lo < hi {
        // The line that the middle is in.
        let mid = lo + (hi - lo) / 2;
        let start = ERTS_ATOMS.as_bytes()[..mid].iter().rposition(|&b| b == b'\n').map_or(0, |i| i + 1);
        let end = mid + ERTS_ATOMS.as_bytes()[mid..].iter().position(|&b| b == b'\n').unwrap();
        match ERTS_ATOMS.as_bytes()[start..end].cmp(name.as_bytes()) {
            Ordering::Equal => return true,
            Ordering::Less => lo = end + 1,
            Ordering::Greater => hi = start,
        }
    }
    false
}

/// Looks up an atom that is in the table.
pub fn lookup(name: &str) -> Option<u32> {
    if name.len() > MAX_ATOM_CHARS * 4 {
        return None;
    }
    lookup_cached(name, |hash| find(name, hash).ok())
}

/// Returns the text of atom `id`.
#[inline]
pub fn name(id: u32) -> Option<&'static str> {
    let i = id as usize;
    WELL_KNOWN_ATOMS
        .get(i)
        .copied()
        .or_else(|| TABLE.program_name(i))
        .or_else(|| dynamic_name(id))
}

#[cold]
fn dynamic_name(id: u32) -> Option<&'static str> {
    if is_own(id) {
        crate::scope::running()?.atoms.as_ref()?.name(id as usize)
    } else {
        TABLE.dynamic_name(id as usize)
    }
}

/// Atom `id` is in the program's linked atom table. The others are made at run time: the names of the
/// runtime's own builtins that the program does not mention, and what a module attribute holds.
pub(crate) fn is_linked(id: u32) -> bool {
    TABLE.program_name(id as usize).is_some()
}

/// Makes the atoms known so far the program's linked atom table.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn link_known() {
    let names: Vec<_> = (0..count() as u32).map(|id| name(id).unwrap()).collect();
    register_static_program_atoms(names.into_iter()).unwrap();
}

/// Number of atoms the running process can know of.
pub fn count() -> usize {
    match crate::scope::running().as_ref().and_then(|scope| scope.atoms.as_ref()) {
        None => TABLE.dynamic.read().unwrap_or_else(|e| e.into_inner()).count(),
        Some(own) => TABLE.program.get().map_or(0, |program| program.names.len()) + own.count(),
    }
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
    TABLE.register(names)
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

    fn make(table: &AtomTable, name: &str) -> Option<NameEntry> {
        let hash = name_hash(name);
        table.find(name, hash).map_or_else(|unknown| table.create(name, hash, unknown), Some)
    }

    use beamc_core::abi;

    fn program_names(extra: &[&'static str]) -> Vec<&'static str> {
        let mut names = WELL_KNOWN_ATOMS.to_vec();
        names.extend_from_slice(extra);
        names
    }

    #[test]
    fn matching_program_tags_still_require_equal_names() {
        let program = ProgramAtoms::new(["first", "second"].into_iter()).unwrap();
        let hash = name_hash("first");
        assert_eq!(program.find("first", hash), Some(("first", 0)));
        assert_eq!(program.find("unrelated", hash), None);
        assert_eq!(
            program.find("second", name_hash("second")),
            Some(("second", 1))
        );
    }

    #[test]
    fn registration_promotes_existing_atoms_and_keeps_the_dynamic_tail() {
        let table = AtomTable::new();
        let first = WELL_KNOWN_ATOMS.len() as u32;
        assert_eq!(make(&table, "東京").unwrap().1, first);
        assert_eq!(
            make(&table, "tail").unwrap().1,
            first + 1
        );
        let names = program_names(&["東京"]);
        table.register(names.iter().copied()).unwrap();
        table.register(names.iter().copied()).unwrap();

        let prefix = table.program.get().unwrap();
        for (id, &name) in names.iter().enumerate() {
            assert_eq!(prefix.find(name, name_hash(name)), Some((name, id as u32)));
            assert_eq!(table.program_name(id), Some(name));
        }
        assert_eq!(
            table.find("tail", name_hash("tail")).ok(),
            Some(("tail", first + 1))
        );
        assert_eq!(table.dynamic_name((first + 1) as usize), Some("tail"));
        let dynamic = table.dynamic.read().unwrap();
        assert_eq!(dynamic.names, ["tail"]);
        assert_eq!(dynamic.index.len(), 1);
        assert_eq!(dynamic.count(), first as usize + 2);
        drop(dynamic);

        let extension = program_names(&["東京", "tail", "extended"]);
        table.register(extension.into_iter()).unwrap();
        assert_eq!(
            table.find("extended", name_hash("extended")).ok(),
            Some(("extended", first + 2))
        );
        assert_eq!(
            make(&table, "later").unwrap().1,
            first + 3
        );
        assert_eq!(prefix.names.len(), first as usize + 1);
    }

    #[test]
    fn registration_rejects_invalid_ids_and_names_before_publishing() {
        let table = AtomTable::new();
        let first = WELL_KNOWN_ATOMS.len();
        let duplicates = program_names(&["repeat", "repeat"]);
        let err = table.register(duplicates.into_iter()).unwrap_err();
        assert_eq!(err, id_mismatch("repeat", first + 1, Some(first as u32)));
        assert!(table.register(["true"].into_iter()).is_err());
        let too_long = Box::leak("a".repeat(MAX_ATOM_CHARS + 1).into_boxed_str());
        assert!(table
            .register(program_names(&[too_long]).into_iter())
            .is_err());
        assert!(table.program.get().is_none());
        assert_eq!(table.dynamic.read().unwrap().count(), first);

        table
            .register(program_names(&["registered"]).into_iter())
            .unwrap();
        assert!(table
            .register(program_names(&["mismatch"]).into_iter())
            .is_err());
        assert_eq!(
            table.find("registered", name_hash("registered")).ok(),
            Some(("registered", first as u32))
        );
        assert_eq!(table.find("mismatch", name_hash("mismatch")).ok(), None);
    }

    /// `Spec.RuntimeAtomsAgree` (proofs/BeamcProofs/Spec/RuntimeAtoms.lean, the premise
    /// `NativeModel.InternedAtomsAgree`): each atom the runtime interns by name for a field of
    /// the runtime model gets the program table's id when the table has the name, and otherwise
    /// an id past the table, so it never names another atom of the program.
    #[test]
    fn runtime_model_atoms_agree_with_the_program_table() {
        const RUNTIME_MODEL_ATOMS: [&str; 9] = [
            "erlang",
            "load_nif",
            "try_clause",
            "EXIT",
            "infinity",
            "timeout_value",
            "all",
            "badfield",
            "novalue",
        ];
        for extra in [&["m"][..], &["m", "load_nif", "novalue", "EXIT"][..]] {
            let table = AtomTable::new();
            let names = program_names(extra);
            table.register(names.iter().copied()).unwrap();
            for name in RUNTIME_MODEL_ATOMS {
                let id = make(&table, name).unwrap().1 as usize;
                let agrees = match names.iter().position(|&n| n == name) {
                    Some(at) => id == at,
                    None => id >= names.len(),
                };
                assert!(agrees, "{name} interned as {id} with program table {extra:?}");
            }
        }
    }

    #[test]
    fn what_the_emulator_always_has_exists() {
        let names: Vec<_> = ERTS_ATOMS.lines().collect();
        assert!(names.len() > 1100 && names.is_sorted() && ERTS_ATOMS.ends_with('\n'));
        for name in &names {
            assert_eq!(super::name(lookup_existing(name).unwrap()), Some(*name));
        }
        for other in ["zz_no_such_atom", "nopro", "noprocc", "a\nb", "\n", "\u{ff}", "abandoned\nabort"] {
            assert_eq!(lookup_existing(other), None, "{other:?}");
        }
    }

    /// Every atom literal of the sources is in `erts_atoms.txt` or `runtime_atoms.txt`, and so means
    /// the same in every scope.
    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn the_atoms_of_the_sources_are_listed() {
        assert!(RUNTIME_ATOMS.lines().is_sorted() && RUNTIME_ATOMS.ends_with('\n'));
        assert!(RUNTIME_ATOMS.lines().all(|name| !is_erts_atom(name)));
        let mut missing = std::collections::BTreeSet::new();
        for (file, line) in crate::rt_calls::tests::source_lines() {
            for way in ["atom!(\"", "atom(\"", "a(\"", "intern(\""] {
                for (at, _) in line.match_indices(way) {
                    // The end of a longer name is another function.
                    if line[..at].ends_with(|c: char| c.is_alphanumeric() || c == '_') {
                        continue;
                    }
                    let name = line[at + way.len()..].split('"').next().unwrap();
                    if !is_erts_atom(name) && !RUNTIME_ATOMS.lines().any(|listed| listed == name) {
                        missing.insert(format!("{file}: {name}"));
                    }
                }
            }
        }
        assert_eq!(missing, Default::default());
    }

    #[test]
    fn atoms_of_a_scope_are_its_own_and_end_with_it() {
        let own = OwnAtoms::new();
        let account = crate::account::Account::limited(u64::MAX);
        assert_eq!(own.find("own").ok(), None);
        let (_, id) = own.create(&account, "own", Unknown { of: MAX_ATOMS }).unwrap();
        assert!(is_own(id));
        assert_eq!(own.create(&account, "own", Unknown { of: MAX_ATOMS }), Some(("own", id)));
        assert_eq!(own.name(id as usize), Some("own"));
        assert_eq!(own.count(), 1);
        // What the runtime names is the same atom everywhere, whether it has been needed yet or not.
        for name in ["EXIT", "standard_error", "make_tuple"] {
            assert_eq!(own.find(name).ok().map(|(_, id)| id), Some(intern(name)));
        }
        let mine = "an_atom_of_the_root_scope_only";
        assert!(!is_own(intern(mine)));
        assert_eq!(own.find(mine).ok(), None);
    }

    #[test]
    fn atom_limit_includes_the_program_prefix() {
        let table = AtomTable::new();
        assert!(table
            .register(std::iter::repeat_n("", MAX_ATOMS + 1))
            .is_err());
        // Model the two slots at the end of a large table without allocating
        // a million strings during every unit-test run.
        *table.dynamic.write().unwrap() = Inner {
            first_id: MAX_ATOMS - 1,
            end: MAX_ATOMS,
            names: Vec::new(),
            index: HashMap::new(),
        };
        assert_eq!(
            make(&table, "last"),
            Some(("last", (MAX_ATOMS - 1) as u32))
        );
        assert_eq!(make(&table, "overflow"), None);
        assert_eq!(
            make(&table, "last"),
            Some(("last", (MAX_ATOMS - 1) as u32))
        );
        assert_eq!(table.dynamic.read().unwrap().count(), MAX_ATOMS);
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn concurrent_readers_keep_the_same_ids_during_publication() {
        use std::sync::Barrier;

        let table = AtomTable::new();
        let first = WELL_KNOWN_ATOMS.len() as u32;
        assert_eq!(
            make(&table, "promoted").unwrap().1,
            first
        );
        let start = Barrier::new(9);
        std::thread::scope(|scope| {
            for _ in 0..8 {
                scope.spawn(|| {
                    start.wait();
                    for _ in 0..200 {
                        assert_eq!(
                            table.find("promoted", name_hash("promoted")).ok(),
                            Some(("promoted", first))
                        );
                        assert_eq!(table.dynamic_name(first as usize), Some("promoted"));
                        assert_eq!(
                            make(&table, "tail").unwrap().1,
                            first + 1
                        );
                    }
                });
            }
            start.wait();
            table
                .register(program_names(&["promoted"]).into_iter())
                .unwrap();
        });
        assert_eq!(table.program_name(first as usize), Some("promoted"));
        assert_eq!(table.dynamic.read().unwrap().names, ["tail"]);
    }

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

    #[cfg(not(target_arch = "wasm32"))]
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
        #[cfg(not(target_arch = "wasm32"))]
        let id = std::thread::spawn(move || intern(pending))
            .join()
            .expect("other thread inserted the atom");
        #[cfg(target_arch = "wasm32")]
        let id = intern(pending);
        assert_eq!(lookup(pending), Some(id));
        assert_eq!(try_intern(pending), Ok(id));
    }
}
