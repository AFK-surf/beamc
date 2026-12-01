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
use std::collections::HashMap;
use std::sync::{OnceLock, RwLock};

/// OTP default `+t` atom table limit.
pub const MAX_ATOMS: usize = 1_048_576;
/// Maximum atom length in characters (OTP limit).
pub const MAX_ATOM_CHARS: usize = 255;

// The prefix is published after the executable's ids have been validated. Its
// entries borrow the existing atom strings and never need the interning lock.
static PROGRAM_NAMES: OnceLock<Box<[&'static str]>> = OnceLock::new();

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

/// Interns `name`, returning its atom id.
pub fn try_intern(name: &str) -> Result<u32, AtomLimit> {
    if name.chars().count() > MAX_ATOM_CHARS {
        return Err(AtomLimit);
    }
    {
        let t = table().read().unwrap_or_else(|e| e.into_inner());
        if let Some(&id) = t.index.get(name) {
            return Ok(id);
        }
    }
    let mut t = table().write().unwrap_or_else(|e| e.into_inner());
    if let Some(&id) = t.index.get(name) {
        return Ok(id);
    }
    if t.names.len() >= MAX_ATOMS {
        return Err(AtomLimit);
    }
    Ok(t.insert(Box::leak(name.to_owned().into_boxed_str())))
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
    let t = table().read().unwrap_or_else(|e| e.into_inner());
    t.index.get(name).copied()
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
        if name.chars().count() > MAX_ATOM_CHARS {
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
}
