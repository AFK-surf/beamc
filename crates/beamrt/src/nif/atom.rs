//! Global atom table (never garbage collected, like ERTS).
//!
//! The first [`abi::WELL_KNOWN_ATOM_COUNT`] ids are pre-assigned by the frozen
//! `beamc_core::abi` contract. This table is the provisional runtime-wide
//! table used by `nif`/`ets`/`dist`; Track 4 may move it into `beamrt::term`
//! without changing ids or the API below.

use beamc_core::abi;
use std::collections::HashMap;
use std::sync::{OnceLock, RwLock};

/// Maximum atom length in characters (OTP limit).
pub const MAX_ATOM_CHARACTERS: usize = 255;
/// Default `+t` atom table limit.
pub const MAX_ATOMS: usize = 1_048_576;

/// Names of the well-known atoms, indexed by their frozen ids in `beamc_core::abi`.
pub const WELL_KNOWN_ATOMS: [&str; abi::WELL_KNOWN_ATOM_COUNT as usize] = [
    "false",
    "true",
    "ok",
    "error",
    "undefined",
    "badarg",
    "badarith",
    "badmatch",
    "function_clause",
    "case_clause",
    "if_clause",
    "undef",
    "badarity",
    "badfun",
    "badmap",
    "badkey",
    "badrecord",
    "system_limit",
    "normal",
    "kill",
    "killed",
    "exit",
    "throw",
    "nil",
    "dynamic_code_loading_disabled",
];

struct AtomTable {
    names: Vec<&'static str>,
    index: HashMap<&'static str, u32>,
}

fn table() -> &'static RwLock<AtomTable> {
    static TABLE: OnceLock<RwLock<AtomTable>> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut t = AtomTable {
            names: Vec::with_capacity(4096),
            index: HashMap::with_capacity(4096),
        };
        for name in WELL_KNOWN_ATOMS {
            let id = t.names.len() as u32;
            t.names.push(name);
            t.index.insert(name, id);
        }
        RwLock::new(t)
    })
}

/// Error returned when an atom cannot be created.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AtomError {
    TooLong,
    TableFull,
}

/// Interns `name` (UTF-8) and returns its atom id.
pub fn intern(name: &str) -> Result<u32, AtomError> {
    if name.chars().count() > MAX_ATOM_CHARACTERS {
        return Err(AtomError::TooLong);
    }
    if let Some(id) = lookup(name) {
        return Ok(id);
    }
    let mut t = table().write().unwrap_or_else(|e| e.into_inner());
    if let Some(&id) = t.index.get(name) {
        return Ok(id);
    }
    if t.names.len() >= MAX_ATOMS {
        return Err(AtomError::TableFull);
    }
    let leaked: &'static str = Box::leak(name.to_owned().into_boxed_str());
    let id = t.names.len() as u32;
    t.names.push(leaked);
    t.index.insert(leaked, id);
    Ok(id)
}

/// Interns an atom, panicking only on table exhaustion / overlong names (runtime-internal names).
pub fn atom(name: &str) -> u32 {
    intern(name).expect("runtime atom must be valid")
}

/// Looks up an existing atom without creating it.
pub fn lookup(name: &str) -> Option<u32> {
    table()
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .index
        .get(name)
        .copied()
}

/// Returns the UTF-8 text of atom `id`.
pub fn name(id: u32) -> Option<&'static str> {
    table()
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .names
        .get(id as usize)
        .copied()
}

/// Number of atoms currently interned.
pub fn count() -> usize {
    table()
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .names
        .len()
}

/// Latin-1 bytes → UTF-8 `String`.
pub fn latin1_to_string(bytes: &[u8]) -> String {
    bytes.iter().map(|&b| b as char).collect()
}

/// UTF-8 text → Latin-1 bytes, or `None` if a code point is above 255.
pub fn string_to_latin1(s: &str) -> Option<Vec<u8>> {
    s.chars().map(|c| u8::try_from(c as u32).ok()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn well_known_ids_are_frozen() {
        assert_eq!(lookup("ok"), Some(abi::ATOM_OK));
        assert_eq!(lookup("badarg"), Some(abi::ATOM_BADARG));
        assert_eq!(
            name(abi::ATOM_DYNAMIC_CODE_DISABLED),
            Some("dynamic_code_loading_disabled")
        );
        let a = intern("beamrt_atom_test").unwrap();
        assert_eq!(intern("beamrt_atom_test").unwrap(), a);
        assert_eq!(name(a), Some("beamrt_atom_test"));
        assert_eq!(intern(&"x".repeat(256)), Err(AtomError::TooLong));
    }
}
