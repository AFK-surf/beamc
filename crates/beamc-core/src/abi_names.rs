//! Static link metadata outside the Charon/Aeneas slices.

use crate::abi;

/// Names of the frozen well-known atoms, indexed by their ABI ids.
pub const WELL_KNOWN_ATOM_NAMES: [&str; abi::WELL_KNOWN_ATOM_COUNT as usize] = {
    let entries = [
        (abi::ATOM_FALSE, "false"),
        (abi::ATOM_TRUE, "true"),
        (abi::ATOM_OK, "ok"),
        (abi::ATOM_ERROR, "error"),
        (abi::ATOM_UNDEFINED, "undefined"),
        (abi::ATOM_BADARG, "badarg"),
        (abi::ATOM_BADARITH, "badarith"),
        (abi::ATOM_BADMATCH, "badmatch"),
        (abi::ATOM_FUNCTION_CLAUSE, "function_clause"),
        (abi::ATOM_CASE_CLAUSE, "case_clause"),
        (abi::ATOM_IF_CLAUSE, "if_clause"),
        (abi::ATOM_UNDEF, "undef"),
        (abi::ATOM_BADARITY, "badarity"),
        (abi::ATOM_BADFUN, "badfun"),
        (abi::ATOM_BADMAP, "badmap"),
        (abi::ATOM_BADKEY, "badkey"),
        (abi::ATOM_BADRECORD, "badrecord"),
        (abi::ATOM_SYSTEM_LIMIT, "system_limit"),
        (abi::ATOM_NORMAL, "normal"),
        (abi::ATOM_KILL, "kill"),
        (abi::ATOM_KILLED, "killed"),
        (abi::ATOM_EXIT, "exit"),
        (abi::ATOM_THROW, "throw"),
        (abi::ATOM_NIL, "nil"),
        (
            abi::ATOM_DYNAMIC_CODE_DISABLED,
            "dynamic_code_loading_disabled",
        ),
    ];
    let mut names = [""; abi::WELL_KNOWN_ATOM_COUNT as usize];
    assert!(entries.len() == names.len());
    let mut i = 0;
    while i < entries.len() {
        let (id, name) = entries[i];
        assert!(id as usize == i);
        names[i] = name;
        i += 1;
    }
    names
};

/// Program descriptor symbol handed to `beamrt_entry_main` by the generated `main`.
pub const PROGRAM_DESC_SYMBOL: &str = "beamc_program_desc";
/// Little-endian magic for the v1 program descriptor (`beamc\0\0\x01`).
pub const PROGRAM_DESC_MAGIC: u64 = u64::from_le_bytes(*b"beamc\0\0\x01");

pub mod tables;
