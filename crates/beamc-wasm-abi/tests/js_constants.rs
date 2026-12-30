//! The JavaScript host package mirrors the host ABI constants in js/beamc-wasm/src/abi.ts.
//! This test keeps that copy equal to this crate, which is their single source.
use beamc_wasm_abi::*;

const ABI_TS: &str = include_str!("../../../js/beamc-wasm/src/abi.ts");

fn constant(name: &str) -> i64 {
    let prefix = format!("export const {name} = ");
    let line = ABI_TS
        .lines()
        .find_map(|line| line.strip_prefix(&prefix))
        .unwrap_or_else(|| panic!("abi.ts lacks {name}"));
    let value = line.trim_end_matches(';').trim_end_matches('n');
    let parsed = match value.strip_prefix("0x") {
        Some(hex) => i64::from_str_radix(hex, 16),
        None => value.parse(),
    };
    parsed.unwrap_or_else(|_| panic!("{name} = {line}"))
}

/// The `{ name: value, ... }` entries of `export const NAME = Object.freeze({ ... })`.
fn frozen_table(name: &str) -> Vec<(String, i64)> {
    ABI_TS
        .split(&format!("export const {name} = Object.freeze({{"))
        .nth(1)
        .and_then(|rest| rest.split('}').next())
        .unwrap_or_else(|| panic!("abi.ts lacks {name}"))
        .split(',')
        .filter_map(|entry| entry.split_once(':'))
        .map(|(key, value)| (key.trim().to_owned(), value.trim().parse().unwrap()))
        .collect()
}

#[test]
fn scalar_constants_match() {
    assert_eq!(constant("HOST_ABI_VERSION"), i64::from(HOST_ABI_VERSION));
    assert_eq!(constant("HOST_OK"), i64::from(HOST_OK));
    assert_eq!(constant("HOST_ERROR"), i64::from(HOST_ERROR));
    assert_eq!(constant("HOST_REENTRANT"), i64::from(HOST_REENTRANT));
    assert_eq!(constant("HOST_BUSY"), i64::from(HOST_BUSY));
    // JavaScript sees the all-ones i64 step result as -1n.
    assert_eq!(constant("STEP_ERROR"), STEP_ERROR as i64);
    assert_eq!(constant("MORE_WORK"), i64::from(MORE_WORK));
    assert_eq!(constant("WAIT_TIMER"), i64::from(WAIT_TIMER));
    assert_eq!(constant("IDLE"), i64::from(IDLE));
    assert_eq!(constant("EXITED"), i64::from(EXITED));
}

#[test]
fn socket_imports_match() {
    let list = ABI_TS
        .split("export const HOST_SOCKETS = Object.freeze([")
        .nth(1)
        .and_then(|rest| rest.split(']').next())
        .expect("abi.ts lacks HOST_SOCKETS");
    let names: Vec<&str> = list.split(',').map(|name| name.trim().trim_matches('\'')).filter(|name| !name.is_empty()).collect();
    assert_eq!(names, HOST_SOCKETS);
}

#[test]
fn reason_table_matches() {
    let expected: Vec<(String, i64)> = HostReason::ALL
        .iter()
        .map(|reason| (reason.name().to_owned(), i64::from(reason.code())))
        .collect();
    assert_eq!(frozen_table("HOST_REASONS"), expected);
}

#[test]
fn fatal_block_matches() {
    let sym = format!("export const SYM_FATAL = '{SYM_FATAL}';");
    assert!(ABI_TS.lines().any(|line| line == sym), "abi.ts lacks {sym}");
    assert_eq!(constant("FATAL_MAGIC"), i64::from(FATAL_MAGIC));
    assert_eq!(constant("FATAL_OUT_OF_MEMORY"), i64::from(FATAL_OUT_OF_MEMORY));
    assert_eq!(constant("FATAL_INTERNAL_ERROR"), i64::from(FATAL_INTERNAL_ERROR));
    assert_eq!(constant("FATAL_BLOCK_BYTES"), size_of::<FatalBlock>() as i64);
    let offsets = [
        ("magic", std::mem::offset_of!(FatalBlock, magic)),
        ("kind", std::mem::offset_of!(FatalBlock, kind)),
        ("requested", std::mem::offset_of!(FatalBlock, requested)),
        ("memory", std::mem::offset_of!(FatalBlock, memory)),
    ];
    let expected: Vec<(String, i64)> = offsets.iter().map(|(name, at)| ((*name).to_owned(), *at as i64)).collect();
    assert_eq!(frozen_table("FATAL_FIELDS"), expected);
}
