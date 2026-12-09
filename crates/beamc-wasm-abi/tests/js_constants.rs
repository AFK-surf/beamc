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
    value.parse().unwrap_or_else(|_| panic!("{name} = {line}"))
}

#[test]
fn scalar_constants_match() {
    assert_eq!(constant("HOST_ABI_VERSION"), i64::from(HOST_ABI_VERSION));
    assert_eq!(constant("HOST_OK"), i64::from(HOST_OK));
    assert_eq!(constant("HOST_ERROR"), i64::from(HOST_ERROR));
    assert_eq!(constant("HOST_REENTRANT"), i64::from(HOST_REENTRANT));
    // JavaScript sees the all-ones i64 step result as -1n.
    assert_eq!(constant("STEP_ERROR"), STEP_ERROR as i64);
    assert_eq!(constant("MORE_WORK"), i64::from(MORE_WORK));
    assert_eq!(constant("WAIT_TIMER"), i64::from(WAIT_TIMER));
    assert_eq!(constant("IDLE"), i64::from(IDLE));
    assert_eq!(constant("EXITED"), i64::from(EXITED));
}

#[test]
fn reason_table_matches() {
    let table = ABI_TS
        .split("export const HOST_REASONS = Object.freeze({")
        .nth(1)
        .and_then(|rest| rest.split("}").next())
        .expect("abi.ts lacks HOST_REASONS");
    let entries: Vec<(String, i32)> = table
        .split(',')
        .filter_map(|entry| entry.split_once(':'))
        .map(|(name, code)| (name.trim().to_owned(), code.trim().parse().unwrap()))
        .collect();
    let expected: Vec<(String, i32)> = HostReason::ALL
        .iter()
        .map(|reason| (reason.name().to_owned(), reason.code()))
        .collect();
    assert_eq!(entries, expected);
}
