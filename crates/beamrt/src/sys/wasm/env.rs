//! The reactor's process environment. The host can seed and change it with
//! `beamrt_wasm_setenv` between steps; `os:putenv/2` and `os:unsetenv/1` change it in place.

use core::cell::RefCell;
use std::collections::BTreeMap;

thread_local! {
    static VARS: RefCell<BTreeMap<String, String>> = const { RefCell::new(BTreeMap::new()) };
}

/// A name `os:putenv/2` and the host may set: nonempty, without `=` or NUL.
pub(crate) fn valid_key(key: &str) -> bool {
    !key.is_empty() && !key.contains(['=', '\0'])
}

pub(crate) fn var(key: &str) -> Option<String> {
    VARS.with_borrow(|vars| vars.get(key).cloned())
}

pub(crate) fn vars() -> Vec<(String, String)> {
    VARS.with_borrow(|vars| vars.iter().map(|(k, v)| (k.clone(), v.clone())).collect())
}

pub(crate) fn set_var(key: &str, value: &str) {
    VARS.with_borrow_mut(|vars| vars.insert(key.to_owned(), value.to_owned()));
}

pub(crate) fn remove_var(key: &str) {
    VARS.with_borrow_mut(|vars| vars.remove(key));
}
