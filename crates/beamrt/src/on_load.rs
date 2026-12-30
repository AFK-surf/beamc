//! Activation of linked OTP on-load callbacks through the stock boot handler.

use crate::atom::atom;
use crate::bif::{BifResult, Exc};
use crate::heap;
use crate::process::Process;
use crate::program::OnLoad;
use crate::{scheduler, Eterm};
use beamc_core::abi_names::tables::ON_LOAD_DIGEST_LEN;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, OnceLock};

static HOOKS: OnceLock<Registry> = OnceLock::new();

struct Registry {
    // Indexed by atom ID. A set bit gates a linked hook until it succeeds.
    // Failed and unrequested hooks keep their own bits set.
    blocked: Box<[AtomicU64]>,
    loading: Mutex<Hooks>,
}

impl Registry {
    fn new(hooks: Hooks) -> Self {
        let words = hooks
            .modules
            .last_key_value()
            .map_or(0, |(&module, _)| module as usize / 64 + 1);
        let mut blocked: Box<[_]> = (0..words).map(|_| AtomicU64::new(0)).collect();
        for &module in hooks.modules.keys() {
            let (word, mask) = Self::slot(module);
            *blocked[word].get_mut() |= mask;
        }
        let registry = Self {
            blocked,
            loading: Mutex::new(hooks),
        };
        crate::account::allocations::make_lock(&registry.loading);
        registry
    }

    fn slot(module: u32) -> (usize, u64) {
        (module as usize / 64, 1 << (module % 64))
    }

    #[inline]
    fn can_call(&self, module: u32, process: Option<Eterm>) -> bool {
        let (word, mask) = Self::slot(module);
        if self
            .blocked
            .get(word)
            .is_none_or(|word| word.load(Ordering::Acquire) & mask == 0)
        {
            return true;
        }
        let Some(process) = process else {
            return false;
        };
        let hooks = self
            .loading
            .lock()
            .unwrap_or_else(|error| error.into_inner());
        hooks.modules.get(&module).is_some_and(|hook| {
            hook.state == State::Loaded || hook.state == State::Running(process)
        })
    }

    fn publish_loaded(&self, module: u32) {
        let (word, mask) = Self::slot(module);
        self.blocked[word].fetch_and(!mask, Ordering::Release);
    }
}

#[derive(Default)]
struct Hooks {
    modules: BTreeMap<u32, Hook>,
    prepared: BTreeMap<u64, u32>,
}

struct Hook {
    entry: usize,
    digest: [u8; ON_LOAD_DIGEST_LEN],
    state: State,
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum State {
    Linked,
    Prepared(u64),
    Queued,
    Running(Eterm),
    Loaded,
    Failed,
}

pub(crate) fn initialize(entries: &[OnLoad]) -> Result<(), &'static str> {
    let mut hooks = Hooks::default();
    for entry in entries {
        let module = entry
            .module
            .ok_or("OTP boot requires module-aware on-load metadata")?;
        let digest = entry
            .digest
            .ok_or("OTP boot requires on-load object digests")?;
        if hooks
            .modules
            .insert(
                module,
                Hook {
                    entry: entry.entry,
                    digest,
                    state: State::Linked,
                },
            )
            .is_some()
        {
            return Err("multiple on-load hooks for a module");
        }
    }
    HOOKS
        .set(Registry::new(hooks))
        .map_err(|_| "on-load registry already initialized")
}

pub(crate) fn enabled() -> bool {
    HOOKS.get().is_some()
}

#[inline]
pub(crate) fn is_available(module: Eterm) -> bool {
    can_call(module, None)
}

#[inline]
pub(crate) fn can_call_nif(module: Eterm, process: Eterm) -> bool {
    can_call(module, Some(process))
}

#[inline]
fn can_call(module: Eterm, process: Option<Eterm>) -> bool {
    HOOKS
        .get()
        .is_none_or(|hooks| !module.is_atom() || hooks.can_call(module.atom_id(), process))
}

/// `erlang:prepare_loading/2` for a module with an on-load callback: accepts the object
/// file the module was compiled from, which the stock loader reads from the code path of
/// a release on disk and which is checked against the digest the compiler recorded.
///
/// The executable's own release tree has no object code. In the object file's place it
/// holds that digest itself (`beamc` puts it there for every such module), and that is
/// accepted too: it is what the check would compute.
pub(crate) fn prepare(p: &mut Process, module: Eterm, bytes: &[u8]) -> Option<Eterm> {
    let hooks = &HOOKS.get()?.loading;
    let id = module.atom_id();
    let accepted = {
        let hooks = hooks.lock().unwrap_or_else(|error| error.into_inner());
        let hook = hooks.modules.get(&id)?;
        match hook.state {
            State::Linked | State::Prepared(_) => hook.digest,
            _ => return None,
        }
    };
    if !accepts(&accepted, bytes) {
        return None;
    }
    let mut hooks = hooks.lock().unwrap_or_else(|error| error.into_inner());
    let hook = hooks.modules.get_mut(&id)?;
    let reference = match hook.state {
        State::Linked => {
            let reference = scheduler::new_ref_id();
            hook.state = State::Prepared(reference);
            hooks.prepared.insert(reference, id);
            reference
        }
        State::Prepared(reference) => reference,
        _ => return None,
    };
    Some(heap::make_ref(p, reference, 0))
}

/// Whether `bytes` is the object file with this digest, or the digest standing for it.
fn accepts(digest: &[u8; ON_LOAD_DIGEST_LEN], bytes: &[u8]) -> bool {
    bytes == digest || Sha256::digest(bytes)[..] == digest[..]
}

fn reference(term: Eterm) -> Result<u64, Exc> {
    if !term.is_local_ref() {
        return Err(Exc::badarg());
    }
    let (words, count) = crate::term::local_ref_words(term);
    if count != 2 {
        return Err(Exc::badarg());
    }
    Ok(u64::from(words[0]) | (u64::from(words[1]) << 32))
}

pub(crate) fn has_prepared(_: &mut Process, args: &[Eterm]) -> BifResult {
    let reference = reference(args[0])?;
    let hooks = &HOOKS.get().ok_or_else(Exc::badarg)?.loading;
    let hooks = hooks.lock().unwrap_or_else(|error| error.into_inner());
    if !hooks.prepared.contains_key(&reference) {
        return Err(Exc::badarg());
    }
    Ok(Eterm::TRUE)
}

pub(crate) fn queue(p: &mut Process, prepared: Eterm) -> BifResult {
    let reference = reference(prepared)?;
    let hooks = &HOOKS.get().ok_or_else(Exc::badarg)?.loading;
    let mut hooks = hooks.lock().unwrap_or_else(|error| error.into_inner());
    let module = hooks.prepared.remove(&reference).ok_or_else(Exc::badarg)?;
    hooks
        .modules
        .get_mut(&module)
        .ok_or_else(Exc::badarg)?
        .state = State::Queued;
    let modules = heap::make_list(p, &[Eterm::from_atom(module)]);
    Ok(heap::make_tuple(p, &[atom("on_load"), modules]))
}

/// `erlang:call_on_load_function/1`: goes on in the hook of the module, as the process it is loaded by.
pub(crate) fn call(p: &mut Process, args: &[Eterm]) -> BifResult {
    let module = args[0];
    if !module.is_atom() {
        return Err(Exc::badarg());
    }
    let hooks = &HOOKS.get().ok_or_else(Exc::badarg)?.loading;
    let mut hooks = hooks.lock().unwrap_or_else(|error| error.into_inner());
    let hook = hooks
        .modules
        .get_mut(&module.atom_id())
        .ok_or_else(Exc::badarg)?;
    if hook.state != State::Queued {
        return Err(Exc::badarg());
    }
    hook.state = State::Running(p.pid());
    Err(Exc::enter(hook.entry))
}

pub(crate) fn finish(_: &mut Process, args: &[Eterm]) -> BifResult {
    let [module, keep] = args else {
        return Err(Exc::badarg());
    };
    if !module.is_atom() || (*keep != Eterm::TRUE && *keep != Eterm::FALSE) {
        return Err(Exc::badarg());
    }
    let registry = HOOKS.get().ok_or_else(Exc::badarg)?;
    let mut hooks = registry
        .loading
        .lock()
        .unwrap_or_else(|error| error.into_inner());
    let hook = hooks
        .modules
        .get_mut(&module.atom_id())
        .ok_or_else(Exc::badarg)?;
    if !matches!(hook.state, State::Running(_)) {
        return Err(Exc::badarg());
    }
    if *keep == Eterm::TRUE {
        hook.state = State::Loaded;
        registry.publish_loaded(module.atom_id());
    } else {
        hook.state = State::Failed;
    }
    Ok(Eterm::TRUE)
}

/// What others can see of this module's shared state (`rt_calls`), after a change of it if asked.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn world(change: bool) -> String {
    if change {
        HOOKS.get_or_init(|| Registry::new(Hooks { modules: BTreeMap::new(), prepared: BTreeMap::new() }));
    }
    format!("{:?}", HOOKS.get().map(|r| r.blocked.iter().map(|word| word.load(Ordering::SeqCst)).collect::<Vec<_>>()))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(not(target_arch = "wasm32"))]
    use std::sync::mpsc;
    #[cfg(not(target_arch = "wasm32"))]
    use std::time::Duration;

    #[test]
    fn the_object_file_or_its_digest_is_accepted() {
        let object = b"FOR1 an object file";
        let digest: [u8; ON_LOAD_DIGEST_LEN] = Sha256::digest(object).into();
        assert!(accepts(&digest, object));
        assert!(accepts(&digest, &digest));
        assert!(!accepts(&digest, b"FOR1 another object file"));
        assert!(!accepts(&digest, &digest[..31]));
        assert!(!accepts(&digest, &[0; ON_LOAD_DIGEST_LEN]));
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn callable_modules_do_not_wait_for_the_loader() {
        let mut hooks = Hooks::default();
        for (module, state) in [
            (64, State::Loaded),
            (65, State::Linked),
            (66, State::Failed),
        ] {
            hooks.modules.insert(
                module,
                Hook {
                    entry: 0,
                    digest: [0; ON_LOAD_DIGEST_LEN],
                    state,
                },
            );
        }
        let registry = Registry::new(hooks);
        registry.publish_loaded(64);
        let registry = &registry;
        let loader = registry.loading.lock().unwrap();
        let (send, received) = mpsc::channel();
        std::thread::scope(|scope| {
            scope.spawn(move || {
                let caller = Some(Eterm::from_pid(1));
                send.send([
                    registry.can_call(63, caller),
                    registry.can_call(64, caller),
                    registry.can_call(65, None),
                    registry.can_call(66, None),
                ])
                .unwrap();
            });
            let result = received.recv_timeout(Duration::from_secs(5));
            drop(loader);
            assert_eq!(result.unwrap(), [true, true, false, false]);
        });
    }
}
