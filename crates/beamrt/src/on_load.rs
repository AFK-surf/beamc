//! Activation of linked OTP on-load callbacks through the stock boot handler.

use crate::atom::atom;
use crate::bif::{BifResult, Exc};
use crate::heap;
use crate::process::Process;
use crate::program::OnLoad;
use crate::{scheduler, Eterm};
use beamc_core::abi;
use beamc_core::abi_names::tables::ON_LOAD_DIGEST_LEN;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::sync::{Mutex, OnceLock};

static HOOKS: OnceLock<Mutex<Hooks>> = OnceLock::new();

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
        .set(Mutex::new(hooks))
        .map_err(|_| "on-load registry already initialized")
}

pub(crate) fn enabled() -> bool {
    HOOKS.get().is_some()
}

pub(crate) fn is_available(module: Eterm) -> bool {
    can_call(module, None)
}

pub(crate) fn can_call_nif(module: Eterm, process: Eterm) -> bool {
    can_call(module, Some(process))
}

fn can_call(module: Eterm, process: Option<Eterm>) -> bool {
    if !module.is_atom() {
        return true;
    }
    HOOKS.get().is_none_or(|hooks| {
        let hooks = hooks.lock().unwrap_or_else(|error| error.into_inner());
        hooks
            .modules
            .get(&module.atom_id())
            .is_none_or(|hook| match hook.state {
                State::Loaded => true,
                State::Running(owner) => process == Some(owner),
                _ => false,
            })
    })
}

pub(crate) fn prepare(p: &mut Process, module: Eterm, bytes: &[u8]) -> Option<Eterm> {
    let hooks = HOOKS.get()?;
    let id = module.atom_id();
    let accepted = {
        let hooks = hooks.lock().unwrap_or_else(|error| error.into_inner());
        let hook = hooks.modules.get(&id)?;
        match hook.state {
            State::Linked | State::Prepared(_) => hook.digest,
            _ => return None,
        }
    };
    if Sha256::digest(bytes)[..] != accepted {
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

fn reference(term: Eterm) -> Result<u64, Exc> {
    if !term.is_boxed() || term.subtag() != abi::HDR_REF {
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
    let hooks = HOOKS.get().ok_or_else(Exc::badarg)?;
    let hooks = hooks.lock().unwrap_or_else(|error| error.into_inner());
    if !hooks.prepared.contains_key(&reference) {
        return Err(Exc::badarg());
    }
    Ok(Eterm::TRUE)
}

pub(crate) fn queue(p: &mut Process, prepared: Eterm) -> BifResult {
    let reference = reference(prepared)?;
    let hooks = HOOKS.get().ok_or_else(Exc::badarg)?;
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

pub(crate) fn start(module: Eterm, process: Eterm) -> Result<usize, Exc> {
    if !module.is_atom() {
        return Err(Exc::badarg());
    }
    let hooks = HOOKS.get().ok_or_else(Exc::badarg)?;
    let mut hooks = hooks.lock().unwrap_or_else(|error| error.into_inner());
    let hook = hooks
        .modules
        .get_mut(&module.atom_id())
        .ok_or_else(Exc::badarg)?;
    if hook.state != State::Queued {
        return Err(Exc::badarg());
    }
    hook.state = State::Running(process);
    Ok(hook.entry)
}

pub(crate) fn finish(_: &mut Process, args: &[Eterm]) -> BifResult {
    let [module, keep] = args else {
        return Err(Exc::badarg());
    };
    if !module.is_atom() || (*keep != Eterm::TRUE && *keep != Eterm::FALSE) {
        return Err(Exc::badarg());
    }
    let hooks = HOOKS.get().ok_or_else(Exc::badarg)?;
    let mut hooks = hooks.lock().unwrap_or_else(|error| error.into_inner());
    let hook = hooks
        .modules
        .get_mut(&module.atom_id())
        .ok_or_else(Exc::badarg)?;
    if !matches!(hook.state, State::Running(_)) {
        return Err(Exc::badarg());
    }
    hook.state = if *keep == Eterm::TRUE {
        State::Loaded
    } else {
        State::Failed
    };
    Ok(Eterm::TRUE)
}
