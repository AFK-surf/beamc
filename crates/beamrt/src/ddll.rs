//! Linked-in driver introspection and the OTP protocol for an unavailable dynamic driver loader.

use crate::atom::{atom, name};
use crate::bif::{BifResult, Exc};
use crate::binary::flatten_iolist;
use crate::heap::{make_charlist, make_list, make_ref, make_tuple};
use crate::{process::Process, scheduler, Eterm};

// The runtime's built-in port implementations are selected by open_port's name
// tuple. They are not named entries in the linked-in Erlang driver registry.
const LINKED_IN_DRIVERS: &[&str] = &[];

fn is_linked_in(term: Eterm) -> Result<bool, Exc> {
    if term.is_atom() {
        let name = name(term.atom_id())
            .filter(|s| !s.is_empty())
            .ok_or_else(Exc::badarg)?;
        return Ok(LINKED_IN_DRIVERS.contains(&name));
    }
    let mut bytes = Vec::new();
    flatten_iolist(term, &mut bytes).map_err(|_| Exc::badarg())?;
    let prefix = bytes.split(|b| *b == 0).next().unwrap_or_default();
    Ok(LINKED_IN_DRIVERS
        .iter()
        .any(|name| name.as_bytes() == prefix))
}

pub(crate) fn loaded_drivers(p: &mut Process, _: &[Eterm]) -> BifResult {
    let names: Vec<Eterm> = LINKED_IN_DRIVERS
        .iter()
        .map(|name| make_charlist(p, name))
        .collect();
    let list = make_list(p, &names);
    Ok(make_tuple(p, &[Eterm::OK, list]))
}

pub(crate) fn info(_: &mut Process, args: &[Eterm]) -> BifResult {
    if !is_linked_in(args[0])? {
        return Err(Exc::badarg());
    }
    match atom_name(args[1]) {
        "linked_in_driver" => Ok(Eterm::TRUE),
        "permanent" => Ok(Eterm::FALSE),
        "processes" | "driver_options" | "port_count" | "awaiting_load" | "awaiting_unload" => {
            Ok(atom("linked_in_driver"))
        }
        _ => Err(Exc::badarg()),
    }
}

fn atom_name(term: Eterm) -> &'static str {
    if term.is_atom() {
        name(term.atom_id()).unwrap_or("")
    } else {
        ""
    }
}

pub(crate) fn format_error(p: &mut Process, args: &[Eterm]) -> BifResult {
    let message = match atom_name(args[0]) {
        "inconsistent" => {
            "Driver name and/or driver options are inconsistent with currently loaded driver"
        }
        "linked_in_driver" => "Driver is statically linked and cannot be loaded/unloaded",
        "permanent" => "DDLL driver is permanent an cannot be unloaded/loaded",
        "not_loaded" => "DDLL driver is not loaded",
        "not_loaded_by_this_process" => "DDLL driver was not loaded by this process",
        "not_pending" => "DDLL load not pending for this driver name",
        "already_loaded" => "DDLL driver is already loaded successfully",
        "pending_reload" => "Driver reloading is already pending",
        "pending_process" => {
            "Driver is loaded by others when attempting option {reload, pending_driver}"
        }
        "no_error" => "No error",
        "no_driver_init" => "No driver init in dynamic library",
        "driver_init_failed" => "Driver init failed",
        "bad_driver_name" => "Bad driver name",
        "driver_name_to_long" => "Driver name to long",
        "driver_incorrect_version" => "Driver compiled with incorrect version of erl_driver.h",
        "no_ddll_available" => "DDLL functionality not available on this platform",
        "unspecified_error" => "Unspecified dynamic library error",
        "symbol_not_found" => "Symbol not found in dynamic library",
        _ => return Err(Exc::badarg()),
    };
    Ok(make_charlist(p, message))
}

pub(crate) fn monitor(p: &mut Process, args: &[Eterm]) -> BifResult {
    if args[0] != atom("driver") || !args[1].is_tuple() {
        return Err(Exc::badarg());
    }
    let [driver, when] = *args[1].tuple_elems() else {
        return Err(Exc::badarg());
    };
    if !matches!(atom_name(when), "loaded" | "unloaded" | "unloaded_only") {
        return Err(Exc::badarg());
    }
    let (kind, status) = if is_linked_in(driver)? {
        (atom("UP"), atom("permanent"))
    } else {
        (atom("DOWN"), atom("unloaded"))
    };
    let reference = make_ref(p, scheduler::new_ref_id(), 0);
    let message = make_tuple(p, &[kind, reference, args[0], driver, status]);
    let _ = scheduler::send(None, p.pid(), message, false);
    Ok(reference)
}

pub(crate) fn demonitor(_: &mut Process, args: &[Eterm]) -> BifResult {
    if !args[0].is_local_ref() {
        return Err(Exc::badarg());
    }
    Ok(Eterm::TRUE)
}

fn pending_option(term: Eterm) -> bool {
    matches!(atom_name(term), "pending" | "pending_driver")
}

fn valid_path(term: Eterm) -> bool {
    term.is_atom()
        || (term.is_binary() && !crate::binary::to_bytes(term).contains(&0))
        || (term.proper_list_len().is_some()
            && term.list_iter().all(|ch| {
                ch.as_small()
                    .and_then(|n| u32::try_from(n).ok())
                    .and_then(char::from_u32)
                    .is_some_and(|ch| ch != '\0')
            }))
}

pub(crate) fn try_load(p: &mut Process, args: &[Eterm]) -> BifResult {
    if !valid_path(args[0]) || args[2].proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    let mut reload = false;
    for option in args[2].list_iter() {
        if !option.is_tuple() {
            return Err(Exc::badarg());
        }
        match option.tuple_elems() {
            [tag, flags]
                if *tag == atom("driver_options")
                    && flags.proper_list_len().is_some()
                    && flags.list_iter().all(|flag| flag == atom("kill_ports")) => {}
            [tag, value] if *tag == atom("monitor") && pending_option(*value) => {}
            [tag, value] if *tag == atom("reload") && pending_option(*value) => reload = true,
            _ => return Err(Exc::badarg()),
        }
    }
    let reason = if is_linked_in(args[1])? {
        atom("linked_in_driver")
    } else if reload {
        atom("not_loaded")
    } else {
        atom("no_ddll_available")
    };
    Ok(make_tuple(p, &[Eterm::ERROR, reason]))
}

pub(crate) fn try_unload(p: &mut Process, args: &[Eterm]) -> BifResult {
    if args[1].proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    for option in args[1].list_iter() {
        if option == atom("kill_ports") {
            continue;
        }
        if !option.is_tuple()
            || !matches!(option.tuple_elems(), [tag, value]
                if *tag == atom("monitor") && pending_option(*value))
        {
            return Err(Exc::badarg());
        }
    }
    let reason = if is_linked_in(args[0])? {
        "linked_in_driver"
    } else {
        "not_loaded"
    };
    Ok(make_tuple(p, &[Eterm::ERROR, atom(reason)]))
}
