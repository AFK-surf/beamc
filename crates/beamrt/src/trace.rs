//! Trace sessions, sequential trace tokens, and trace BIFs for a closed-world runtime.
//! Events from the scheduler, process signals and generated code require instrumentation
//! at those sites. Requests to enable those events are rejected until it is installed.

use crate::atom::{atom, name};
use crate::bif::{BifResult, Exc};
use crate::heap::{self, OwnedTerm};
use crate::nif::{env::ErlNifEnv, ffi::ErlNifResourceTypeInit, resource};
use crate::process::Process;
use crate::{scheduler, term, Eterm};
use core::ffi::c_void;
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, OnceLock, RwLock, Weak};

pub(crate) mod system;

fn atom_name(term: Eterm) -> &'static str {
    if term.is_atom() {
        name(term.atom_id()).unwrap_or("")
    } else {
        ""
    }
}

fn pair(p: &mut Process, key: Eterm, value: Eterm) -> BifResult {
    Ok(heap::make_tuple(p, &[key, value]))
}

fn live_pid(pid: Eterm) -> bool {
    pid.is_local_pid() && scheduler::lookup(pid.pid_id()).is_some()
}

pub(crate) fn delivered(p: &mut Process, args: &[Eterm]) -> BifResult {
    if args[0] != atom("all") && !args[0].is_local_pid() {
        return Err(Exc::badarg());
    }
    let reference = heap::make_ref(p, scheduler::new_ref_id(), 0);
    // The supported print events are enqueued synchronously, so this message
    // follows any events sent by the caller before this BIF.
    let msg = heap::make_tuple(p, &[atom("trace_delivered"), args[0], reference]);
    let _ = scheduler::send(None, p.pid(), msg, false);
    Ok(reference)
}

// ---- Sequential trace ----

const SEQ_PRINT: u8 = 1 << 2;
const SEQ_TIMESTAMP: u8 = 1 << 3;
const SEQ_STRICT_MONOTONIC: u8 = 1 << 4;
const SEQ_MONOTONIC: u8 = 1 << 5;

static SEQ_TRACER: AtomicU64 = AtomicU64::new(Eterm::FALSE.0);
static SEQ_GENERATION: AtomicU64 = AtomicU64::new(0);
static TIMESTAMP_SEQUENCE: AtomicU64 = AtomicU64::new(0);

pub(crate) struct SeqTrace {
    generation: u64,
    clock: i64,
    last_count: i64,
    token: Option<SeqToken>,
}

struct SeqToken {
    flags: u8,
    label: Option<OwnedTerm>,
    serial: i64,
}

impl SeqToken {
    fn label(&self) -> Eterm {
        self.label
            .as_ref()
            .map_or(Eterm::small(0), |label| label.term)
    }
}

impl SeqTrace {
    fn new(generation: u64) -> Self {
        Self {
            generation,
            clock: 0,
            last_count: 0,
            token: None,
        }
    }
}

fn seq_state(p: &mut Process) -> &mut SeqTrace {
    let generation = SEQ_GENERATION.load(Ordering::Acquire);
    let state = p
        .seq_trace
        .get_or_insert_with(|| Box::new(SeqTrace::new(generation)));
    if state.generation != generation {
        **state = SeqTrace::new(generation);
    }
    state
}

fn seq_flag(key: Eterm) -> Option<u8> {
    match atom_name(key) {
        "send" => Some(1),
        "receive" => Some(2),
        "print" => Some(SEQ_PRINT),
        "timestamp" => Some(SEQ_TIMESTAMP),
        "strict_monotonic_timestamp" => Some(SEQ_STRICT_MONOTONIC),
        "monotonic_timestamp" => Some(SEQ_MONOTONIC),
        _ => None,
    }
}

fn copy_label(p: &mut Process, token: &SeqToken) -> Eterm {
    heap::copy_term(token.label(), p)
}

pub(crate) fn seq_trace(p: &mut Process, args: &[Eterm]) -> BifResult {
    let (key, value) = (args[0], args[1]);
    if key == atom("sequential_trace_token") {
        if !value.is_nil() {
            return Err(Exc::badarg());
        }
        let generation = SEQ_GENERATION.load(Ordering::Acquire);
        let Some(state) = p
            .seq_trace
            .as_mut()
            .filter(|state| state.generation == generation)
        else {
            return Ok(Eterm::NIL);
        };
        let last_count = state.last_count;
        let Some(token) = state.token.take() else {
            return Ok(Eterm::NIL);
        };
        let label = copy_label(p, &token);
        return Ok(heap::make_tuple(
            p,
            &[
                Eterm::small(i64::from(token.flags)),
                label,
                Eterm::small(token.serial),
                p.pid(),
                Eterm::small(last_count),
            ],
        ));
    }
    let flag = seq_flag(key);
    let serial = if key == atom("serial") && value.is_tuple() {
        match value.tuple_elems() {
            [last, current] => last.as_small().zip(current.as_small()),
            _ => None,
        }
    } else {
        None
    };
    let label = key == atom("label");
    if !(label || serial.is_some() || flag.is_some() && value.is_boolean()) {
        return Err(Exc::badarg());
    }

    let state = seq_state(p);
    let token = state.token.get_or_insert(SeqToken {
        flags: 0,
        label: None,
        serial: 0,
    });
    if let Some(flag) = flag {
        let old = token.flags & flag != 0;
        if value == Eterm::TRUE {
            token.flags |= flag;
        } else {
            token.flags &= !flag;
        }
        return Ok(Eterm::from_bool(old));
    }
    if let Some((last, current)) = serial {
        let old = [Eterm::small(state.last_count), Eterm::small(token.serial)];
        state.last_count = last;
        state.clock = current;
        token.serial = current;
        return Ok(heap::make_tuple(p, &old));
    }
    let old = token.label.replace(OwnedTerm::copy_of(value));
    Ok(old.map_or(Eterm::small(0), |label| heap::copy_term(label.term, p)))
}

pub(crate) fn seq_trace_info(p: &mut Process, args: &[Eterm]) -> BifResult {
    let key = args[0];
    let flag = seq_flag(key);
    let label = key == atom("label");
    let serial = key == atom("serial");
    let state = p
        .seq_trace
        .as_ref()
        .filter(|s| s.generation == SEQ_GENERATION.load(Ordering::Acquire));
    let Some((state, token)) = state.and_then(|s| s.token.as_ref().map(|token| (s, token))) else {
        return if flag.is_some() || key == atom("spawn") {
            pair(p, key, Eterm::FALSE)
        } else if label || serial {
            Ok(Eterm::NIL)
        } else {
            Err(Exc::badarg())
        };
    };
    let value = if let Some(flag) = flag {
        Eterm::from_bool(token.flags & flag != 0)
    } else if label {
        // Read from the owned fragment before allocating the result tuple.
        let label = token.label();
        heap::copy_term(label, p)
    } else if serial {
        let counts = [Eterm::small(state.last_count), Eterm::small(token.serial)];
        heap::make_tuple(p, &counts)
    } else {
        return Err(Exc::badarg());
    };
    pair(p, key, value)
}

pub(crate) fn seq_trace_print(p: &mut Process, args: &[Eterm]) -> BifResult {
    let pid = p.pid();
    let generation = SEQ_GENERATION.load(Ordering::Acquire);
    let Some(state) = p.seq_trace.as_mut().filter(|s| s.generation == generation) else {
        return Ok(Eterm::FALSE);
    };
    let Some(token) = &mut state.token else {
        return Ok(Eterm::FALSE);
    };
    let message = match args {
        [message] => *message,
        [label, message] if term::eq_exact(*label, token.label()) => *message,
        _ => return Ok(Eterm::FALSE),
    };
    let tracer = seq_tracer();
    if tracer == pid {
        return Ok(Eterm::TRUE);
    }
    state.clock = if state.clock == term::MAX_SMALL {
        term::MIN_SMALL
    } else {
        state.clock + 1
    };
    token.serial = state.clock;

    if token.flags & SEQ_PRINT != 0 && tracer != Eterm::FALSE {
        let (label, flags) = (token.label(), token.flags);
        let counts = [Eterm::small(state.last_count), Eterm::small(token.serial)];
        scheduler::send_external(tracer, |fragment| {
            let label = heap::copy_term(label, fragment);
            let message = heap::copy_term(message, fragment);
            let serial = heap::make_tuple(fragment, &counts);
            let event =
                heap::make_tuple(fragment, &[atom("print"), serial, pid, Eterm::NIL, message]);
            let mut fields = vec![atom("seq_trace"), label, event];
            if let Some(timestamp) = seq_timestamp(fragment, flags) {
                fields.push(timestamp);
            }
            heap::make_tuple(fragment, &fields)
        });
    }
    Ok(Eterm::TRUE)
}

fn seq_timestamp(fragment: &mut heap::HeapFrag, flags: u8) -> Option<Eterm> {
    if flags & SEQ_TIMESTAMP != 0 {
        let us = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap_or_default()
            .as_micros() as i64;
        return Some(heap::make_tuple(
            fragment,
            &[
                Eterm::small(us / 1_000_000_000_000),
                Eterm::small(us / 1_000_000 % 1_000_000),
                Eterm::small(us % 1_000_000),
            ],
        ));
    }
    if flags & (SEQ_MONOTONIC | SEQ_STRICT_MONOTONIC) == 0 {
        return None;
    }
    let now = heap::make_int_i128(
        fragment,
        scheduler::runtime().start.elapsed().as_nanos() as i128,
    );
    if flags & SEQ_STRICT_MONOTONIC != 0 {
        let unique = heap::make_uint(fragment, TIMESTAMP_SEQUENCE.fetch_add(1, Ordering::Relaxed));
        return Some(heap::make_tuple(fragment, &[now, unique]));
    }
    Some(now)
}

fn seq_tracer() -> Eterm {
    let mut tracer = Eterm(SEQ_TRACER.load(Ordering::Acquire));
    while tracer != Eterm::FALSE && !live_pid(tracer) {
        match SEQ_TRACER.compare_exchange(
            tracer.0,
            Eterm::FALSE.0,
            Ordering::AcqRel,
            Ordering::Acquire,
        ) {
            Ok(_) => return Eterm::FALSE,
            Err(actual) => tracer = Eterm(actual),
        }
    }
    tracer
}

pub(crate) fn seq_tracer_info(p: &mut Process, item: Eterm) -> BifResult {
    pair(p, item, seq_tracer())
}

pub(crate) fn seq_tracer_set(value: Eterm) -> BifResult {
    if value != Eterm::FALSE && !live_pid(value) {
        return Err(Exc::badarg());
    }
    let previous = Eterm(SEQ_TRACER.swap(value.0, Ordering::AcqRel));
    Ok(if live_pid(previous) {
        previous
    } else {
        Eterm::FALSE
    })
}

pub(crate) fn seq_reset(value: Eterm) -> BifResult {
    if value != Eterm::TRUE {
        return Err(Exc::badarg());
    }
    SEQ_GENERATION.fetch_add(1, Ordering::AcqRel);
    Ok(Eterm::TRUE)
}

// ---- Dyntrace on builds without VM probes ----

pub(crate) fn dt_get_tag(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(Eterm::UNDEFINED)
}

pub(crate) fn dt_tag_data(_: &mut Process, args: &[Eterm]) -> BifResult {
    Ok(args[0])
}

pub(crate) fn dt_spread_tag(_: &mut Process, args: &[Eterm]) -> BifResult {
    if !args[0].is_boolean() {
        return Err(Exc::badarg());
    }
    Ok(Eterm::TRUE)
}

pub(crate) fn dt_restore_tag(_: &mut Process, args: &[Eterm]) -> BifResult {
    if args[0] != Eterm::TRUE {
        return Err(Exc::badarg());
    }
    Ok(Eterm::TRUE)
}

// ---- Trace session lifecycle ----

struct Session {
    name: Eterm,
    id: i64,
    tracer: Eterm,
    alive: AtomicBool,
    send: AtomicBool,
    receive: AtomicBool,
}

impl Session {
    fn new(name: Eterm, id: i64, tracer: Eterm) -> Self {
        Self {
            name,
            id,
            tracer,
            alive: AtomicBool::new(true),
            send: AtomicBool::new(true),
            receive: AtomicBool::new(true),
        }
    }

    fn close(&self) -> bool {
        if self.alive.swap(false, Ordering::AcqRel) {
            sessions().remove(&self.id);
            return true;
        }
        false
    }

    fn weak_ref(&self, p: &mut Process) -> Eterm {
        let id = if self.id < 0 {
            atom("default")
        } else {
            Eterm::small(self.id)
        };
        heap::make_tuple(p, &[self.name, id])
    }
}

fn legacy_session() -> &'static Session {
    static LEGACY: OnceLock<Session> = OnceLock::new();
    LEGACY.get_or_init(|| Session::new(atom("legacy"), -1, Eterm::UNDEFINED))
}

fn sessions() -> std::sync::MutexGuard<'static, BTreeMap<i64, Weak<Session>>> {
    static SESSIONS: Mutex<BTreeMap<i64, Weak<Session>>> = Mutex::new(BTreeMap::new());
    SESSIONS
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn session_type() -> &'static resource::ResourceType {
    unsafe extern "C" fn destroy(_: *mut ErlNifEnv, value: *mut c_void) {
        // The resource was initialized with an Arc and the destructor owns it.
        let session = unsafe { value.cast::<Arc<Session>>().read() };
        session.close();
    }

    static TYPE: OnceLock<resource::ResourceType> = OnceLock::new();
    TYPE.get_or_init(|| resource::ResourceType {
        module: "beamrt".into(),
        name: "trace_session".into(),
        init: RwLock::new(ErlNifResourceTypeInit {
            dtor: Some(destroy),
            stop: None,
            down: None,
            members: 1,
            dyncall: None,
        }),
        live: AtomicUsize::new(0),
    })
}

fn session_ref(p: &mut Process, session: Arc<Session>) -> Result<Eterm, Exc> {
    // The payload is shared by all copies of the strong reference and released
    // through the off-heap resource destructor.
    unsafe {
        let obj = resource::alloc(session_type(), core::mem::size_of::<Arc<Session>>());
        if obj.is_null() {
            return Err(Exc::system_limit());
        }
        obj.cast::<Arc<Session>>().write(session);
        let hdr = resource::hdr_of(obj);
        let term = crate::nif_bridge::make_resource(p, hdr);
        resource::release(hdr);
        Ok(term)
    }
}

fn strong_session(term: Eterm) -> Option<Arc<Session>> {
    let hdr = term.resource_ref()?;
    // The term holds a resource reference. Checking its type validates the
    // payload before it is read as an Arc<Session>.
    unsafe {
        if !core::ptr::eq((*hdr).rtype, session_type()) {
            return None;
        }
        Some((&*resource::obj_of(hdr).cast::<Arc<Session>>()).clone())
    }
}

fn weak_ref_fields(term: Eterm) -> Option<(Eterm, i64)> {
    if !term.is_tuple() {
        return None;
    }
    match term.tuple_elems() {
        [name, id] if name.is_atom() => Some((*name, id.as_small()?)),
        _ => None,
    }
}

fn session_handle(term: Eterm, allow_destroyed: bool) -> Result<Arc<Session>, Exc> {
    if !term.is_tuple() {
        return Err(Exc::badarg());
    }
    let [first, second] = *term.tuple_elems() else {
        return Err(Exc::badarg());
    };
    let session = if first.is_atom() {
        let id = second.as_small().ok_or_else(Exc::badarg)?;
        sessions()
            .get(&id)
            .and_then(Weak::upgrade)
            .filter(|session| session.name == first)
    } else {
        strong_session(first)
            .filter(|session| weak_ref_fields(second) == Some((session.name, session.id)))
    }
    .ok_or_else(Exc::badarg)?;
    if !allow_destroyed && !session.alive.load(Ordering::Acquire) {
        return Err(Exc::badarg());
    }
    Ok(session)
}

pub(crate) fn session_create(p: &mut Process, args: &[Eterm]) -> BifResult {
    if !args[0].is_atom() || !args[2].is_nil() {
        return Err(Exc::badarg());
    }
    let tracer = args[1];
    let tracer = if tracer.is_nil() {
        Eterm::UNDEFINED
    } else {
        tracer
    };
    if tracer.is_local_port()
        || (tracer.is_tuple() && matches!(tracer.tuple_elems(), [module, _] if module.is_atom()))
    {
        return super::closed_world_bifs::notsup(p, args);
    }
    if tracer != Eterm::UNDEFINED && !tracer.is_local_pid() {
        return Err(Exc::badarg());
    }
    static ID: AtomicU64 = AtomicU64::new(0);
    let id = ID.fetch_add(1, Ordering::Relaxed);
    if id > term::MAX_SMALL as u64 {
        return Err(Exc::system_limit());
    }
    let session = Arc::new(Session::new(args[0], id as i64, tracer));
    let strong = session_ref(p, session.clone())?;
    sessions().insert(session.id, Arc::downgrade(&session));
    let weak = session.weak_ref(p);
    pair(p, strong, weak)
}

pub(crate) fn session_destroy(_: &mut Process, args: &[Eterm]) -> BifResult {
    Ok(Eterm::from_bool(session_handle(args[0], true)?.close()))
}

pub(crate) fn cleaner_check(_: &mut Process, _: &[Eterm]) -> BifResult {
    // Session registry entries are removed synchronously, including from GC.
    Ok(Eterm::FALSE)
}

// ---- Trace status and configuration ----

fn mfa(term: Eterm) -> Option<(Eterm, Eterm, i64)> {
    if !term.is_tuple() {
        return None;
    }
    match term.tuple_elems() {
        [m, f, a] if m.is_atom() && f.is_atom() => Some((*m, *f, a.as_small()?)),
        _ => None,
    }
}

fn exported(m: Eterm, f: Eterm, arity: i64) -> bool {
    u32::try_from(arity).is_ok_and(|arity| {
        crate::bif::lookup(m, f, arity as usize).is_some()
            || crate::exports::lookup_export(m, f, arity).is_some()
    })
}

fn event(session: &Session, item: Eterm) -> Option<&AtomicBool> {
    match atom_name(item) {
        "send" => Some(&session.send),
        "receive" => Some(&session.receive),
        _ => None,
    }
}

fn info(p: &mut Process, session: &Session, item: Eterm, key: Eterm) -> BifResult {
    let field = atom_name(key);
    let mfa_key = matches!(
        field,
        "traced"
            | "match_spec"
            | "meta"
            | "meta_match_spec"
            | "call_count"
            | "call_time"
            | "call_memory"
            | "all"
    );
    if let Some((module, function, arity)) = mfa(item) {
        if !mfa_key {
            return Err(Exc::badarg());
        }
        let state = if exported(module, function, arity) {
            Eterm::FALSE
        } else {
            Eterm::UNDEFINED
        };
        return pair(p, key, state);
    }
    if let Some(event) = event(session, item) {
        if field != "match_spec" {
            return Err(Exc::badarg());
        }
        return pair(p, key, Eterm::from_bool(event.load(Ordering::Acquire)));
    }
    match atom_name(item) {
        "on_load" => return pair(p, key, Eterm::FALSE),
        "system" if field == "all" => return pair(p, item, Eterm::NIL),
        _ => {}
    }
    if !matches!(field, "flags" | "tracer") {
        return Err(Exc::badarg());
    }
    if item.is_local_pid() {
        return if live_pid(item) {
            pair(p, key, Eterm::NIL)
        } else {
            Ok(Eterm::UNDEFINED)
        };
    }
    if matches!(atom_name(item), "new" | "new_processes" | "new_ports") {
        return pair(p, key, Eterm::NIL);
    }
    Err(Exc::badarg())
}

pub(crate) fn trace_info(p: &mut Process, args: &[Eterm]) -> BifResult {
    info(p, legacy_session(), args[0], args[1])
}

pub(crate) fn session_info(p: &mut Process, args: &[Eterm]) -> BifResult {
    if args[0] != atom("any") {
        let session = session_handle(args[0], false)?;
        return info(p, &session, args[1], args[2]);
    }
    let item = args[1];
    let key = args[2];
    if key != atom("session") {
        return Err(Exc::badarg());
    }
    if item.is_local_pid() {
        return if live_pid(item) {
            pair(p, key, Eterm::NIL)
        } else {
            Ok(Eterm::UNDEFINED)
        };
    }
    if let Some((module, function, arity)) = mfa(item) {
        let val = if exported(module, function, arity) {
            Eterm::NIL
        } else {
            Eterm::UNDEFINED
        };
        return pair(p, key, val);
    }
    match atom_name(item) {
        "on_load" | "new" | "new_processes" | "new_ports" => return pair(p, key, Eterm::NIL),
        "any" | "send" | "receive" => {}
        _ => return Err(Exc::badarg()),
    }
    let include = |session: &Session| {
        session.alive.load(Ordering::Acquire)
            && event(session, item).is_none_or(|flag| flag.load(Ordering::Acquire))
    };
    let snapshot: Vec<_> = sessions().values().filter_map(Weak::upgrade).collect();
    let mut refs: Vec<_> = snapshot
        .iter()
        .filter(|s| include(s))
        .map(|s| s.weak_ref(p))
        .collect();
    if include(legacy_session()) {
        refs.push(legacy_session().weak_ref(p));
    }
    let list = heap::make_list(p, &refs);
    pair(p, key, list)
}

fn trace_flag(term: Eterm) -> bool {
    if matches!(
        atom_name(term),
        "all"
            | "send"
            | "receive"
            | "procs"
            | "call"
            | "running"
            | "running_procs"
            | "running_ports"
            | "garbage_collection"
            | "exiting"
            | "set_on_spawn"
            | "set_on_first_spawn"
            | "set_on_link"
            | "set_on_first_link"
            | "ports"
            | "silent"
            | "return_to"
            | "arity"
            | "timestamp"
            | "monotonic_timestamp"
            | "strict_monotonic_timestamp"
            | "scheduler_id"
            | "cpu_timestamp"
    ) {
        return true;
    }
    term.is_tuple()
        && matches!(term.tuple_elems(), [tracer, target]
            if *tracer == atom("tracer") && (target.is_pid() || target.is_port()))
}

pub(crate) fn trace(p: &mut Process, args: &[Eterm]) -> BifResult {
    let args = if args.len() == 4 {
        session_handle(args[0], false)?;
        &args[1..]
    } else {
        args
    };
    let (target, enable, flags) = (args[0], args[1], args[2]);
    if !enable.is_boolean()
        || flags.proper_list_len().is_none()
        || !flags.list_iter().all(trace_flag)
    {
        return Err(Exc::badarg());
    }
    let count = if live_pid(target) {
        1
    } else if matches!(
        atom_name(target),
        "all"
            | "existing"
            | "new"
            | "processes"
            | "existing_processes"
            | "new_processes"
            | "ports"
            | "existing_ports"
            | "new_ports"
    ) {
        0
    } else {
        return Err(Exc::badarg());
    };
    if flags.is_nil() || (enable == Eterm::FALSE && count == 1) {
        return Ok(Eterm::small(count));
    }
    super::closed_world_bifs::notsup(p, args)
}

pub(crate) fn trace_pattern(p: &mut Process, args: &[Eterm]) -> BifResult {
    let (handle, args) = if args.len() == 4 {
        (Some(session_handle(args[0], false)?), &args[1..])
    } else {
        (None, args)
    };
    let session = handle.as_deref().unwrap_or_else(|| legacy_session());
    let (target, pattern, flags) = (args[0], args[1], args[2]);
    if flags.proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    if let Some(flag) = event(session, target) {
        if flags.is_nil() && pattern.is_boolean() {
            flag.store(pattern == Eterm::TRUE, Ordering::Release);
            return Ok(Eterm::small(1));
        }
    } else if pattern == Eterm::FALSE && flags.is_nil() {
        if target == atom("on_load") {
            return Ok(Eterm::small(0));
        }
        if let Some((module, function, arity)) = mfa(target) {
            return Ok(Eterm::small(i64::from(exported(module, function, arity))));
        }
    }
    super::closed_world_bifs::notsup(p, args)
}

pub(crate) fn system_profile(p: &mut Process, args: &[Eterm]) -> BifResult {
    if args.is_empty() || args[0] == Eterm::UNDEFINED || args[1].is_nil() {
        return Ok(Eterm::UNDEFINED);
    }
    if !live_pid(args[0])
        || args[1].proper_list_len().is_none()
        || args[1].list_iter().any(|flag| {
            !matches!(
                atom_name(flag),
                "scheduler"
                    | "runnable_procs"
                    | "runnable_ports"
                    | "exclusive"
                    | "timestamp"
                    | "monotonic_timestamp"
                    | "strict_monotonic_timestamp"
            )
        })
    {
        return Err(Exc::badarg());
    }
    super::closed_world_bifs::notsup(p, args)
}

pub(crate) fn legacy_system_monitor(p: &mut Process, args: &[Eterm]) -> BifResult {
    let legacy = atom("legacy");
    let (monitor, options) = match args {
        [] => return system_monitor(p, &[legacy]),
        [spec] if *spec == Eterm::UNDEFINED => (Eterm::UNDEFINED, Eterm::NIL),
        [spec] if spec.is_tuple() => match spec.tuple_elems() {
            [monitor, options] => (*monitor, *options),
            _ => return Err(Exc::badarg()),
        },
        [monitor, options] => (*monitor, *options),
        _ => return Err(Exc::badarg()),
    };
    if monitor == Eterm::UNDEFINED && crate::code_reg::erts_major().is_some_and(|erts| erts < 16) {
        return system_monitor(p, &[legacy, monitor, Eterm::NIL]);
    }
    system_monitor(p, &[legacy, monitor, options])
}

pub(crate) fn system_monitor(p: &mut Process, args: &[Eterm]) -> BifResult {
    if args[0] == atom("legacy") {
        return system::legacy(p, &args[1..]);
    }
    let session = session_handle(args[0], false)?;
    if args.len() == 1 {
        return Ok(Eterm::UNDEFINED);
    }
    if args[2].proper_list_len().is_none() {
        return Err(Exc::badarg());
    }
    if session.tracer != Eterm::UNDEFINED {
        if args[1] != atom("session") {
            return Err(Exc::badarg());
        }
        if args[2].is_nil() {
            return Ok(Eterm::OK);
        }
    } else if args[1] == Eterm::UNDEFINED || args[2].is_nil() {
        return Ok(Eterm::UNDEFINED);
    } else if !live_pid(args[1]) {
        return Err(Exc::badarg());
    }
    super::closed_world_bifs::notsup(p, args)
}
