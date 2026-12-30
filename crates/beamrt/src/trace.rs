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

pub(crate) mod calls;
pub(crate) mod procs;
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

pub(crate) static SEQ_TRACER: AtomicU64 = AtomicU64::new(Eterm::FALSE.0);
pub(crate) static SEQ_GENERATION: AtomicU64 = AtomicU64::new(0);
pub(crate) static TIMESTAMP_SEQUENCE: AtomicU64 = AtomicU64::new(0);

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

/// `process_info(P, sequential_trace_token)`: `{Flags, Label, Serial, From, LastCount}`, or `[]`.
/// `label` is the copy of [`seq_token_label`], which may be of any size.
pub(crate) fn seq_token_term<A: heap::TermAlloc + ?Sized>(p: &Process, out: &mut A, label: Eterm) -> Eterm {
    let Some((state, token)) = seq_token(p) else {
        return Eterm::NIL;
    };
    let fields = [
        Eterm::small(i64::from(token.flags)),
        label,
        Eterm::small(token.serial),
        p.pid(),
        Eterm::small(state.last_count),
    ];
    heap::make_tuple(out, &fields)
}

fn seq_token(p: &Process) -> Option<(&SeqTrace, &SeqToken)> {
    let generation = SEQ_GENERATION.load(Ordering::Acquire);
    let state = p.seq_trace.as_ref().filter(|state| state.generation == generation)?;
    state.token.as_ref().map(|token| (&**state, token))
}

/// The label of the sequential trace token, if the process has one.
pub(crate) fn seq_token_label(p: &Process) -> Option<Eterm> {
    seq_token(p).map(|(_, token)| token.label())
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
    encode_timestamp(
        fragment,
        flags & SEQ_TIMESTAMP != 0,
        flags & SEQ_MONOTONIC != 0,
        flags & SEQ_STRICT_MONOTONIC != 0,
        &TIMESTAMP_SEQUENCE,
    )
}

fn encode_timestamp(
    fragment: &mut heap::HeapFrag,
    wall: bool,
    monotonic: bool,
    strict_monotonic: bool,
    sequence: &AtomicU64,
) -> Option<Eterm> {
    if wall {
        let us = (crate::sys::clock::system_time_ns().max(0) / 1000) as i64;
        return Some(heap::make_tuple(
            fragment,
            &heap::timestamp_parts(i128::from(us)).map(Eterm::small),
        ));
    }
    if !monotonic && !strict_monotonic {
        return None;
    }
    let now = heap::make_int_i128(
        fragment,
        scheduler::runtime().start.elapsed().as_nanos() as i128,
    );
    if strict_monotonic {
        let unique = heap::make_uint(fragment, sequence.fetch_add(1, Ordering::Relaxed));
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

/// `trace_info` of a function: `traced` and `match_spec` from the call patterns.
fn function_info(p: &mut Process, module: Eterm, function: Eterm, arity: i64, key: Eterm) -> BifResult {
    let setting = u32::try_from(arity)
        .ok()
        .and_then(|a| calls::lookup_term(module.atom_id(), function.atom_id(), a));
    let exists = exported(module, function, arity);
    let traced = || match &setting {
        Some(_) => atom("global"),
        None if exists => Eterm::FALSE,
        None => Eterm::UNDEFINED,
    };
    let field = |p: &mut Process, name: &str| -> Eterm {
        match name {
            "traced" => traced(),
            "match_spec" => match &setting {
                Some(spec) => heap::copy_term(spec.term(), p),
                None if exists => Eterm::FALSE,
                None => Eterm::UNDEFINED,
            },
            _ if exists || setting.is_some() => Eterm::FALSE,
            _ => Eterm::UNDEFINED,
        }
    };
    match atom_name(key) {
        "all" => {
            if setting.is_none() && !exists {
                return pair(p, key, Eterm::UNDEFINED);
            }
            let names = ["traced", "match_spec", "meta", "meta_match_spec", "call_count", "call_time", "call_memory"];
            let mut items = Vec::new();
            for name in names {
                let value = field(p, name);
                items.push(heap::make_tuple(p, &[atom(name), value]));
            }
            let list = heap::make_list(p, &items);
            pair(p, key, list)
        }
        name => {
            let value = field(p, name);
            pair(p, key, value)
        }
    }
}

/// `{flags, [...]}` / `{tracer, Tracer}` of a trace state.
fn state_info(p: &mut Process, state: &procs::TraceState, key: Eterm) -> BifResult {
    match atom_name(key) {
        "flags" => {
            let flags = state.flags();
            let names: Vec<Eterm> = procs::NAMES
                .iter()
                .filter(|(_, bit)| flags & bit != 0)
                .map(|(name, _)| atom(name))
                .collect();
            let list = heap::make_list(p, &names);
            pair(p, key, list)
        }
        "tracer" => {
            let tracer = state.tracer().unwrap_or(Eterm::NIL);
            pair(p, key, tracer)
        }
        _ => Err(Exc::badarg()),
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
        return function_info(p, module, function, arity, key);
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
        let Some(cell) = scheduler::lookup(item.pid_id()) else {
            return Ok(Eterm::UNDEFINED);
        };
        return state_info(p, &cell.sh.trace, key);
    }
    if matches!(atom_name(item), "new" | "new_processes") {
        return state_info(p, procs::new_processes(), key);
    }
    if atom_name(item) == "new_ports" {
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

/// Flags `erlang:trace/3` knows but this runtime does not produce events for.
fn unsupported_flag(name: &str) -> bool {
    matches!(
        name,
        "running"
            | "running_procs"
            | "running_ports"
            | "garbage_collection"
            | "exiting"
            | "set_on_link"
            | "set_on_first_link"
            | "ports"
            | "silent"
            | "return_to"
            | "scheduler_id"
            | "cpu_timestamp"
    )
}

/// The parsed flag list of `erlang:trace/3`.
struct TraceFlags {
    bits: u32,
    /// A flag this runtime does not produce events for (or a non-process tracer).
    unsupported: bool,
    tracer: Option<Eterm>,
}

fn trace_flags(list: Eterm) -> Option<TraceFlags> {
    list.proper_list_len()?;
    let mut flags = TraceFlags {
        bits: 0,
        unsupported: false,
        tracer: None,
    };
    for term in list.list_iter() {
        let name = atom_name(term);
        if name == "all" {
            flags.bits |= procs::ALL;
            flags.unsupported = true;
        } else if let Some((_, bit)) = procs::NAMES.iter().find(|(n, _)| *n == name) {
            flags.bits |= bit;
        } else if unsupported_flag(name) {
            flags.unsupported = true;
        } else if term.is_tuple()
            && matches!(term.tuple_elems(), [tag, target] if *tag == atom("tracer") && (target.is_pid() || target.is_port()))
        {
            let target = term.tuple_elems()[1];
            if target.is_local_pid() {
                flags.tracer = Some(target);
            } else {
                flags.unsupported = true;
            }
        } else {
            return None;
        }
    }
    Some(flags)
}

/// Applies `flags` to one trace state; the new state has no tracer once no flag is left.
fn apply_flags(state: &procs::TraceState, enable: bool, flags: &TraceFlags, tracer: Eterm) {
    let old = state.flags();
    if enable {
        state.set(old | flags.bits, tracer);
    } else {
        let left = old & !flags.bits;
        let tracer = state.tracer().unwrap_or(Eterm::NIL);
        state.set(left, tracer);
    }
}

pub(crate) fn trace(p: &mut Process, args: &[Eterm]) -> BifResult {
    if args.len() == 4 {
        // Trace sessions keep their own tracers: not implemented. Nothing is ever set in
        // one, so clearing answers as before.
        session_handle(args[0], false)?;
        return session_trace(p, &args[1..]);
    }
    let (target, enable, flags) = (args[0], args[1], args[2]);
    if !enable.is_boolean() {
        return Err(Exc::badarg());
    }
    let enable = enable == Eterm::TRUE;
    let flags = trace_flags(flags).ok_or_else(Exc::badarg)?;
    if enable && flags.unsupported {
        return super::closed_world_bifs::notsup(p, args);
    }
    let tracer = flags.tracer.unwrap_or_else(|| p.pid());
    if enable && flags.bits != 0 && !live_pid(tracer) {
        return Err(Exc::badarg());
    }
    if target.is_local_pid() {
        let Some(cell) = scheduler::lookup(target.pid_id()) else {
            return Err(Exc::badarg());
        };
        apply_flags(&cell.sh.trace, enable, &flags, tracer);
        return Ok(Eterm::small(1));
    }
    let (existing, new) = match atom_name(target) {
        "all" | "processes" => (true, true),
        "existing" | "existing_processes" => (true, false),
        "new" | "new_processes" => (false, true),
        "ports" | "existing_ports" | "new_ports" => {
            if enable && flags.bits != 0 {
                return super::closed_world_bifs::notsup(p, args);
            }
            return Ok(Eterm::small(0));
        }
        _ => return Err(Exc::badarg()),
    };
    if new {
        apply_flags(procs::new_processes(), enable, &flags, tracer);
    }
    let mut count = 0;
    if existing {
        for id in crate::scope::current().pids() {
            // The tracer does not trace itself through `all`/`existing`, as in ERTS.
            if enable && Eterm::from_pid(id) == tracer {
                continue;
            }
            if let Some(cell) = scheduler::lookup(id) {
                apply_flags(&cell.sh.trace, enable, &flags, tracer);
                count += 1;
            }
        }
    }
    Ok(Eterm::small(count))
}

/// `trace/4` on a session: only requests that set nothing (no flags, or clearing a
/// process or the `all`/`new` specs) answer, as before trace sessions were rejected.
fn session_trace(p: &mut Process, args: &[Eterm]) -> BifResult {
    let (target, enable, flags) = (args[0], args[1], args[2]);
    if !enable.is_boolean() || trace_flags(flags).is_none() {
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
    if flags.is_nil() || enable == Eterm::FALSE {
        return Ok(Eterm::small(count));
    }
    super::closed_world_bifs::notsup(p, args)
}

/// `{M, F, A}` of `trace_pattern/3`, `'_'` as `None`. `M` must be named.
fn pattern_mfa(term: Eterm) -> Option<(u32, Option<u32>, Option<u32>)> {
    if !term.is_tuple() {
        return None;
    }
    let [m, f, a] = *term.tuple_elems() else { return None };
    let wild = atom("_");
    if !m.is_atom() || m == wild || !f.is_atom() {
        return None;
    }
    let function = (f != wild).then(|| f.atom_id());
    let arity = if a == wild {
        None
    } else {
        Some(u32::try_from(a.as_small()?).ok()?)
    };
    if function.is_none() && arity.is_some() {
        return None;
    }
    Some((m.atom_id(), function, arity))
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
        return super::closed_world_bifs::notsup(p, args);
    }
    if target == atom("on_load") && pattern == Eterm::FALSE && flags.is_nil() {
        return Ok(Eterm::small(0));
    }
    let Some((module, function, arity)) = pattern_mfa(target) else {
        if pattern == Eterm::FALSE && target.is_tuple() && target.tuple_elems() == [atom("_"); 3] {
            // Clearing every pattern (`recon_trace:clear/0`): nothing is left to trace.
            let count = if handle.is_some() { 0 } else { calls::clear_all() };
            return Ok(Eterm::small(count as i64));
        }
        if mfa(target).is_some() || target.is_tuple() {
            // `{'_', '_', '_'}` and other module wildcards: not supported.
            return super::closed_world_bifs::notsup(p, args);
        }
        return Err(Exc::badarg());
    };
    let global = flags.list_iter().all(|flag| flag == atom("global"));
    if handle.is_some() || !global {
        // Session, local, meta and counting breakpoints are not implemented. Clearing
        // answers: a session never holds a pattern; the others clear the global one.
        if pattern == Eterm::FALSE {
            let count = if handle.is_some() {
                calls::count(module, function, arity)
            } else {
                calls::set(module, function, arity, false, None, None)
            };
            return Ok(Eterm::small(count as i64));
        }
        return super::closed_world_bifs::notsup(p, args);
    }
    let count = if pattern == Eterm::FALSE {
        calls::set(module, function, arity, false, None, None)
    } else if pattern == Eterm::TRUE || pattern.is_nil() {
        calls::set(module, function, arity, true, None, Some(pattern))
    } else {
        let spec = match calls::compile(pattern) {
            Ok(Some(spec)) => spec,
            Ok(None) => return Err(Exc::badarg()),
            Err(calls::Unsupported) => return super::closed_world_bifs::notsup(p, args),
        };
        calls::set(module, function, arity, true, Some(spec), Some(pattern))
    };
    Ok(Eterm::small(count as i64))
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

/// What others can see of this module's shared state (`rt_calls`), after a change of it if asked.
#[cfg(all(test, not(target_arch = "wasm32")))]
pub(crate) fn world(change: bool) -> String {
    let mut all = sessions();
    if change {
        all.insert(-1, Weak::new());
    }
    format!("{:?}", all.keys().collect::<Vec<_>>())
}
