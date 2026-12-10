//! Debug BIFs over the native heap and scheduler.

use crate::atom::{atom, name};
use crate::bif::{charge, BifResult, Exc};
use crate::heap::{self, make_list, make_tuple, make_uint, TermAlloc};
use crate::process::{Process, ST_EXITED, ST_RUNNABLE, ST_RUNNING, ST_WAITING};
use crate::{binary, scheduler, Eterm};
use beamc_core::abi;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, AtomicI64, Ordering};

pub(crate) fn same(_: &mut Process, args: &[Eterm]) -> BifResult {
    Ok(Eterm::from_bool(args[0] == args[1]))
}

fn is_heap_object(term: Eterm) -> bool {
    term.is_cons() || term.is_boxed()
}

fn object_words(term: Eterm) -> usize {
    if term.is_cons() {
        2
    } else {
        1 + term.arity()
    }
}

fn heap_size(root: Eterm, shared: bool) -> Option<(u64, usize)> {
    // Work in postorder so a shared subtree can be counted repeatedly without
    // traversing it repeatedly. An expanded node has all its child sizes available.
    let mut sizes = HashMap::<Eterm, u64>::new();
    let mut stack = vec![(root, false)];
    let mut total = 0u64;
    while let Some((term, expanded)) = stack.pop() {
        if !is_heap_object(term) || sizes.contains_key(&term) {
            continue;
        }
        if !expanded && !shared {
            stack.push((term, true));
            heap::for_each_child(term, |child| stack.push((child, false)));
            continue;
        }

        let words = object_words(term) as u64;
        if shared {
            total = total.checked_add(words)?;
            heap::for_each_child(term, |child| stack.push((child, false)));
            sizes.insert(term, words);
        } else {
            let mut size = Some(words);
            heap::for_each_child(term, |child| {
                size =
                    size.and_then(|size| size.checked_add(sizes.get(&child).copied().unwrap_or(0)));
            });
            sizes.insert(term, size?);
        }
    }
    let words = if shared {
        total
    } else {
        sizes.get(&root).copied().unwrap_or(0)
    };
    Some((words, sizes.len()))
}

pub(crate) fn size<const SHARED: bool>(p: &mut Process, args: &[Eterm]) -> BifResult {
    let (words, visited) = heap_size(args[0], SHARED).ok_or_else(Exc::system_limit)?;
    charge(p, (visited / 16) as i64);
    Ok(make_uint(p, words))
}

fn copy_object(p: &mut Process, term: Eterm) -> Eterm {
    let words = object_words(term);
    let dest = p.alloc_words(words);
    // The allocator never collects during a BIF. Every destination is a fresh
    // allocation, and the validated source tag determines its exact size.
    unsafe {
        if term.is_cons() {
            std::ptr::copy_nonoverlapping(term.cons_ptr(), dest, words);
            return Eterm::make_cons(dest);
        }
        std::ptr::copy_nonoverlapping(term.boxed_ptr(), dest, words);
        heap::retain_copied_offheap(p, dest);
        Eterm::make_boxed(dest)
    }
}

pub(crate) fn copy_shared(p: &mut Process, args: &[Eterm]) -> BifResult {
    if !args[1].is_boolean() {
        return Err(Exc::badarg());
    }
    let copy_literals = args[1] == Eterm::TRUE;
    let mut copies = HashMap::new();
    let mut pending = Vec::new();
    let relocate = |p: &mut Process, copies: &mut HashMap<_, _>, pending: &mut Vec<_>, term| {
        if !is_heap_object(term) || (!copy_literals && heap::is_literal(term.ptr_addr())) {
            return term;
        }
        *copies.entry(term).or_insert_with(|| {
            let copy = copy_object(p, term);
            pending.push(copy);
            copy
        })
    };
    let result = relocate(p, &mut copies, &mut pending, args[0]);
    while let Some(copy) = pending.pop() {
        let start = if copy.is_cons() {
            copy.cons_ptr()
        } else {
            copy.boxed_ptr()
        };
        // scan_range uses the same term layout as GC; every address here belongs
        // exclusively to the copy until the BIF returns.
        unsafe {
            heap::scan_range(start, start.add(object_words(copy)), &mut |word| {
                *word = relocate(p, &mut copies, &mut pending, Eterm(*word)).0;
            });
        }
    }
    charge(p, (copies.len() / 16) as i64);
    Ok(result)
}

pub(crate) fn unaligned_bitstring(p: &mut Process, args: &[Eterm]) -> BifResult {
    let offset = args[1]
        .as_small()
        .filter(|n| (1..8).contains(n))
        .ok_or_else(Exc::badarg)?;
    if !args[0].is_bitstring() {
        return Err(Exc::badarg());
    }
    let (base, source_offset, size) = binary::parts(args[0]);
    let mut writer = binary::BitWriter::default();
    writer.put_bits(0, offset as u32);
    writer.put_bitstring(base, source_offset, size);
    let backing = heap::make_binary_from_vec(p, writer.bytes);
    charge(p, (size / 128) as i64);
    Ok(heap::make_sub_binary(p, backing, offset as u64, size))
}

pub(crate) fn dist_ext_to_term(p: &mut Process, args: &[Eterm]) -> BifResult {
    if !args[0].is_tuple() || !args[1].is_binary() {
        return Err(Exc::badarg());
    }
    let cache = args[0].tuple_elems();
    if cache.len() > 255 || cache.iter().any(|t| !t.is_atom()) {
        return Err(Exc::badarg());
    }
    let cache: Vec<_> = cache.iter().map(|t| t.raw()).collect();
    let aligned;
    let bytes = match binary::as_bytes(args[1]) {
        Some(bytes) => bytes,
        None => {
            aligned = binary::to_bytes(args[1]);
            &aligned
        }
    };
    let [131, body @ ..] = bytes else {
        return Err(Exc::badarg());
    };
    charge(p, (bytes.len() / 16) as i64);
    let mut heap = crate::nif::heap::Heap::new();
    let mut reader = crate::dist::etf::Decoder::new(body, &mut heap);
    reader.atom_cache = Some(&cache);
    let term = reader.term(0).map_err(|_| Exc::badarg())?;
    Ok(crate::nif_bridge::from_nif(term, p))
}

fn histogram(p: &mut Process, kind: &str, counts: &[u64]) -> Eterm {
    let fields: Vec<_> = counts.iter().map(|&n| make_uint(p, n)).collect();
    let counts_term = make_tuple(p, &fields);
    let count = make_uint(p, counts.iter().sum());
    make_tuple(p, &[atom(kind), count, counts_term])
}

pub(crate) fn map_info(p: &mut Process, args: &[Eterm]) -> BifResult {
    let map = args[0];
    if !map.is_map() {
        return Err(Exc::error2(p, atom("badmap"), map));
    }
    let mut stack = vec![(map, 0)];
    let mut depth = 0;
    let mut bitmaps = [0; 32];
    let mut collisions = [0; 16];
    let mut leaves = [0; 18];
    while let Some((node, level)) = stack.pop() {
        depth = depth.max(level);
        if node.is_cons() {
            *leaves.get_mut(level).ok_or_else(Exc::badarg)? += 1;
            continue;
        }
        if !node.is_map() {
            return Err(Exc::badarg());
        }
        let [meta, payload @ ..] = node.payload() else {
            return Err(Exc::badarg());
        };
        let meta = Eterm(*meta)
            .as_small()
            .filter(|meta| *meta >= 0)
            .ok_or_else(Exc::badarg)?;
        let kind = meta & 3;
        let next_level = level + 1;
        let next_leaves = leaves.get_mut(next_level).ok_or_else(Exc::badarg)?;
        if kind == 3 {
            let len = (meta >> 2) as usize;
            if len == 0 || len.checked_mul(2) != Some(payload.len()) {
                return Err(Exc::badarg());
            }
            collisions[len.min(16) - 1] += 1;
            depth = depth.max(next_level);
            *next_leaves += len as u64;
            continue;
        }
        let children = match kind {
            1 => payload,
            2 => payload.get(1..).ok_or_else(Exc::badarg)?,
            _ => return Err(Exc::badarg()),
        };
        let bucket = children
            .len()
            .checked_sub(1)
            .and_then(|index| bitmaps.get_mut(index))
            .ok_or_else(Exc::badarg)?;
        *bucket += 1;
        stack.extend(children.iter().map(|&child| (Eterm(child), next_level)));
    }
    let buckets = bitmaps
        .iter()
        .rposition(|n| *n != 0)
        .map_or(16, |n| (n + 1).max(16));
    let info = [
        make_tuple(p, &[atom("depth"), Eterm::small(depth as i64)]),
        make_tuple(p, &[atom("arrays"), Eterm::small(0), Eterm::NIL]),
        histogram(p, "collisions", &collisions),
        histogram(p, "bitmaps", &bitmaps[..buckets]),
        histogram(p, "leafs", &leaves),
    ];
    Ok(make_list(p, &info))
}

static INTERNAL_STATE: AtomicBool = AtomicBool::new(false);
const DEFAULT_UNICODE_LOOP_LIMIT: i64 = 40_000;
static UNICODE_LOOP_LIMIT: AtomicI64 = AtomicI64::new(DEFAULT_UNICODE_LOOP_LIMIT);
/// ERTS `re` loop limit (`CONTEXT_REDS * LOOP_FACTOR`).
const DEFAULT_RE_LOOP_LIMIT: i64 = 40_000;
static RE_LOOP_LIMIT: AtomicI64 = AtomicI64::new(DEFAULT_RE_LOOP_LIMIT);

fn atom_name(term: Eterm) -> &'static str {
    if term.is_atom() {
        name(term.atom_id()).unwrap_or("")
    } else {
        ""
    }
}

fn alloc_blocks_size_bytes(p: &mut Process, kind: Eterm) -> BifResult {
    if !kind.is_atom() {
        return Err(Exc::badarg());
    }
    match atom_name(kind) {
        "ets_alloc" => {
            let bytes = crate::ets::all_tables()
                .iter()
                .fold(0u64, |acc, table| {
                    acc.saturating_add((table.memory_words() as u64).saturating_mul(8))
                });
            Ok(make_uint(p, bytes))
        }
        "literal_alloc" => {
            let (_, bytes) = crate::ets::pterm::info();
            Ok(make_uint(p, bytes as u64))
        }
        "binary_alloc"
        | "driver_alloc"
        | "eheap_alloc"
        | "fix_alloc"
        | "ll_alloc"
        | "mseg_alloc"
        | "sl_alloc"
        | "std_alloc"
        | "sys_alloc"
        | "temp_alloc"
        | "test_alloc" => Ok(Eterm::UNDEFINED),
        _ => Ok(Eterm::UNDEFINED),
    }
}

pub(crate) fn alloc_blocks_size(p: &mut Process, args: &[Eterm]) -> BifResult {
    alloc_blocks_size_bytes(p, args[0])
}

pub(crate) fn get_internal_state(p: &mut Process, args: &[Eterm]) -> BifResult {
    if !INTERNAL_STATE.load(Ordering::Acquire) {
        return Err(Exc::error(atom("undef")));
    }
    match atom_name(args[0]) {
        "available_internal_state" => return Ok(Eterm::TRUE),
        "reds_left" => return Ok(Eterm::small(p.ctx.reds_left.max(0))),
        // Collections that fell back to an exact-size space, and processes killed because
        // even that could not be allocated (beamrt-specific).
        "gc_exact_retries" => {
            let n = crate::gc::GC_EXACT_RETRIES.load(Ordering::Relaxed);
            return Ok(make_uint(p, n));
        }
        "gc_oom_kills" => {
            let n = crate::gc::GC_OOM_KILLS.load(Ordering::Relaxed);
            return Ok(make_uint(p, n));
        }
        // Timers the schedulers' wheels hold, and `receive ... after` timers found dead in
        // them (beamrt-specific).
        "timer_wheel_len" => {
            let n = crate::scheduler::timer_wheel_len() as u64;
            return Ok(make_uint(p, n));
        }
        "stale_recv_timers" => {
            let n = crate::scheduler::STALE_RECV_TIMERS.load(Ordering::Relaxed);
            return Ok(make_uint(p, n));
        }
        // Only debug ERTS builds count `re` yield points.
        "re_yield_coverage" => return Ok(Eterm::UNDEFINED),
        "persistent_term" => {
            let (count, _) = crate::ets::pterm::info();
            let capacity = count.max(1).next_power_of_two().max(64) as u64;
            let pairs = [(atom("table"), make_uint(p, capacity))];
            return Ok(crate::map::from_pairs(p, &pairs));
        }
        _ => {}
    }
    let query = if args[0].is_tuple() {
        args[0].tuple_elems()
    } else {
        &[]
    };
    if let [key, arg] = query {
        if *key != atom("process_status") || !arg.is_local_pid() {
            return Err(Exc::badarg());
        }
        let status =
            scheduler::lookup(arg.pid_id()).map(|target| target.sh.state.load(Ordering::Acquire));
        return Ok(match status {
            Some(ST_RUNNING) => atom("running"),
            Some(ST_RUNNABLE) => atom("runnable"),
            Some(ST_WAITING) => atom("waiting"),
            Some(ST_EXITED) | None => Eterm::UNDEFINED,
            _ => return Err(Exc::badarg()),
        });
    }
    Err(Exc::badarg())
}

pub(crate) fn set_internal_state(p: &mut Process, args: &[Eterm]) -> BifResult {
    let option = atom_name(args[0]);
    let value = args[1];
    if option == "available_internal_state" && value.is_boolean() {
        return Ok(Eterm::from_bool(
            INTERNAL_STATE.swap(value == Eterm::TRUE, Ordering::AcqRel),
        ));
    }
    if !INTERNAL_STATE.load(Ordering::Acquire) {
        return Err(Exc::error(atom("undef")));
    }
    match option {
        // OTP release builds omit the compile-time ETS forced-trap facility.
        "ets_force_trap" => Ok(atom("notsup")),
        "ets_force_split" => {
            // beamrt's `ordered_set` uses a Rust BTreeMap (no ERTS contention-adapting
            // routing tree), so forcing routing-tree splits is a validated no-op that
            // matches OTP's `{OrderedSetTab, Bool} -> ok` / invalid -> `badarg` contract.
            if !value.is_tuple() {
                return Err(Exc::badarg());
            }
            let &[tab, flag] = value.tuple_elems() else {
                return Err(Exc::badarg());
            };
            if !flag.is_boolean() {
                return Err(Exc::badarg());
            }
            let Some(table) = crate::ets::whereis(tab.0) else {
                return Err(Exc::badarg());
            };
            if table.info().0 != crate::ets::TableType::OrderedSet {
                return Err(Exc::badarg());
            }
            if flag == Eterm::TRUE {
                table.mark_force_split();
            }
            Ok(Eterm::OK)
        }
        "reds_left" => {
            let n = crate::bignum::Int::from_term(value)
                .and_then(|n| n.to_i64())
                .ok_or_else(Exc::badarg)?;
            if (0..=abi::CONTEXT_REDS).contains(&n) {
                p.ctx.reds_left = n;
            }
            Ok(Eterm::TRUE)
        }
        "unicode_loop_limit" => {
            // beamrt's AOT unicode BIFs run iteratively without ERTS trapping; this
            // control tracks the configured positive limit (or resets to OTP's 40000
            // default) without chunking unicode BIF execution.
            let next = if value == atom("default") {
                DEFAULT_UNICODE_LOOP_LIMIT
            } else {
                crate::bignum::Int::from_term(value)
                    .and_then(|n| n.to_i64())
                    .filter(|&n| n > 0)
                    .ok_or_else(Exc::badarg)?
            };
            let prev = UNICODE_LOOP_LIMIT.swap(next, Ordering::AcqRel);
            Ok(make_uint(p, prev as u64))
        }
        "re_loop_limit" => {
            // beamrt's `re` slices global matches by count, not by PCRE loop steps; the
            // control keeps OTP's set/reset contract (previous value back, `default` resets).
            let next = if value == atom("default") {
                DEFAULT_RE_LOOP_LIMIT
            } else {
                crate::bignum::Int::from_term(value)
                    .and_then(|n| n.to_i64())
                    .filter(|&n| n > 0)
                    .ok_or_else(Exc::badarg)?
            };
            let prev = RE_LOOP_LIMIT.swap(next, Ordering::AcqRel);
            Ok(make_uint(p, prev as u64))
        }
        "wait" => match atom_name(value) {
            "deallocations" | "thread_progress" | "timer_cancellations" => Ok(Eterm::OK),
            _ => Err(Exc::badarg()),
        },
        // beamrt-specific fault injection: the caller's next collection in
        // `beamrt_gc_alloc` leaves no free words, which ends it with reason `killed`.
        "gc_alloc_shortfall" if value == Eterm::TRUE => {
            crate::gc::inject_alloc_shortfall(p.pid());
            Ok(Eterm::OK)
        }
        "mbuf" => {
            let (copy, fragment) = heap::copy_to_frag(value);
            p.attach_frag(fragment);
            Ok(copy)
        }
        _ => Err(Exc::badarg()),
    }
}

pub(crate) fn instructions(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(Eterm::NIL)
}

pub(crate) fn interpreter_size(_: &mut Process, _: &[Eterm]) -> BifResult {
    Ok(Eterm::small(0))
}

pub(crate) fn breakpoint(_: &mut Process, args: &[Eterm]) -> BifResult {
    let mfa = args[0];
    if !args[1].is_boolean()
        || !mfa.is_tuple()
        || !matches!(mfa.tuple_elems(), [module, function, arity]
            if module.is_atom() && function.is_atom() && (arity.is_small() || *arity == atom("_")))
    {
        return Err(Exc::badarg());
    }
    Ok(Eterm::small(0))
}

pub(crate) fn disassemble(_: &mut Process, _: &[Eterm]) -> BifResult {
    // OTP accepts native code references here, but the AOT runtime exposes no
    // BEAM instruction stream or mutable instruction pointer.
    Ok(Eterm::FALSE)
}

pub(crate) fn lcnt_disabled(_: &mut Process, _: &[Eterm]) -> BifResult {
    // This is the result from ERTS builds without lock-count instrumentation.
    Ok(Eterm::ERROR)
}

#[derive(Clone, Copy)]
enum SchedulerType {
    Normal,
    Cpu,
    Io,
}

impl SchedulerType {
    fn name(self) -> Eterm {
        atom(match self {
            Self::Normal => "normal",
            Self::Cpu => "dirty_cpu",
            Self::Io => "dirty_io",
        })
    }
}

pub(crate) fn dirty(p: &mut Process, args: &[Eterm]) -> BifResult {
    let kind = match atom_name(args[0]) {
        "normal" => SchedulerType::Normal,
        "dirty_cpu" => SchedulerType::Cpu,
        "dirty_io" => SchedulerType::Io,
        _ => return Err(Exc::badarg()),
    };
    run_dirty(p, kind, args[1], args[2])
}

pub(crate) fn dirty_cpu(p: &mut Process, args: &[Eterm]) -> BifResult {
    run_dirty(p, SchedulerType::Cpu, args[0], args[1])
}

pub(crate) fn dirty_io(p: &mut Process, args: &[Eterm]) -> BifResult {
    run_dirty(p, SchedulerType::Io, args[0], args[1])
}

#[cfg(target_arch = "wasm32")]
fn run_dirty(p: &mut Process, kind: SchedulerType, operation: Eterm, value: Eterm) -> BifResult {
    dirty_operation(p, kind, operation, value)
}

#[cfg(not(target_arch = "wasm32"))]
fn run_dirty(p: &mut Process, kind: SchedulerType, operation: Eterm, value: Eterm) -> BifResult {
    match kind {
        SchedulerType::Normal => dirty_operation(p, kind, operation, value),
        SchedulerType::Io | SchedulerType::Cpu => {
            // run_dirty switches out from the process stack. The generic compiled
            // BIF trampoline calls on the scheduler stack and only handles normal
            // traps. It requires a separate migration continuation.
            let here = &operation as *const Eterm as usize;
            if !(p.stack_lo()..p.stack_hi()).contains(&here) {
                return Err(Exc::error(atom("notsup")));
            }
            let result = std::sync::Arc::new(std::sync::OnceLock::new());
            let out = result.clone();
            scheduler::run_dirty(
                p,
                matches!(kind, SchedulerType::Io),
                Box::new(move |p| {
                    let _ = out.set(dirty_operation(p, kind, operation, value));
                    0
                }),
            );
            result
                .get()
                .copied()
                .unwrap_or_else(|| Err(Exc::system_limit()))
        }
    }
}

fn dirty_operation(
    p: &mut Process,
    kind: SchedulerType,
    operation: Eterm,
    value: Eterm,
) -> BifResult {
    match atom_name(operation) {
        "scheduler" if value == atom("type") => Ok(kind.name()),
        "error" => match atom_name(value) {
            "notsup" | "undef" | "badarith" | "noproc" | "system_limit" => Err(Exc::error(value)),
            _ => Err(Exc::badarg()),
        },
        "copy" => {
            let mut list = Eterm::NIL;
            for _ in 0..1000 {
                let copy = heap::copy_term(value, p);
                list = heap::make_cons(p, copy, list);
            }
            Ok(list)
        }
        "send" => {
            if value.is_local_pid() {
                let msg = make_tuple(p, &[Eterm::OK, p.pid()]);
                let _ = scheduler::send(Some(p), value, msg, false);
            }
            Ok(Eterm::OK)
        }
        #[cfg(target_arch = "wasm32")]
        "wait" => Err(Exc::error(atom("notsup"))),
        #[cfg(not(target_arch = "wasm32"))]
        "wait" => {
            let ms = crate::bignum::Int::from_term(value)
                .and_then(|v| v.to_i64())
                .ok_or_else(Exc::badarg)?;
            let delay = std::time::Duration::from_millis(ms.max(0) as u64);
            if matches!(kind, SchedulerType::Cpu) {
                let start = crate::sys::clock::Instant::now();
                while start.elapsed() < delay {
                    crate::sys::thread::yield_now();
                }
            } else {
                crate::sys::thread::sleep(delay);
            }
            Ok(Eterm::OK)
        }
        "reschedule" if value == Eterm::small(0) => Ok(Eterm::OK),
        "reschedule" if value.as_small().is_some_and(|n| n > 0 && n % 2 == 0) => {
            Err(Exc::error(atom("notsup")))
        }
        _ => Err(Exc::badarg()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::process::{Entry, Process, MIN_HEAP_SIZE};

    fn test_proc() -> Process {
        Process::new(
            1,
            Entry::Rust(None),
            MIN_HEAP_SIZE,
            crate::asm_ctx::alloc_stack(64 * 1024),
        )
    }

    #[test]
    fn internal_state_introspection_and_controls() {
        struct GlobalStateGuard {
            prev_internal_state: bool,
            prev_unicode_limit: i64,
        }
        impl Drop for GlobalStateGuard {
            fn drop(&mut self) {
                INTERNAL_STATE.store(self.prev_internal_state, Ordering::Release);
                UNICODE_LOOP_LIMIT.store(self.prev_unicode_limit, Ordering::Release);
            }
        }
        let _guard = GlobalStateGuard {
            prev_internal_state: INTERNAL_STATE.load(Ordering::Acquire),
            prev_unicode_limit: UNICODE_LOOP_LIMIT.load(Ordering::Acquire),
        };

        let mut p = test_proc();
        // alloc_blocks_size/1 works even when available_internal_state is false.
        INTERNAL_STATE.store(false, Ordering::Release);
        let ets_bytes = alloc_blocks_size(&mut p, &[atom("ets_alloc")])
            .expect("alloc_blocks_size(ets_alloc) without internal state");
        assert!(ets_bytes.as_small().is_some_and(|n| n >= 0));
        assert_eq!(
            alloc_blocks_size(&mut p, &[atom("fix_alloc")]).expect("fix_alloc"),
            Eterm::UNDEFINED
        );
        assert!(alloc_blocks_size(&mut p, &[Eterm::small(1)]).is_err());

        let prev = set_internal_state(&mut p, &[atom("available_internal_state"), Eterm::TRUE])
            .expect("enable internal state");
        assert_eq!(prev, Eterm::FALSE);

        // persistent_term returns #{table => Capacity} with power-of-two capacity >= 64.
        let pt = get_internal_state(&mut p, &[atom("persistent_term")])
            .expect("get_internal_state(persistent_term)");
        assert!(pt.is_map());
        let cap = crate::map::get(pt, atom("table"))
            .and_then(|v| v.as_small())
            .expect("table capacity small int");
        assert!(cap >= 64 && (cap as usize).is_power_of_two());

        // unicode_loop_limit tracks previous value, resets on `default`, and rejects <= 0.
        let old = set_internal_state(&mut p, &[atom("unicode_loop_limit"), Eterm::small(10)])
            .expect("set unicode_loop_limit");
        assert_eq!(old, Eterm::small(DEFAULT_UNICODE_LOOP_LIMIT));
        let prev_custom =
            set_internal_state(&mut p, &[atom("unicode_loop_limit"), atom("default")])
                .expect("reset unicode_loop_limit");
        assert_eq!(prev_custom, Eterm::small(10));
        assert!(set_internal_state(&mut p, &[atom("unicode_loop_limit"), Eterm::small(0)]).is_err());
        assert!(set_internal_state(&mut p, &[atom("unicode_loop_limit"), Eterm::small(-1)]).is_err());

        // wait deallocations / thread_progress / timer_cancellations succeed synchronously;
        // unknown wait fails with badarg.
        assert_eq!(
            set_internal_state(&mut p, &[atom("wait"), atom("deallocations")]).expect("wait dealloc"),
            Eterm::OK
        );
        assert_eq!(
            set_internal_state(&mut p, &[atom("wait"), atom("thread_progress")])
                .expect("wait thread_progress"),
            Eterm::OK
        );
        assert_eq!(
            set_internal_state(&mut p, &[atom("wait"), atom("timer_cancellations")])
                .expect("wait timer_cancellations"),
            Eterm::OK
        );
        assert!(set_internal_state(&mut p, &[atom("wait"), atom("unknown_wait")]).is_err());

        // ets_force_split validates `{OrderedSetTab, Bool}` and rejects sets / invalid args.
        let ord = crate::ets::new_table(
            atom("ord_force_split_test").0,
            crate::ets::TableOpts {
                ty: crate::ets::TableType::OrderedSet,
                ..Default::default()
            },
            p.pid().0,
        )
        .expect("ordered_set table");
        let ord_tid = Eterm(crate::ets::tab_id_term(&ord));
        let set_tab = crate::ets::new_table(
            atom("set_force_split_test").0,
            crate::ets::TableOpts::default(),
            p.pid().0,
        )
        .expect("set table");
        let set_tid = Eterm(crate::ets::tab_id_term(&set_tab));
        let ok_true = heap::make_tuple(&mut p, &[ord_tid, Eterm::TRUE]);
        let ok_false = heap::make_tuple(&mut p, &[ord_tid, Eterm::FALSE]);
        let bad_set = heap::make_tuple(&mut p, &[set_tid, Eterm::TRUE]);
        let bad_flag = heap::make_tuple(&mut p, &[ord_tid, Eterm::small(1)]);
        assert_eq!(
            set_internal_state(&mut p, &[atom("ets_force_split"), ok_true]).expect("true"),
            Eterm::OK
        );
        assert_eq!(
            set_internal_state(&mut p, &[atom("ets_force_split"), ok_false]).expect("false"),
            Eterm::OK
        );
        assert!(set_internal_state(&mut p, &[atom("ets_force_split"), bad_set]).is_err());
        assert!(set_internal_state(&mut p, &[atom("ets_force_split"), bad_flag]).is_err());
        assert!(set_internal_state(&mut p, &[atom("ets_force_split"), atom("bad")]).is_err());
        let _ = crate::ets::delete_table(&ord, p.pid().0);
        let _ = crate::ets::delete_table(&set_tab, p.pid().0);
    }
}
