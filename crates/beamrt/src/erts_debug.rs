//! Debug BIFs over the native heap and scheduler.

use crate::atom::{atom, name};
use crate::bif::{charge, BifResult, Exc};
use crate::heap::{self, make_list, make_tuple, make_uint, TermAlloc};
use crate::process::{Process, ST_EXITED, ST_RUNNABLE, ST_RUNNING, ST_WAITING};
use crate::{binary, scheduler, Eterm};
use beamc_core::abi;
use std::collections::HashMap;
use std::sync::atomic::{AtomicBool, Ordering};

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
        if matches!(term.subtag(), abi::HDR_REFC_BIN | abi::HDR_RESOURCE_BIN) {
            heap::offheap_incref(heap::offheap_of(dest));
            p.track_offheap(dest);
        }
        if term.subtag() == abi::HDR_MAP && !term.word_term(0).is_small() {
            // Relocate the read-only flatmap into the usual GC-scannable layout.
            *dest.add(1) = Eterm::small((crate::map::size(term) as i64) << 2).0;
        }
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

fn atom_name(term: Eterm) -> &'static str {
    if term.is_atom() {
        name(term.atom_id()).unwrap_or("")
    } else {
        ""
    }
}

pub(crate) fn get_internal_state(p: &mut Process, args: &[Eterm]) -> BifResult {
    if !INTERNAL_STATE.load(Ordering::Acquire) {
        return Err(Exc::error(atom("undef")));
    }
    match atom_name(args[0]) {
        "available_internal_state" => return Ok(Eterm::TRUE),
        "reds_left" => return Ok(Eterm::small(p.ctx.reds_left.max(0))),
        _ => {}
    }
    let query = if args[0].is_tuple() {
        args[0].tuple_elems()
    } else {
        &[]
    };
    if let [key, pid] = query {
        if *key != atom("process_status") || !pid.is_local_pid() {
            return Err(Exc::badarg());
        }
        let status =
            scheduler::lookup(pid.pid_id()).map(|target| target.sh.state.load(Ordering::Acquire));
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
        "reds_left" => {
            let n = crate::bignum::Int::from_term(value)
                .and_then(|n| n.to_i64())
                .ok_or_else(Exc::badarg)?;
            if (0..=abi::CONTEXT_REDS).contains(&n) {
                p.ctx.reds_left = n;
            }
            Ok(Eterm::TRUE)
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

fn run_dirty(p: &mut Process, kind: SchedulerType, operation: Eterm, value: Eterm) -> BifResult {
    match kind {
        SchedulerType::Normal => dirty_operation(p, kind, operation, value),
        SchedulerType::Io | SchedulerType::Cpu => {
            // run_dirty switches out from the process stack. The generic compiled
            // BIF trampoline calls on the scheduler stack and only handles normal
            // traps. It requires a separate migration continuation.
            let here = &operation as *const Eterm as usize;
            if !(p.stack_lo..p.stack_hi).contains(&here) {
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
        "wait" => {
            let ms = crate::bignum::Int::from_term(value)
                .and_then(|v| v.to_i64())
                .ok_or_else(Exc::badarg)?;
            let delay = std::time::Duration::from_millis(ms.max(0) as u64);
            if matches!(kind, SchedulerType::Cpu) {
                let start = std::time::Instant::now();
                while start.elapsed() < delay {
                    std::thread::yield_now();
                }
            } else {
                std::thread::sleep(delay);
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
