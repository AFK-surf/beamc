//! Runtime integration and stress tests for `beamrt` (Track 4).
//!
//! Heavy tests take `HEAVY` so that latency/memory measurements are not disturbed by other
//! tests in the same binary.

mod common;

use beamrt::atom;
use beamrt::heap;
use beamrt::process::{Priority, Proc};
use beamrt::scheduler::{self, SpawnOpts};
use beamrt::term::Eterm;
use beamrt::Eterm as E;
use common::checked;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

static HEAVY: Mutex<()> = Mutex::new(());

fn heavy() -> std::sync::MutexGuard<'static, ()> {
    HEAVY.lock().unwrap_or_else(|e| e.into_inner())
}

fn init_bif_families() {
    static INIT: std::sync::Once = std::sync::Once::new();
    INIT.call_once(beamrt::bif::link_all_bif_families);
}

fn run(f: impl FnOnce(&mut Proc) + Send + 'static) -> String {
    init_bif_families();
    let r = common::spawn_and_wait(f, SpawnOpts::default());
    format!("{}", r.term)
}

fn a(s: &str) -> E {
    atom::atom(s)
}

/// The harness itself: an assertion that fails in a process fails its test, not the program.
#[test]
fn a_failed_assertion_in_a_process_reaches_the_test() {
    let failure = |f: fn(&mut Proc)| {
        let panic = std::panic::catch_unwind(|| run(f)).expect_err("the assertion failed");
        *panic.downcast::<&str>().expect("a literal message")
    };
    assert_eq!(failure(|_| panic!("own")), "own");
    // The test's process would wait forever for the one it started.
    let started = failure(|p| {
        let me = p.pid();
        p.spawn(checked(me, |_| panic!("started")));
        p.receive_any(None);
    });
    assert_eq!(started, "started");
    // An exit is not a failure.
    assert_eq!(run(|p| p.exit(a("boom"))), "boom");
}

#[test]
fn process_runs_and_exits_normally() {
    assert_eq!(
        run(|p| {
            let t = p.tuple(&[Eterm::small(1), a("ok")]);
            assert_eq!(format!("{t}"), "{1,ok}");
        }),
        "normal"
    );
}

#[test]
fn refc_binary_pressure_requests_collection() {
    assert_eq!(
        run(|p| {
            let bytes = vec![0; 400_000];
            let live = p.binary(&bytes);
            assert!(p.process().gc_wanted());
            p.push_root(live);
            p.gc_if_needed();
            assert!(!p.process().gc_wanted());
            assert_eq!(p.process().heap.mso.len(), 1);

            let _ = p.pop_root();
            let _ = p.binary(&bytes);
            assert!(p.process().gc_wanted());
            p.gc_if_needed();
            assert!(p.process().heap.mso.is_empty());
        }),
        "normal"
    );
}

#[test]
fn ping_pong_and_selective_receive() {
    let r = run(|p| {
        let me = p.pid();
        let pong = p.spawn(move |q| loop {
            let m = q.receive_any(None).unwrap();
            let e = m.tuple_elems();
            if e[0] == a("stop") {
                return;
            }
            let reply = q.tuple(&[a("pong"), e[1]]);
            q.send(me, reply);
        });
        for i in 0..1000 {
            let m = p.tuple(&[a("ping"), Eterm::small(i)]);
            p.send(pong, m);
            let got = p
                .receive(
                    |m| m.is_tuple() && m.tuple_elems()[1] == Eterm::small(i),
                    None,
                )
                .unwrap();
            assert_eq!(got.tuple_elems()[0], a("pong"));
            p.gc_if_needed();
        }
        let stop = p.tuple(&[a("stop")]);
        p.send(pong, stop);
        // Selective receive: skip non-matching messages and keep them in order.
        p.send(me, Eterm::small(1));
        p.send(me, Eterm::small(2));
        p.send(me, Eterm::small(3));
        assert_eq!(
            p.receive(|m| m == Eterm::small(2), None),
            Some(Eterm::small(2))
        );
        assert_eq!(p.receive_any(None), Some(Eterm::small(1)));
        assert_eq!(p.receive_any(None), Some(Eterm::small(3)));
    });
    assert_eq!(r, "normal");
}

#[test]
fn receive_after_timeout() {
    let r = run(|p| {
        let t0 = Instant::now();
        assert_eq!(p.receive_any(Some(Duration::from_millis(30))), None);
        let el = t0.elapsed();
        assert!(el >= Duration::from_millis(29), "{el:?}");
        assert!(el < Duration::from_millis(500), "{el:?}");
        assert_eq!(p.receive_any(Some(Duration::ZERO)), None);
        // A message arriving before the deadline wins.
        let me = p.pid();
        p.spawn(move |q| {
            q.receive_any(Some(Duration::from_millis(5)));
            q.send(me, Eterm::small(42));
        });
        assert_eq!(
            p.receive_any(Some(Duration::from_secs(5))),
            Some(Eterm::small(42))
        );
    });
    assert_eq!(r, "normal");
}

// ------------------------------------------------------------------------------------------
// Helpers
// ------------------------------------------------------------------------------------------

fn rss_bytes() -> Option<usize> {
    let s = std::fs::read_to_string("/proc/self/statm").ok()?;
    let pages: usize = s.split_whitespace().nth(1)?.parse().ok()?;
    Some(pages * 4096)
}

fn percentile(v: &mut [u64], q: f64) -> u64 {
    v.sort_unstable();
    if v.is_empty() {
        return 0;
    }
    v[((v.len() as f64 - 1.0) * q).round() as usize]
}

// ------------------------------------------------------------------------------------------
// 1. 50,000-process spawn + ring message passing, O(1) reclamation, memory
// ------------------------------------------------------------------------------------------

#[test]
fn ring_50k_processes() {
    let _g = heavy();
    const N: usize = 50_000;
    const ROUNDS: i64 = 4;
    let ring_pids = Arc::new(Mutex::new(Vec::with_capacity(N)));
    let rp2 = ring_pids.clone();
    let rss0 = rss_bytes();
    let stats = Arc::new(Mutex::new((
        Duration::ZERO,
        Duration::ZERO,
        0usize,
        Duration::ZERO,
    )));
    let st2 = stats.clone();
    let r = run(move |p| {
        let t0 = Instant::now();
        let mut next = p.pid();
        let mut pids = Vec::with_capacity(N);
        for _ in 0..N {
            let n = next;
            next = p.spawn(move |q| loop {
                let m = q.receive_any(None).unwrap();
                q.send(n, m);
                if m == a("stop") {
                    return;
                }
                q.gc_if_needed();
            });
            pids.push(next);
        }
        let first = next;
        let spawn_t = t0.elapsed();
        let t1 = Instant::now();
        let mut rss_peak = 0;
        let tok = p.tuple(&[a("token"), Eterm::small(ROUNDS)]);
        p.send(first, tok);
        loop {
            let m = p.receive_any(None).unwrap();
            let k = m.tuple_elems()[1].small_value();
            if k == ROUNDS {
                // Every process has run at least once and is parked in `receive`.
                rss_peak = rss_bytes().unwrap_or(0);
                #[cfg(target_os = "linux")]
                {
                    let c = scheduler::lookup(first.pid_id()).unwrap();
                    let q = unsafe { c.proc_mut() };
                    let (lo, hi) = (q.stack_lo, q.stack_hi);
                    eprintln!(
                        "ring_50k: sample process: stack pages resident {} ({} B used at last switch), young heap {} words, frags {} words",
                        beamrt::asm_ctx::resident_pages(lo, hi),
                        hi - q.switch_sp,
                        q.heap.young.words(),
                        q.heap.frag_words
                    );
                }
            }
            if k == 1 {
                break;
            }
            let t = p.tuple(&[a("token"), Eterm::small(k - 1)]);
            p.send(first, t);
            p.gc_if_needed();
        }
        let ring_t = t1.elapsed();
        let t2 = Instant::now();
        p.send(first, a("stop"));
        assert_eq!(p.receive_any(None), Some(a("stop")));
        // Wait until every ring process has been reclaimed.
        for pid in pids.iter() {
            while scheduler::is_alive(*pid) {
                p.receive_any(Some(Duration::from_millis(1)));
            }
        }
        *rp2.lock().unwrap() = pids;
        *st2.lock().unwrap() = (spawn_t, ring_t, rss_peak, t2.elapsed());
    });
    assert_eq!(r, "normal");
    let (spawn_t, ring_t, rss_peak, teardown_t) = *stats.lock().unwrap();
    let hops = N as f64 * ROUNDS as f64;
    eprintln!(
        "ring_50k: size_of ProcCell = {} bytes",
        std::mem::size_of::<beamrt::process::ProcCell>()
    );
    let rss1 = rss_bytes();
    eprintln!(
        "ring_50k: spawn {N} in {:.1} ms ({:.2} us/spawn); {} hops in {:.1} ms ({:.0} ns/hop); teardown {:.1} ms",
        spawn_t.as_secs_f64() * 1e3,
        spawn_t.as_secs_f64() * 1e6 / N as f64,
        hops,
        ring_t.as_secs_f64() * 1e3,
        ring_t.as_secs_f64() * 1e9 / hops,
        teardown_t.as_secs_f64() * 1e3
    );
    if let (Some(r0), Some(r1)) = (rss0, rss1) {
        eprintln!(
            "ring_50k: RSS before {:.1} MiB, peak {:.1} MiB ({:.2} KiB/process), after exit {:.1} MiB",
            r0 as f64 / 1048576.0,
            rss_peak as f64 / 1048576.0,
            (rss_peak.saturating_sub(r0)) as f64 / 1024.0 / N as f64,
            r1 as f64 / 1048576.0
        );
        assert!(
            (rss_peak.saturating_sub(r0)) / N < 32 * 1024,
            "per-process memory too high"
        );
    }
    // O(1) reclamation: every ring process is gone from the process table.
    let pids = ring_pids.lock().unwrap();
    assert_eq!(pids.len(), N);
    assert!(pids.iter().all(|p| !scheduler::is_alive(*p)));
}

// ------------------------------------------------------------------------------------------
// 2. Per-process GC stress: concurrent processes allocating millions of objects
// ------------------------------------------------------------------------------------------

/// Builds `{I, [I, I+1], <<Bytes>>, #{k => I}}`; the binary is a refc binary for some `I`.
fn make_item(p: &mut Proc, i: i64) -> Eterm {
    let l = p.list(&[Eterm::small(i), Eterm::small(i + 1)]);
    let len = if i % 7 == 0 {
        100 + (i % 50) as usize
    } else {
        (i % 40) as usize
    };
    let bytes: Vec<u8> = (0..len).map(|k| (i as usize + k) as u8).collect();
    let b = p.binary(&bytes);
    let m = {
        let proc_ = p.process();
        let m0 = beamrt::map::empty(proc_);
        beamrt::map::put(proc_, m0, a("k"), Eterm::small(i))
    };
    p.tuple(&[Eterm::small(i), l, b, m])
}

fn check_item(t: Eterm, i: i64) {
    let e = t.tuple_elems();
    assert_eq!(e[0], Eterm::small(i));
    let l: Vec<Eterm> = e[1].list_iter().collect();
    assert_eq!(l, vec![Eterm::small(i), Eterm::small(i + 1)]);
    let len = if i % 7 == 0 {
        100 + (i % 50) as usize
    } else {
        (i % 40) as usize
    };
    let bytes = beamrt::binary::to_bytes(e[2]);
    assert_eq!(bytes.len(), len);
    for (k, b) in bytes.iter().enumerate() {
        assert_eq!(*b, (i as usize + k) as u8, "binary corrupted at item {i}");
    }
    assert_eq!(beamrt::map::get(e[3], a("k")), Some(Eterm::small(i)));
}

#[test]
fn gc_stress_concurrent_processes() {
    let _g = heavy();
    const PROCS: usize = 16;
    const ITERS: i64 = 60_000;
    const WINDOW: usize = 200;
    let rc0 = beamrt::binary::LIVE_RC_BINARIES.load(Ordering::SeqCst);
    let gcs0 =
        beamrt::gc::GC_MINOR.load(Ordering::Relaxed) + beamrt::gc::GC_MAJOR.load(Ordering::Relaxed);
    let words0 = beamrt::gc::GC_WORDS_RECLAIMED.load(Ordering::Relaxed);
    let t0 = Instant::now();
    let r = run(|p| {
        let me = p.pid();
        for w in 0..PROCS {
            let link = SpawnOpts {
                link: true,
                ..Default::default()
            };
            p.spawn_opt(
                checked(me, move |q| {
                    // Live window kept in x0 as a list of the newest WINDOW items (rest is garbage).
                    q.set_x(0, Eterm::NIL);
                    let mut window_len = 0usize;
                    for i in 0..ITERS {
                        let item = make_item(q, i);
                        let x0 = q.x(0);
                        let cell = q.cons(item, x0);
                        q.set_x(0, cell);
                        window_len += 1;
                        if window_len > WINDOW {
                            // Drop the oldest half by rebuilding the window (creates garbage).
                            let keep: Vec<Eterm> = q.x(0).list_iter().take(WINDOW / 2).collect();
                            let l = q.list(&keep);
                            q.set_x(0, l);
                            window_len = WINDOW / 2;
                        }
                        if i % 1000 == 999 {
                            // Verify the whole live window after collections.
                            q.gc(i % 10_000 == 9_999);
                            let mut expect = i;
                            for t in q.x(0).list_iter() {
                                check_item(t, expect);
                                expect -= 1;
                            }
                        } else {
                            q.gc_if_needed();
                        }
                        q.bump_reds(1);
                    }
                    let done = q.tuple(&[a("done"), Eterm::small(w as i64)]);
                    q.send(me, done);
                }),
                link,
            );
        }
        for _ in 0..PROCS {
            p.receive_any(None).unwrap();
        }
    });
    assert_eq!(r, "normal");
    // Every process exited: all refc binaries must be released.
    let deadline = Instant::now() + Duration::from_secs(5);
    while beamrt::binary::LIVE_RC_BINARIES.load(Ordering::SeqCst) > rc0 && Instant::now() < deadline
    {
        std::thread::sleep(Duration::from_millis(5));
    }
    let gcs = beamrt::gc::GC_MINOR.load(Ordering::Relaxed)
        + beamrt::gc::GC_MAJOR.load(Ordering::Relaxed)
        - gcs0;
    let reclaimed = beamrt::gc::GC_WORDS_RECLAIMED.load(Ordering::Relaxed) - words0;
    let objects = PROCS as u64 * ITERS as u64 * 6;
    eprintln!(
        "gc_stress: {PROCS} procs x {ITERS} items ({:.1} M heap objects) in {:.2} s, {gcs} GCs, {:.1} MiB reclaimed, live refc binaries after exit: {} (before {rc0})",
        objects as f64 / 1e6,
        t0.elapsed().as_secs_f64(),
        reclaimed as f64 * 8.0 / 1048576.0,
        beamrt::binary::LIVE_RC_BINARIES.load(Ordering::SeqCst)
    );
    assert!(gcs > 1000);
    assert_eq!(
        beamrt::binary::LIVE_RC_BINARIES.load(Ordering::SeqCst),
        rc0,
        "refc binary leak"
    );
}

// ------------------------------------------------------------------------------------------
// 3. Soft real-time: high-priority wake latency while every core is flooded
// ------------------------------------------------------------------------------------------

#[inline(never)]
fn one_reduction_of_work(x: u64) -> u64 {
    // Roughly the cost of a small BEAM function call.
    std::hint::black_box(
        x.wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407),
    )
}

// A single scheduler makes dispatch order observable. A replacement can
// run the receiver early, so require that it was dispatched by the time
// the normal process resumes, without prescribing a particular OS thread.
fn preemption_order() {
    use beamrt::process::{ST_RUNNABLE, ST_WAITING};
    assert_eq!(scheduler::runtime().schedulers.len(), 1);
    let (tx, rx) = std::sync::mpsc::channel();
    let high = scheduler::spawn_rust(
        move |p| tx.send(p.receive_any(None)).unwrap(),
        SpawnOpts { priority: Priority::High, ..Default::default() },
        None,
    );
    let waiter = scheduler::lookup(high.pid_id()).unwrap();
    while waiter.sh.state.load(Ordering::SeqCst) != ST_WAITING {
        std::thread::yield_now();
    }
    run(move |p| {
        let before = p.process().context_switches;
        p.send(high, Eterm::small(42));
        assert_ne!(waiter.sh.state.load(Ordering::SeqCst), ST_WAITING, "missing wake");
        let budget = p.process().ctx.reds_left;
        p.bump_reds(budget);
        assert!(p.process().context_switches > before, "missing preemption");
        assert_ne!(waiter.sh.state.load(Ordering::SeqCst), ST_RUNNABLE, "priority inversion");
    });
    assert_eq!(rx.recv().unwrap(), Some(Eterm::small(42)));
}

#[test]
fn soft_realtime_preemption_latency() {
    const CHILD: &str = "BEAMRT_TEST_PREEMPTION_ORDER";
    if std::env::var_os(CHILD).is_some() {
        return preemption_order();
    }
    let status = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", "soft_realtime_preemption_latency", "--nocapture"])
        .env(CHILD, "1")
        .env("BEAMRT_SCHEDULERS", "1")
        .status()
        .unwrap();
    assert!(status.success(), "preemption order check exited with {status}");

    // Keep measuring under load. A single descheduled receiver can build
    // up hundreds of samples, so use the dispatch order above as the gate.
    let _g = heavy();
    let rt = scheduler::runtime();
    let n_sched = rt.schedulers.len();
    let stop = Arc::new(AtomicUsize::new(0));
    let slices = Arc::new(AtomicU64::new(0));
    let slice_ns = Arc::new(AtomicU64::new(0));
    // Flood: 2 CPU-bound processes per scheduler, consuming reductions like compiled code.
    for _ in 0..2 * n_sched {
        let stop = stop.clone();
        let slices = slices.clone();
        let slice_ns = slice_ns.clone();
        scheduler::spawn_rust(
            move |p| {
                let mut x = 0u64;
                let mut t = Instant::now();
                while stop.load(Ordering::Relaxed) == 0 {
                    for _ in 0..64 {
                        x = one_reduction_of_work(x);
                        p.bump_reds(1);
                    }
                    if p.process().ctx.reds_left >= beamc_core::abi::CONTEXT_REDS - 64 {
                        // A new slice started: account the previous one.
                        slices.fetch_add(1, Ordering::Relaxed);
                        let now = Instant::now();
                        slice_ns.fetch_add((now - t).as_nanos() as u64, Ordering::Relaxed);
                        t = now;
                    }
                }
                std::hint::black_box(x);
            },
            SpawnOpts::default(),
            None,
        );
    }
    std::thread::sleep(Duration::from_millis(50));
    let base = Instant::now();
    let samples = Arc::new(Mutex::new(Vec::<u64>::with_capacity(4000)));
    let s2 = samples.clone();
    const N: usize = 3000;
    let (tx, rx) = std::sync::mpsc::channel();
    let ping = scheduler::spawn_rust(
        move |p| {
            tx.send(()).unwrap();
            for _ in 0..N {
                let m = p.receive_any(None).unwrap();
                let now = base.elapsed().as_nanos() as u64;
                let sent = beamrt::bignum::Int::from_term(m)
                    .and_then(|i| i.to_i64())
                    .unwrap() as u64;
                s2.lock().unwrap().push(now - sent);
                p.gc_if_needed();
            }
            tx.send(()).unwrap();
        },
        SpawnOpts {
            priority: Priority::High,
            ..Default::default()
        },
        None,
    );
    rx.recv().unwrap();
    std::thread::sleep(Duration::from_millis(5));
    for _ in 0..N {
        let ts = base.elapsed().as_nanos() as i64;
        scheduler::send_external(ping, |f| heap::make_int(f, ts));
        // ~1 ms between pings (sleeping, so the sender does not steal a core from the
        // schedulers), jittered so samples land at random points of the time slices.
        let jitter = (ts as u64 / 7) % 400;
        std::thread::sleep(Duration::from_micros(600 + jitter));
    }
    rx.recv().unwrap();
    stop.store(1, Ordering::Relaxed);
    let mut v = samples.lock().unwrap().clone();
    assert_eq!(v.len(), N, "ping process missed messages");
    let sl = slices.load(Ordering::Relaxed).max(1);
    let mean_slice_us = slice_ns.load(Ordering::Relaxed) as f64 / sl as f64 / 1e3;
    let p50 = percentile(&mut v, 0.50);
    let p99 = percentile(&mut v, 0.99);
    let p999 = percentile(&mut v, 0.999);
    let max = *v.iter().max().unwrap();
    eprintln!(
        "soft_rt: {n_sched} schedulers flooded by {} CPU-bound procs (mean slice {:.1} us = {} reds); high-prio wake latency p50 {:.1} us, p99 {:.1} us, p99.9 {:.1} us, max {:.1} us",
        2 * n_sched,
        mean_slice_us,
        beamc_core::abi::CONTEXT_REDS,
        p50 as f64 / 1e3,
        p99 as f64 / 1e3,
        p999 as f64 / 1e3,
        max as f64 / 1e3
    );
    // Let the flood exit.
    std::thread::sleep(Duration::from_millis(20));
}

// ------------------------------------------------------------------------------------------
// 4. EEP-76 priority message bypassing a flooded mailbox in O(1)
// ------------------------------------------------------------------------------------------

#[test]
fn eep76_priority_message_bypasses_flood() {
    let r = run(|p| {
        let me = p.pid();
        let palias = p.alias(true);
        let plain_alias = p.alias(false);
        const FLOOD: i64 = 10_000;
        p.spawn(move |q| {
            for i in 0..FLOOD {
                let m = q.tuple(&[a("flood"), Eterm::small(i)]);
                q.send(me, m);
            }
            // Ordinary send to the priority alias stays ordinary.
            q.send(palias, a("not_urgent"));
            // Priority send to a non-priority alias is ordinary too.
            q.send_priority(plain_alias, a("plain_alias_prio"));
            q.send_priority(palias, a("urgent"));
            q.send(me, a("sync"));
        });
        // Wait until everything arrived (count without scanning).
        loop {
            scheduler::fetch_signals(p.process());
            if p.process().mbox.len() as i64 == FLOOD + 4 {
                break;
            }
            p.receive(|_| false, Some(Duration::from_millis(1)));
        }
        assert_eq!(p.process().mbox.prio_len(), 1);
        let before = p.process().mbox.examined;
        let t0 = Instant::now();
        let got = p.receive(|m| m == a("urgent"), None);
        let dt = t0.elapsed();
        let examined = p.process().mbox.examined - before;
        assert_eq!(got, Some(a("urgent")));
        assert_eq!(
            examined, 1,
            "priority message must be matched without scanning the flood"
        );
        // Contrast: an ordinary message at the end requires scanning everything before it.
        let before = p.process().mbox.examined;
        let t1 = Instant::now();
        assert_eq!(p.receive(|m| m == a("sync"), None), Some(a("sync")));
        let dt_ord = t1.elapsed();
        let examined_ord = p.process().mbox.examined - before;
        assert_eq!(examined_ord, FLOOD as u64 + 3);
        eprintln!(
            "eep76: priority receive over {FLOOD} queued msgs examined {examined} msg in {:.2} us; ordinary tail receive examined {examined_ord} in {:.2} us",
            dt.as_secs_f64() * 1e6,
            dt_ord.as_secs_f64() * 1e6
        );
        // Order of the rest is intact.
        assert_eq!(format!("{}", p.receive_any(None).unwrap()), "{flood,0}");
        // Unaliased: messages dropped.
        beamrt::scheduler::unalias(p.process(), palias);
        p.send(palias, a("dropped"));
        assert_eq!(
            p.receive(|m| m == a("dropped"), Some(Duration::from_millis(20))),
            None
        );
    });
    assert_eq!(r, "normal");
}

// ------------------------------------------------------------------------------------------
// 5. OS ports
// ------------------------------------------------------------------------------------------

fn open_port(p: &mut Proc, kind: &str, path: &str, opts: &[Eterm]) -> Eterm {
    let path_t = p.binary(path.as_bytes());
    let name = p.tuple(&[a(kind), path_t]);
    let o = p.list(opts);
    p.call_bif("erlang", "open_port", &[name, o])
        .expect("open_port")
}

#[test]
fn port_cat_packet4_roundtrip() {
    // Allocates refc binaries: keep the global refc counter stable for `gc_stress`.
    let _g = heavy();
    let r = run(|p| {
        let packet = p.tuple(&[a("packet"), Eterm::small(4)]);
        let port = open_port(
            p,
            "spawn_executable",
            "/bin/cat",
            &[a("binary"), packet, a("exit_status"), a("use_stdio")],
        );
        assert!(port.is_port());
        let mut sizes = vec![0usize, 1, 5, 64, 65, 4096, 1 << 20];
        sizes.push(3 * 65536 + 17);
        for (k, n) in sizes.iter().enumerate() {
            let payload: Vec<u8> = (0..*n).map(|i| (i * 31 + k) as u8).collect();
            let b = p.binary(&payload);
            p.call_bif("erlang", "port_command", &[port, b]).unwrap();
            let m = p
                .receive(
                    |m| m.is_tuple() && m.tuple_elems()[0] == port,
                    Some(Duration::from_secs(10)),
                )
                .expect("port reply");
            let data = m.tuple_elems()[1];
            assert_eq!(data.tuple_elems()[0], a("data"));
            assert_eq!(
                beamrt::binary::to_bytes(data.tuple_elems()[1]),
                payload,
                "payload {n} bytes"
            );
            p.gc_if_needed();
        }
        // Several packets in flight at once arrive framed and in order.
        for i in 0..50 {
            let b = p.binary(format!("msg-{i}").as_bytes());
            let cmd = p.tuple(&[a("command"), b]);
            let me = p.pid();
            let msg = p.tuple(&[me, cmd]);
            p.send(port, msg);
        }
        for i in 0..50 {
            let m = p
                .receive(
                    |m| m.is_tuple() && m.tuple_elems()[0] == port,
                    Some(Duration::from_secs(10)),
                )
                .unwrap();
            assert_eq!(
                format!("{}", m.tuple_elems()[1].tuple_elems()[1]),
                format!("<<\"msg-{i}\">>")
            );
        }
        p.call_bif("erlang", "port_close", &[port]).unwrap();
        // Shell command with exit status and line mode.
        let line = p.tuple(&[a("line"), Eterm::small(80)]);
        let port2 = open_port(
            p,
            "spawn",
            "printf 'one\\ntwo\\n'; exit 3",
            &[line, a("exit_status")],
        );
        let mut got = Vec::new();
        loop {
            let m = p
                .receive(
                    |m| m.is_tuple() && m.tuple_elems()[0] == port2,
                    Some(Duration::from_secs(10)),
                )
                .unwrap();
            got.push(format!("{}", m.tuple_elems()[1]));
            if got.last().unwrap().starts_with("{exit_status") {
                break;
            }
        }
        assert_eq!(
            got,
            vec![
                "{data,{eol,\"one\"}}",
                "{data,{eol,\"two\"}}",
                "{exit_status,3}"
            ]
        );
        // Missing executable.
        let path_t = p.binary(b"/nonexistent/prog");
        let name = p.tuple(&[a("spawn_executable"), path_t]);
        let e = p
            .call_bif("erlang", "open_port", &[name, Eterm::NIL])
            .unwrap_err();
        assert_eq!(e.reason, a("enoent"));
    });
    assert_eq!(r, "normal");
}

#[test]
fn port_write_to_closed_pipe_is_epipe_not_sigpipe() {
    // Allocates refc binaries: keep the global refc counter stable for `gc_stress`.
    let _g = heavy();
    let r = run(|p| {
        // The program closes its stdin at once, then lingers: our writes hit EPIPE.
        let port = open_port(
            p,
            "spawn",
            "exec 0<&-; sleep 0.3; echo done",
            &[a("binary"), a("exit_status")],
        );
        std::thread::sleep(Duration::from_millis(50));
        let chunk = p.binary(&vec![b'x'; 256 * 1024]);
        for _ in 0..8 {
            if p.call_bif("erlang", "port_command", &[port, chunk])
                .is_err()
            {
                break;
            }
        }
        let mut got = Vec::new();
        loop {
            let m = p
                .receive(
                    |m| m.is_tuple() && m.tuple_elems()[0] == port,
                    Some(Duration::from_secs(10)),
                )
                .expect("port still reports after EPIPE");
            got.push(format!("{}", m.tuple_elems()[1]));
            if got.last().unwrap().starts_with("{exit_status") {
                break;
            }
        }
        assert_eq!(got, vec!["{data,<<\"done\\n\">>}", "{exit_status,0}"]);
    });
    assert_eq!(r, "normal");
}

// ------------------------------------------------------------------------------------------
// 6. Compiled-code ABI: hand-written machine code playing the role of beamc output
// ------------------------------------------------------------------------------------------

mod fake_compiled {
    use beamc_core::abi::{self, GcLocKind, GcRootKind, PclnEntry, StackMapEntry, StackMapRoot};
    use beamrt::exports::*;
    use beamrt::gc::{self, CodeModule};
    use beamrt::process::ProcessCtx;
    use beamrt::term::Eterm;
    use std::sync::Once;

    const X0: usize = abi::CTX_OFF_X_REGS as usize;
    const X1: usize = abi::CTX_OFF_X_REGS as usize + 8;
    /// Adapts the x-entry arguments [closure, tagged arity] to the compiled resolver ABI.
    #[unsafe(naked)]
    pub extern "C" fn resolve_fun_probe(_ctx: *mut ProcessCtx) -> u64 {
        #[cfg(target_arch = "x86_64")]
        core::arch::naked_asm!(
            "mov rsi, [rdi + {x0}]",
            "mov rdx, [rdi + {x1}]",
            "sar rdx, {small_shift}",
            "jmp {thunk}",
            x0 = const X0, x1 = const X1,
            small_shift = const abi::SMALL_SHIFT,
            thunk = sym beamrt::asm_ctx::beamrt_apply_fun_thunk,
        );
        #[cfg(target_arch = "aarch64")]
        core::arch::naked_asm!(
            "ldr x1, [x0, #{x0}]",
            "ldr x2, [x0, #{x1}]",
            "asr x2, x2, #{small_shift}",
            "b {thunk}",
            x0 = const X0, x1 = const X1,
            small_shift = const abi::SMALL_SHIFT,
            thunk = sym beamrt::asm_ctx::beamrt_apply_fun_thunk,
        );
    }

    pub static ENTERED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

    /// An x-entry that records that it ran.
    pub extern "C" fn mark_entered(_ctx: *mut ProcessCtx) -> u64 {
        ENTERED.store(true, std::sync::atomic::Ordering::SeqCst);
        Eterm::NIL.0
    }

    /// An x-entry that returns its stack pointer at its first instruction.
    #[unsafe(naked)]
    pub extern "C" fn sp_probe(_ctx: *mut ProcessCtx) -> u64 {
        #[cfg(target_arch = "x86_64")]
        core::arch::naked_asm!("mov rax, rsp", "ret");
        #[cfg(target_arch = "aarch64")]
        core::arch::naked_asm!("mov x0, sp", "ret");
    }

    #[cfg(target_arch = "x86_64")]
    pub const FRAME: u16 = 24;
    #[cfg(target_arch = "aarch64")]
    pub const FRAME: u16 = 48;

    /// The same list root is live across both allocation and suspension.
    pub extern "C" fn register_site(_ctx: *mut ProcessCtx, ret_addr: usize, fn_start: usize, yield_addr: usize) {
        static ONCE: Once = Once::new();
        ONCE.call_once(|| {
            gc::register_code_module(CodeModule {
                name: beamrt::atom::atom("fake_gc"),
                base: fn_start,
                len: yield_addr - fn_start + 1,
                stack_maps: [ret_addr, yield_addr].into_iter().map(|ret_addr| StackMapEntry {
                    pc_offset: (ret_addr - fn_start) as u32,
                    frame_size: FRAME,
                    roots: vec![StackMapRoot {
                        loc_kind: GcLocKind::StackSlot,
                        root_kind: GcRootKind::TaggedTerm,
                        reg_or_slot: 0,
                    }],
                }).collect(),
                pcln: vec![],
            })
        });
    }

    /// `build_list(Tail = x0, N = x1)`: conses N..1 onto Tail, allocating every cell with
    /// `beamrt_gc_alloc(ctx, 2)` (which only guarantees the space: the caller bumps `heap_top`,
    /// like beamc code) — the list survives GCs only through the stack-map root in its
    /// frame — and calls `beamrt_yield` when reductions run out.
    #[cfg(target_arch = "x86_64")]
    #[unsafe(naked)]
    pub extern "C" fn build_list(ctx: *mut ProcessCtx) -> u64 {
        core::arch::naked_asm!(
            "0:",
            "push rbx",
            "push r12",
            "sub rsp, 8",
            "mov r12, rdi",
            "mov rax, [rdi + {x0}]",
            "mov [rsp], rax",
            "mov rdi, r12",
            "lea rsi, [rip + 3f]",
            "lea rdx, [rip + 0b]",
            "lea rcx, [rip + 4f]",
            "call {register}",
            "mov rbx, [r12 + {x1}]",
            "sar rbx, 4",
            "2:",
            "mov rdi, r12",
            "mov esi, 2",
            "xor edx, edx",
            "call {gc_alloc}",
            "3:",
            "lea rcx, [rax + 16]",
            "mov [r12 + {htop}], rcx",
            "mov rcx, rbx",
            "shl rcx, 4",
            "or rcx, 15",
            "mov [rax], rcx",
            "mov rcx, [rsp]",
            "mov [rax + 8], rcx",
            "or rax, 1",
            "mov [rsp], rax",
            "dec qword ptr [r12 + {reds}]",
            "jg 4f",
            "mov rdi, r12",
            "call {yield_}",
            "4:",
            "dec rbx",
            "jnz 2b",
            "mov rax, [rsp]",
            "add rsp, 8",
            "pop r12",
            "pop rbx",
            "ret",
            x0 = const X0,
            x1 = const X1,
            reds = const abi::CTX_OFF_REDS_LEFT,
            htop = const abi::CTX_OFF_HEAP_TOP,
            register = sym register_site,
            gc_alloc = sym beamrt_gc_alloc,
            yield_ = sym beamrt_yield,
        )
    }

    #[cfg(target_arch = "aarch64")]
    #[unsafe(naked)]
    pub extern "C" fn build_list(ctx: *mut ProcessCtx) -> u64 {
        core::arch::naked_asm!(
            "0:",
            "sub sp, sp, #48",
            "stp x29, x30, [sp, #32]",
            "stp x19, x20, [sp, #16]",
            "mov x19, x0",
            "ldr x9, [x0, #{x0}]",
            "str x9, [sp]",
            "adr x1, 3f",
            "adr x2, 0b",
            "adr x3, 4f",
            "bl {register}",
            "ldr x20, [x19, #{x1}]",
            "asr x20, x20, #4",
            "2:",
            "mov x0, x19",
            "mov x1, #2",
            "mov x2, #0",
            "bl {gc_alloc}",
            "3:",
            "add x9, x0, #16",
            "str x9, [x19, #{htop}]",
            "lsl x9, x20, #4",
            "orr x9, x9, #15",
            "ldr x10, [sp]",
            "stp x9, x10, [x0]",
            "orr x0, x0, #1",
            "str x0, [sp]",
            "ldr x9, [x19, #{reds}]",
            "subs x9, x9, #1",
            "str x9, [x19, #{reds}]",
            "b.gt 4f",
            "mov x0, x19",
            "bl {yield_}",
            "4:",
            "subs x20, x20, #1",
            "b.ne 2b",
            "ldr x0, [sp]",
            "ldp x19, x20, [sp, #16]",
            "ldp x29, x30, [sp, #32]",
            "add sp, sp, #48",
            "ret",
            x0 = const X0,
            x1 = const X1,
            reds = const abi::CTX_OFF_REDS_LEFT,
            htop = const abi::CTX_OFF_HEAP_TOP,
            register = sym register_site,
            gc_alloc = sym beamrt_gc_alloc,
            yield_ = sym beamrt_yield,
        )
    }

    /// `catch_raise(Reason = x0, Class = x1 as small)`: raises through `beamrt_raise` (which
    /// records the exception and returns, beamc style) and returns the pending reason, as a
    /// local `try` handler reading the exception would.
    #[cfg(target_arch = "x86_64")]
    #[unsafe(naked)]
    pub extern "C" fn catch_raise(ctx: *mut ProcessCtx) -> u64 {
        core::arch::naked_asm!(
            "push rbx",
            "mov rbx, rdi",
            "mov rsi, [rdi + {x1}]",
            "sar rsi, 4",
            "mov rdx, [rdi + {x0}]",
            "call {raise}",
            "mov rax, [rbx + {reason}]",
            "pop rbx",
            "ret",
            x0 = const X0,
            x1 = const X1,
            reason = const abi::CTX_OFF_EXC_REASON,
            raise = sym beamrt_raise,
        )
    }

    #[cfg(target_arch = "aarch64")]
    #[unsafe(naked)]
    pub extern "C" fn catch_raise(ctx: *mut ProcessCtx) -> u64 {
        core::arch::naked_asm!(
            "stp x29, x30, [sp, #-32]!",
            "str x19, [sp, #16]",
            "mov x19, x0",
            "ldr x1, [x0, #{x1}]",
            "asr x1, x1, #4",
            "ldr x2, [x0, #{x0}]",
            "bl {raise}",
            "ldr x0, [x19, #{reason}]",
            "ldr x19, [sp, #16]",
            "ldp x29, x30, [sp], #32",
            "ret",
            x0 = const X0,
            x1 = const X1,
            reason = const abi::CTX_OFF_EXC_REASON,
            raise = sym beamrt_raise,
        )
    }

    /// `raise_uncaught(Reason = x0, Class = x1 as small)`: raises and propagates THE_NON_VALUE
    /// out of the process entry (uncaught: the process exits with the exception).
    #[cfg(target_arch = "x86_64")]
    #[unsafe(naked)]
    pub extern "C" fn raise_uncaught(ctx: *mut ProcessCtx) -> u64 {
        core::arch::naked_asm!(
            "sub rsp, 8",
            "nop",
            "nop",
            "mov rsi, [rdi + {x1}]",
            "sar rsi, 4",
            "mov rdx, [rdi + {x0}]",
            "call {raise}",
            "add rsp, 8",
            "mov eax, {nv}",
            "ret",
            x0 = const X0,
            x1 = const X1,
            nv = const abi::TERM_THE_NON_VALUE,
            raise = sym beamrt_raise,
        )
    }

    #[cfg(target_arch = "aarch64")]
    #[unsafe(naked)]
    pub extern "C" fn raise_uncaught(ctx: *mut ProcessCtx) -> u64 {
        core::arch::naked_asm!(
            "stp x29, x30, [sp, #-16]!",
            "nop",
            "ldr x1, [x0, #{x1}]",
            "asr x1, x1, #4",
            "ldr x2, [x0, #{x0}]",
            "bl {raise}",
            "ldp x29, x30, [sp], #16",
            "mov x0, #{nv}",
            "ret",
            x0 = const X0,
            x1 = const X1,
            nv = const abi::TERM_THE_NON_VALUE,
            raise = sym beamrt_raise,
        )
    }

    /// Pcln for `raise_uncaught`: bytes [0,4) are `outer/1` line 10, the rest is `inner/0`
    /// (line 3) inlined into `outer/1`.
    pub fn register_raise_pcln() {
        static ONCE: Once = Once::new();
        ONCE.call_once(|| {
            let m = beamrt::atom::intern("fake_mod");
            let outer = beamrt::atom::intern("outer");
            let inner = beamrt::atom::intern("inner");
            gc::register_code_module(CodeModule {
                name: Eterm::from_atom(m),
                base: raise_uncaught as *const () as usize,
                len: 64,
                stack_maps: vec![],
                pcln: vec![
                    PclnEntry {
                        pc_offset: 0,
                        mod_atom: m,
                        fun_atom: outer,
                        arity: 1,
                        line: 10,
                        inline_parent: -1,
                    },
                    PclnEntry {
                        pc_offset: 4,
                        mod_atom: m,
                        fun_atom: inner,
                        arity: 0,
                        line: 3,
                        inline_parent: 0,
                    },
                ],
            });
        });
    }

    /// A boxed-ABI "compiled" export: `const_zero() -> 42`.
    pub extern "C" fn const_zero(_ctx: *mut ProcessCtx) -> u64 {
        Eterm::small(42).0
    }

    /// A boxed-ABI "compiled" export: `add_one(X) -> X + 1`.
    pub extern "C" fn add_one(ctx: *mut ProcessCtx) -> u64 {
        unsafe { beamrt_bif_add(ctx, (*ctx).x_regs[0], Eterm::small(1).0) }
    }

    /// A boxed-ABI "compiled" export: `add_three(A, B, C) -> A + B + C`.
    pub extern "C" fn add_three(ctx: *mut ProcessCtx) -> u64 {
        unsafe {
            let ab = beamrt_bif_add(ctx, (*ctx).x_regs[0], (*ctx).x_regs[1]);
            beamrt_bif_add(ctx, ab, (*ctx).x_regs[2])
        }
    }

    /// Compiled wake target for `apply(erlang, hibernate, [M, F, [Parent, Tag]])`.
    pub extern "C" fn wake_reply(ctx: *mut ProcessCtx) -> u64 {
        unsafe {
            let parent = (*ctx).x_regs[0];
            let tag = (*ctx).x_regs[1];
            beamrt_send(ctx, parent, tag, 0);
            tag
        }
    }

    /// Closure body: `fun(X) -> X + Free end` (free variable in x1).
    pub extern "C" fn add_free(ctx: *mut ProcessCtx) -> u64 {
        unsafe { beamrt_bif_add(ctx, (*ctx).x_regs[0], (*ctx).x_regs[1]) }
    }

    /// Spawned through `erlang:spawn(fake_mod, echo, [Parent])`: a receive loop written
    /// against the `beamrt_recv_*` helpers exactly like compiled `loop_rec`/`wait` code.
    pub extern "C" fn echo(ctx: *mut ProcessCtx) -> u64 {
        unsafe {
            let parent = (*ctx).x_regs[0];
            let ping = beamrt::atom::atom("ping").0;
            beamrt_send(ctx, parent, beamrt::atom::atom("ready").0, 0);
            loop {
                let m = beamrt_recv_peek(ctx);
                if m == abi::TERM_THE_NON_VALUE {
                    if beamrt_recv_wait(ctx, Eterm::small(5000).0) != 0 {
                        return beamrt::atom::atom("timeout").0;
                    }
                    continue;
                }
                let t = Eterm(m);
                if t.is_tuple() && t.tuple_elems().len() == 2 && t.tuple_elems()[0].0 == ping {
                    let from = t.tuple_elems()[1];
                    beamrt_recv_remove(ctx);
                    beamrt_send(ctx, from.0, beamrt::atom::atom("pong").0, 0);
                    return Eterm::OK.0;
                }
                beamrt_recv_next(ctx);
            }
        }
    }

    /// RT-BLOCKING-THUNK probe (`fake_mod:recv_probe/2`, `[Parent, TimeoutMs]`): a compiled
    /// receive written against the `beamrt_recv_*` helpers. It waits with no message, so the
    /// blocking thunk suspends; when it returns, it reports to `Parent` how many times the wait
    /// returned to its call site, whether a value it holds across the call survived, the wait's
    /// return value, and what the next peek sees.
    pub extern "C" fn recv_probe(ctx: *mut ProcessCtx) -> u64 {
        unsafe {
            let parent = (*ctx).x_regs[0];
            let timeout = (*ctx).x_regs[1];
            // Held across the blocking call (callee-saved register or the caller's frame).
            let sentinel = std::hint::black_box(parent ^ 0x5eed_c0de);
            beamrt_send(ctx, parent, beamrt::atom::atom("ready").0, 0);
            let mut returns = 0i64;
            let ret = loop {
                if beamrt_recv_peek(ctx) != abi::TERM_THE_NON_VALUE {
                    break 0u64;
                }
                let r = beamrt_recv_wait(ctx, timeout);
                returns += 1;
                if r != 0 {
                    break r;
                }
            };
            let peek = beamrt_recv_peek(ctx);
            let seen = if peek == abi::TERM_THE_NON_VALUE {
                beamrt::atom::atom("none").0
            } else {
                beamrt_recv_remove(ctx)
            };
            let kept = (std::hint::black_box(sentinel) == parent ^ 0x5eed_c0de) as i64;
            // returns * 100 + kept * 10 + ret, then what the peek saw.
            let report = Eterm::small(returns * 100 + kept * 10 + ret as i64);
            beamrt_send(ctx, parent, report.0, 0);
            beamrt_send(ctx, parent, seen, 0);
            Eterm::OK.0
        }
    }
}

#[test]
fn compiled_abi_stack_map_gc_roots() {
    let r = run(|p| {
        // The tail lives only in x0 at entry; afterwards only the frame's stack slot holds it.
        let tail = p.list(&[a("tail")]);
        p.set_x(0, tail);
        p.set_x(1, Eterm::small(200_000));
        let ctx = p.process().ctx_ptr();
        let gcs0 = p.process().heap.gc_count;
        let res = Eterm(fake_compiled::build_list(ctx));
        let gcs = p.process().heap.gc_count - gcs0;
        let mut n = 1i64;
        let mut cur = res;
        while cur.is_cons() && cur.head().is_small() {
            assert_eq!(cur.head(), Eterm::small(n), "list corrupted at {n}");
            n += 1;
            cur = cur.tail();
        }
        assert_eq!(n - 1, 200_000);
        assert_eq!(format!("{cur}"), "[tail]");
        assert!(gcs >= 5, "expected several GCs, got {gcs}");
        assert!(
            p.process().context_switches > 1,
            "beamrt_yield must have run"
        );
        eprintln!(
            "compiled_abi: built 200000 cells through beamrt_gc_alloc with {gcs} GCs, {} slices",
            p.process().context_switches
        );
    });
    assert_eq!(r, "normal");
}

#[test]
fn compiled_abi_catch_raise_and_uncaught_stacktrace() {
    let r = run(|p| {
        let reason = p.tuple(&[a("my_error"), Eterm::small(7)]);
        p.set_x(0, reason);
        p.set_x(1, Eterm::small(beamc_core::abi::EXC_ERROR as i64));
        let ctx = p.process().ctx_ptr();
        let got = Eterm(fake_compiled::catch_raise(ctx));
        assert_eq!(format!("{got}"), "{my_error,7}");
        assert_eq!(p.process().ctx.exc_class, beamc_core::abi::EXC_ERROR);
        assert!(
            p.process().ctx.catch_sp.is_null(),
            "no catch frames in the beamc ABI"
        );
        p.process().ctx.exc_class = beamc_core::abi::EXC_NONE;
    });
    assert_eq!(r, "normal");
    fake_compiled::register_raise_pcln();
    let reason = OwnedTermHelper::atom("oops");
    let exit = scheduler::spawn_compiled_and_wait(
        fake_compiled::raise_uncaught as *const () as usize,
        &[reason, Eterm::small(beamc_core::abi::EXC_ERROR as i64)],
        SpawnOpts::default(),
    );
    assert_eq!(
        format!("{}", exit.term),
        "{oops,[{fake_mod,inner,0,[{line,3}]},{fake_mod,outer,1,[{line,10}]}]}"
    );
    let exit = scheduler::spawn_compiled_and_wait(
        fake_compiled::raise_uncaught as *const () as usize,
        &[a("bye"), Eterm::small(beamc_core::abi::EXC_EXIT as i64)],
        SpawnOpts::default(),
    );
    assert_eq!(format!("{}", exit.term), "bye");
}

struct OwnedTermHelper;
impl OwnedTermHelper {
    fn atom(s: &str) -> Eterm {
        a(s)
    }
}

/// An x-entry starts with `stack_limit <= sp` even when the limit is above the Rust caller's
/// stack pointer (the Rust frames before the first entry are not bounded by the initial window).
#[test]
fn compiled_entry_starts_with_stack_limit_at_or_below_its_stack_pointer() {
    use beamrt::exports::call_xentry;

    let r = run(|p| {
        let probe = fake_compiled::sp_probe as *const () as usize;
        let above = (beamrt::asm_ctx::current_sp() + 4096) & !15;
        p.process().ctx.stack_limit = above as *mut u64;
        let entry_sp = unsafe { call_xentry(p.process().ctx_ptr(), probe) } as usize;
        let limit = p.process().ctx.stack_limit as usize;
        assert!(limit <= entry_sp, "stack_limit {limit:#x} above the entry's sp {entry_sp:#x}");
        assert_eq!(limit % 16, 0);
        // A limit already at or below the entry's stack pointer stays where it is.
        let low = limit - 4096;
        p.process().ctx.stack_limit = low as *mut u64;
        unsafe { call_xentry(p.process().ctx_ptr(), probe) };
        assert_eq!(p.process().ctx.stack_limit as usize, low);
    });
    assert_eq!(r, "normal");
}

/// A process with an exit pending when the runtime is about to enter compiled code for it (a
/// Rust-native process such as the portable service calls compiled code in the middle of its
/// slice) ends with that reason and runs no compiled code, as OTP 29.1.2 ends a process
/// killed before it runs (`exit(Pid, kill)`: `killed`).
#[test]
fn compiled_entry_is_not_entered_with_an_exit_pending() {
    use beamrt::exports::call_xentry;
    use std::sync::atomic::Ordering;

    fake_compiled::ENTERED.store(false, Ordering::SeqCst);
    let r = run(|p| {
        let me = p.pid();
        scheduler::send_exit(me, me, Eterm::KILL, false);
        let entry = fake_compiled::mark_entered as *const () as usize;
        unsafe { call_xentry(p.process().ctx_ptr(), entry) };
        unreachable!("the process ended at the entry");
    });
    assert_eq!(r, "killed");
    assert!(!fake_compiled::ENTERED.load(Ordering::SeqCst), "compiled code ran");
}

#[test]
fn compiled_resolver_uses_inline_x_slots_for_local_closures() {
    use beamrt::asm_ctx::beamrt_call_xentry;
    use beamrt::exports::fun_entry;

    let r = run(|p| {
        let probe = fake_compiled::resolve_fun_probe as *const () as usize;
        let target = fake_compiled::add_free as *const () as usize;
        for nfree in [0, 1, 2, 4, 14] {
            let captures: Vec<_> = (0..nfree).map(|i| p.tuple(&[Eterm::small(i)])).collect();
            let fun = heap::make_fun(p.process(), fun_entry(target, 2, nfree as u32), &captures);
            let root = p.push_root(fun);
            p.gc(true);
            let fun = p.root(root);
            p.set_x(0, fun);
            p.set_x(1, Eterm::small(2));
            p.process().ctx.saved_pc = 0;
            let entry = unsafe { beamrt_call_xentry(p.process().ctx_ptr(), probe) };
            assert_eq!(entry as usize, target);
            assert_eq!(p.process().ctx.saved_pc, 0, "resolver must stay on the process stack");
            assert_eq!(p.x(0), fun);
            assert_eq!(p.x(1), Eterm::small(2));
            for i in 0..nfree {
                assert_eq!(p.x(i as usize + 2).tuple_elems(), &[Eterm::small(i)]);
            }
            let _ = p.pop_root();
        }
    });
    assert_eq!(r, "normal");
}

#[test]
fn compiled_resolver_falls_back_for_missing_code_and_other_fun_shapes() {
    use beamc_core::abi;
    use beamrt::asm_ctx::beamrt_call_xentry;
    use beamrt::dist::etf;
    use beamrt::exports::{fun_entry, xret_addr};
    use beamrt::nif::heap::{self as nh, Heap as NHeap};
    use beamrt::nif_bridge::from_nif;

    let r = run(|p| {
        let probe = fake_compiled::resolve_fun_probe as *const () as usize;
        let target = fake_compiled::add_free as *const () as usize;
        let resolve = |p: &mut Proc, fun: Eterm, arity: i64| {
            p.set_x(0, fun);
            p.set_x(1, Eterm::small(arity));
            let ctx = &mut p.process().ctx;
            ctx.exc_class = abi::EXC_NONE;
            ctx.saved_pc = 0;
            let entry = unsafe { beamrt_call_xentry(ctx, probe) };
            assert_ne!(ctx.saved_pc, 0, "slow path must install a stack-walk anchor");
            ctx.saved_pc = 0;
            entry as usize
        };
        let wrong = heap::make_fun(p.process(), fun_entry(target, 2, 0), &[]);
        assert_eq!(resolve(p, wrong, 1), 0);
        assert!(format!("{}", Eterm(p.process().ctx.exc_reason)).starts_with("{badarity,"));

        assert_eq!(resolve(p, a("not_a_fun"), 1), 0);
        assert_eq!(format!("{}", Eterm(p.process().ctx.exc_reason)), "{badfun,not_a_fun}");

        let overflow = [Eterm::small(7); abi::CTX_X_REG_COUNT - 1];
        let fun = heap::make_fun(p.process(), fun_entry(target, 2, overflow.len() as u32), &overflow);
        assert_eq!(resolve(p, fun, 2), target);
        assert_eq!(p.x(abi::CTX_X_REG_COUNT), Eterm::small(7));

        let external = heap::make_export(p.process(), a("erlang"), a("is_atom"), 1);
        assert_eq!(resolve(p, external, 1), xret_addr());

        let mut wire = NHeap::new();
        let remote = wire.fun(
            1,
            [0x7a; 16],
            1,
            a("missing_fun_code").0,
            nh::small(1),
            nh::small(987),
            nh::local_pid(1),
            &[nh::small(67)],
        );
        let bytes = etf::encode(remote).expect("encode a remote fun");
        let decoded = etf::decode(&bytes, &mut wire).expect("decode an unavailable remote fun");
        let fun = from_nif(decoded, p.process());
        // a remote fun of a module this image does not have: `error:undef` with OTP's frame
        // `{Fun, Args, []}` (`error_handler:undefined_lambda/3`), not `0` with no exception
        p.process().ctx.exc_class = abi::EXC_NONE;
        assert_eq!(resolve(p, fun, 1), 0);
        assert_eq!(p.process().ctx.exc_class, abi::EXC_ERROR);
        assert_eq!(format!("{}", Eterm(p.process().ctx.exc_reason)), "undef");
    });
    assert_eq!(r, "normal");
}

#[test]
fn compiled_resolver_uses_fast_mfa_cache_for_export_funs() {
    use beamc_core::abi;
    use beamrt::asm_ctx::beamrt_call_xentry;
    use beamrt::exports::{register_export, xret_addr};

    let m = a("export_fast_path_mod");
    let f0 = a("f0");
    let f1 = a("f1");
    let f2 = a("f2");
    let f3 = a("f3");
    let t0 = fake_compiled::const_zero as *const () as usize;
    let t1 = fake_compiled::add_one as *const () as usize;
    let t2 = fake_compiled::add_free as *const () as usize;
    let t3 = fake_compiled::add_three as *const () as usize;
    register_export(m, f0, 0, t0);
    register_export(m, f1, 1, t1);
    register_export(m, f2, 2, t2);
    register_export(m, f3, 3, t3);

    let r = run(move |p| {
        let probe = fake_compiled::resolve_fun_probe as *const () as usize;

        // Arity 0, 1, 2, 3 compiled exports: first call warms fast_mfa_cache;
        // second call resolves inline on the process stack (saved_pc == 0).
        for (fname, arity, expected_entry) in [(f0, 0u32, t0), (f1, 1, t1), (f2, 2, t2), (f3, 3, t3)]
        {
            let export_fun = heap::make_export(p.process(), m, fname, arity);
            let root = p.push_root(export_fun);
            p.gc(true);
            let export_fun = p.root(root);

            // Resolve export fun and invoke it as a higher-order function.
            p.set_x(0, export_fun);
            p.set_x(1, Eterm::small(arity as i64));
            p.process().ctx.exc_class = abi::EXC_NONE;
            p.process().ctx.saved_pc = 0;
            let entry2 = unsafe { beamrt_call_xentry(p.process().ctx_ptr(), probe) } as usize;
            assert_eq!(entry2, expected_entry, "export arity {arity}");

            // Higher-order invocation through the resolved entry produces exact results.
            match arity {
                0 => {
                    let res = unsafe { beamrt_call_xentry(p.process().ctx_ptr(), entry2) };
                    assert_eq!(Eterm(res), Eterm::small(42));
                }
                1 => {
                    p.set_x(0, Eterm::small(9));
                    let res = unsafe { beamrt_call_xentry(p.process().ctx_ptr(), entry2) };
                    assert_eq!(Eterm(res), Eterm::small(10));
                }
                2 => {
                    p.set_x(0, Eterm::small(17));
                    p.set_x(1, Eterm::small(25));
                    let res = unsafe { beamrt_call_xentry(p.process().ctx_ptr(), entry2) };
                    assert_eq!(Eterm(res), Eterm::small(42));
                }
                3 => {
                    p.set_x(0, Eterm::small(10));
                    p.set_x(1, Eterm::small(20));
                    p.set_x(2, Eterm::small(12));
                    let res = unsafe { beamrt_call_xentry(p.process().ctx_ptr(), entry2) };
                    assert_eq!(Eterm(res), Eterm::small(42));
                }
                _ => unreachable!(),
            }
            let _ = p.pop_root();
        }

        // Wrong arity on HDR_EXPORT must fall back to apply_fun_on_os and raise badarity.
        let exp2 = heap::make_export(p.process(), m, f2, 2);
        for wrong_arity in [0i64, 1, 3] {
            p.set_x(0, exp2);
            p.set_x(1, Eterm::small(wrong_arity));
            let ctx = &mut p.process().ctx;
            ctx.exc_class = abi::EXC_NONE;
            ctx.saved_pc = 0;
            let entry = unsafe { beamrt_call_xentry(ctx, probe) };
            assert_eq!(entry, 0, "wrong arity {wrong_arity} must fail");
            assert_ne!(ctx.saved_pc, 0, "badarity must go through slow path");
            assert!(
                format!("{}", Eterm(ctx.exc_reason)).starts_with("{badarity,"),
                "expected badarity, got {}",
                Eterm(ctx.exc_reason)
            );
        }

        // Undefined export with matching arity must fall back to apply_mfa_on_os and raise undef.
        let missing = heap::make_export(p.process(), a("no_such_export_mod"), a("missing"), 2);
        p.set_x(0, missing);
        p.set_x(1, Eterm::small(2));
        let ctx = &mut p.process().ctx;
        ctx.exc_class = abi::EXC_NONE;
        ctx.saved_pc = 0;
        let entry = unsafe { beamrt_call_xentry(ctx, probe) };
        assert_eq!(entry, 0, "undef export must fail");
        assert_ne!(ctx.saved_pc, 0, "undef must go through slow path");
        assert_eq!(format!("{}", Eterm(ctx.exc_reason)), "undef");

        // Cached BIF export (erlang:is_atom/1) returns xret_addr and executes cleanly.
        let bif_exp = heap::make_export(p.process(), a("erlang"), a("is_atom"), 1);
        for _ in 0..2 {
            p.set_x(0, bif_exp);
            p.set_x(1, Eterm::small(1));
            let ctx = &mut p.process().ctx;
            ctx.exc_class = abi::EXC_NONE;
            ctx.saved_pc = 0;
            let entry = unsafe { beamrt_call_xentry(ctx, probe) } as usize;
            assert_eq!(entry, xret_addr());
        }
    });
    assert_eq!(r, "normal");
}

#[test]
fn spawn_node_local_and_remote_family_and_local_ext_bif() {
    use beamrt::bif;
    use beamrt::exports::{fun_entry, register_export};

    let m = a("spawn_node_test_mod");
    let f = a("const_zero");
    register_export(m, f, 0, fake_compiled::const_zero as *const () as usize);

    let r = run(move |p| {
        let local_node = a("nonode@nohost");
        let remote_node = a("other@host");
        let target_fun = heap::make_fun(
            p.process(),
            fun_entry(fake_compiled::const_zero as *const () as usize, 0, 0),
            &[],
        );

        // 1. term_to_binary(Term, [local]) produces <<131, 121, _:32, _/binary>> and round-trips.
        let erl = a("erlang");
        let ttb2 = bif::lookup(erl, a("term_to_binary"), 2).expect("term_to_binary/2");
        let btt2 = bif::lookup(erl, a("binary_to_term"), 2).expect("binary_to_term/2");
        let payload = p.tuple(&[Eterm::small(1), Eterm::small(0), Eterm::small(86400)]);
        let local_opts = p.list(&[a("local")]);
        let bin = bif::call(p.process(), ttb2, &[payload, local_opts]).expect("local encode");
        let (base, off, bits) = beamrt::binary::parts(bin);
        assert_eq!(off, 0);
        assert_eq!(bits % 8, 0);
        let bytes = unsafe { core::slice::from_raw_parts(base, (bits / 8) as usize) };
        assert_eq!(bytes[0], 131);
        assert_eq!(bytes[1], 121);
        assert!(bytes.len() > 6);
        let safe_opts = p.list(&[a("safe")]);
        let decoded = bif::call(p.process(), btt2, &[bin, safe_opts]).expect("local decode");
        assert_eq!(format!("{decoded}"), "{1,0,86400}");

        // 2. spawn/2, spawn/4, spawn_link/2,4, spawn_monitor/2,4, spawn_opt/3,5 on local node.
        let sp2 = bif::lookup(erl, a("spawn"), 2).expect("spawn/2");
        let sp4 = bif::lookup(erl, a("spawn"), 4).expect("spawn/4");
        let spl2 = bif::lookup(erl, a("spawn_link"), 2).expect("spawn_link/2");
        let spl4 = bif::lookup(erl, a("spawn_link"), 4).expect("spawn_link/4");
        let spm2 = bif::lookup(erl, a("spawn_monitor"), 2).expect("spawn_monitor/2");
        let spm4 = bif::lookup(erl, a("spawn_monitor"), 4).expect("spawn_monitor/4");
        let spo3 = bif::lookup(erl, a("spawn_opt"), 3).expect("spawn_opt/3");
        let spo5 = bif::lookup(erl, a("spawn_opt"), 5).expect("spawn_opt/5");

        assert!(bif::call(p.process(), sp2, &[local_node, target_fun]).unwrap().is_local_pid());
        assert!(bif::call(p.process(), sp4, &[local_node, m, f, Eterm::NIL]).unwrap().is_local_pid());
        assert!(bif::call(p.process(), spl2, &[local_node, target_fun]).unwrap().is_local_pid());
        assert!(bif::call(p.process(), spl4, &[local_node, m, f, Eterm::NIL]).unwrap().is_local_pid());

        let mon_opt = p.list(&[a("monitor")]);
        let local_cases: [(usize, Vec<Eterm>); 4] = [
            (spm2, vec![local_node, target_fun]),
            (spm4, vec![local_node, m, f, Eterm::NIL]),
            (spo3, vec![local_node, target_fun, mon_opt]),
            (spo5, vec![local_node, m, f, Eterm::NIL, mon_opt]),
        ];
        for (idx, args) in local_cases {
            let res = bif::call(p.process(), idx, &args).unwrap();
            let &[pid, mref] = res.tuple_elems() else { panic!("expected {{Pid, Ref}}") };
            assert!(pid.is_local_pid() && mref.is_ref());
            let down = p
                .receive_any(Some(Duration::from_secs(2)))
                .expect("DOWN from local spawn_monitor/opt");
            let elems = down.tuple_elems();
            assert_eq!(elems[0], a("DOWN"));
            assert!(beamrt::term::eq_exact(elems[1], mref));
            assert_eq!(elems[3], pid);
            assert_eq!(elems[4], a("normal"));
        }

        // 3. Remote node spawn_monitor/2 & spawn_opt/5 deliver DOWN with noconnection.
        let remote_cases: [(usize, Vec<Eterm>); 2] = [
            (spm2, vec![remote_node, target_fun]),
            (spo5, vec![remote_node, m, f, Eterm::NIL, mon_opt]),
        ];
        for (idx, args) in remote_cases {
            let res = bif::call(p.process(), idx, &args).unwrap();
            let &[pid, mref] = res.tuple_elems() else { panic!("expected {{Pid, Ref}}") };
            let down = p
                .receive_any(Some(Duration::from_secs(2)))
                .expect("DOWN noconnection from remote spawn");
            let elems = down.tuple_elems();
            assert_eq!(elems[0], a("DOWN"));
            assert!(beamrt::term::eq_exact(elems[1], mref));
            assert_eq!(elems[3], pid);
            assert_eq!(elems[4], a("noconnection"));
        }

        // 4. Non-atom node raises badarg.
        assert!(bif::call(p.process(), sp2, &[Eterm::small(123), target_fun]).is_err());
    });
    assert_eq!(r, "normal");
}

#[test]
fn apply_blocking_process_info_min_heap_size_resumes_cleanly() {
    use beamc_core::abi;
    use beamrt::asm_ctx::beamrt_call_xentry;
    use beamrt::exports::beamrt_apply_mfa_legacy;

    let r = run(|p| {
        let me = p.pid();
        let peer = p.spawn_opt(
            move |q| {
                q.send(me, a("ready"));
                let _ = q.receive_any(Some(Duration::from_secs(2)));
            },
            beamrt::scheduler::SpawnOpts {
                min_heap: 1597,
                ..Default::default()
            },
        );
        assert_eq!(p.receive_any(Some(Duration::from_secs(2))), Some(a("ready")));

        // 1. erlang:apply(erlang, process_info, [Peer, min_heap_size]) — exact erl_eval path.
        let args = p.list(&[peer, a("min_heap_size")]);
        p.set_x(0, a("erlang"));
        p.set_x(1, a("process_info"));
        p.set_x(2, args);
        let ctx = p.process().ctx_ptr();
        let entry = unsafe { beamrt_apply_mfa_legacy(ctx, a("erlang").0, a("apply").0, 3) };
        assert_ne!(entry, 0, "apply(erlang, process_info, [Peer, min_heap_size]) must not undef");
        let res = unsafe { beamrt_call_xentry(ctx, entry as usize) };
        assert_eq!(p.process().ctx.exc_class, abi::EXC_NONE);
        assert_eq!(format!("{}", Eterm(res)), "{min_heap_size,1597}");

        // 2. erlang:apply(fun erlang:process_info/2, [Peer, min_heap_size]) — apply/2 path.
        let exp = heap::make_export(p.process(), a("erlang"), a("process_info"), 2);
        let args2 = p.list(&[peer, a("min_heap_size")]);
        p.set_x(0, exp);
        p.set_x(1, args2);
        let ctx = p.process().ctx_ptr();
        let entry2 = unsafe { beamrt_apply_mfa_legacy(ctx, a("erlang").0, a("apply").0, 2) };
        assert_ne!(entry2, 0, "apply(fun erlang:process_info/2, ...) must not undef");
        let res2 = unsafe { beamrt_call_xentry(ctx, entry2 as usize) };
        assert_eq!(p.process().ctx.exc_class, abi::EXC_NONE);
        assert_eq!(format!("{}", Eterm(res2)), "{min_heap_size,1597}");

        p.send(peer, a("stop"));
    });
    assert_eq!(r, "normal");
}

#[test]
fn apply_hibernate_wakes_into_target_mfa() {
    use beamrt::bif;
    use beamrt::exports::register_export;

    let hib_mod = a("hib_apply_test_mod");
    let wake_fn = a("wake_reply");
    register_export(
        hib_mod,
        wake_fn,
        2,
        fake_compiled::wake_reply as *const () as usize,
    );

    let r = run(move |p| {
        let me = p.pid();
        let tag = a("woke_from_apply_hibernate");
        let wake_args = p.list(&[me, tag]);
        let hib_args = p.list(&[hib_mod, wake_fn, wake_args]);
        let apply_args = p.list(&[a("erlang"), a("hibernate"), hib_args]);

        let sp3 = bif::lookup(a("erlang"), a("spawn"), 3).expect("spawn/3");
        let child = bif::call(
            p.process(),
            sp3,
            &[a("erlang"), a("apply"), apply_args],
        )
        .expect("spawn(erlang, apply, [erlang, hibernate, ...])");
        assert!(child.is_local_pid());

        // Give the child a moment to enter hibernation, then send a wake message.
        std::thread::sleep(Duration::from_millis(20));
        p.send(child, a("wake"));

        assert_eq!(
            p.receive_any(Some(Duration::from_secs(2))),
            Some(tag),
            "waking from apply(erlang, hibernate, ...) must execute target MFA"
        );
    });
    assert_eq!(r, "normal");
}

#[test]
fn compiled_abi_apply_funs_spawn_and_receive() {
    use beamrt::exports::*;
    beamrt::exports::register_export(
        a("fake_mod"),
        a("add_one"),
        1,
        fake_compiled::add_one as *const () as usize,
    );
    beamrt::exports::register_export(
        a("fake_mod"),
        a("echo"),
        1,
        fake_compiled::echo as *const () as usize,
    );
    let r = run(|p| {
        let ctx = p.process().ctx_ptr();
        unsafe {
            // Resolver protocol (beamc): apply M:F/A returns the export's boxed entry, which
            // the caller then calls with the arguments still in the x registers.
            p.set_x(0, Eterm::small(41));
            let code = beamrt_apply_mfa(ctx, a("fake_mod").0, a("add_one").0, 1);
            assert_eq!(code as usize, fake_compiled::add_one as *const () as usize);
            assert_eq!(Eterm(fake_compiled::add_one(ctx)), Eterm::small(42));
            // A BIF runs inside the resolver: result in x0, `beamc_xret` returned.
            let t = p.tuple(&[a("x"), a("y")]);
            p.set_x(0, Eterm::small(2));
            p.set_x(1, t);
            let code = beamrt_apply_mfa(ctx, a("erlang").0, a("element").0, 2);
            assert_eq!(code as usize, beamrt::exports::xret_addr());
            assert_eq!(p.x(0), a("y"));
            // undef.
            assert_eq!(beamrt_apply_mfa(ctx, a("nope").0, a("nope").0, 0), 0);
            assert_eq!(Eterm(p.process().ctx.exc_reason), a("undef"));
            // Closure with one free variable (`beamrt_make_fun(ctx, xentry, arity, nfree)`
            // takes the free variables from x0..).
            p.set_x(0, Eterm::small(100));
            let fun = Eterm(beamrt_make_fun(
                ctx,
                fake_compiled::add_free as *const () as u64,
                1,
                1,
            ));
            assert!(fun.is_fun());
            p.set_x(0, Eterm::small(5));
            let code = beamrt_apply_fun(ctx, fun.0, 1);
            assert_eq!(code as usize, fake_compiled::add_free as *const () as usize);
            assert_eq!(
                p.x(1),
                Eterm::small(100),
                "free variable loaded after the args"
            );
            assert_eq!(Eterm(fake_compiled::add_free(ctx)), Eterm::small(105));
            // badarity.
            assert_eq!(beamrt_apply_fun(ctx, fun.0, 2), 0);
            assert!(format!("{}", Eterm(p.process().ctx.exc_reason)).starts_with("{badarity,"));
            // External fun.
            let ext = heap::make_export(p.process(), a("fake_mod"), a("add_one"), 1);
            p.set_x(0, Eterm::small(9));
            let code = beamrt_apply_fun(ctx, ext.0, 1);
            assert_eq!(code as usize, fake_compiled::add_one as *const () as usize);
            assert_eq!(Eterm(fake_compiled::add_one(ctx)), Eterm::small(10));
            // Overflowing arithmetic through the helpers.
            let big = Eterm(beamrt_bif_mul(
                ctx,
                Eterm::small(1 << 40).0,
                Eterm::small(1 << 40).0,
            ));
            assert_eq!(format!("{big}"), "1208925819614629174706176");
            assert_eq!(
                beamrt_bif_int_div(ctx, Eterm::small(1).0, Eterm::small(0).0),
                beamc_core::abi::TERM_THE_NON_VALUE
            );
            assert_eq!(Eterm(p.process().ctx.exc_reason), a("badarith"));
            assert_eq!(
                beamrt_bif_cmp(ctx, Eterm::small(1).0, a("a").0, 0) as i64,
                -1
            );
            assert_eq!(
                beamrt_bif_cmp(ctx, Eterm::small(1).0, Eterm::small(1).0, 1),
                0
            );
            assert_ne!(beamrt_bif_cmp(ctx, Eterm::small(1).0, a("a").0, 1), 0);
            // Stack growth is O(1) and bounded.
            let lim0 = p.process().ctx.stack_limit as u64;
            let lim1 = beamrt_grow_stack(ctx, 4096);
            assert!(lim1 < lim0 && lim0 - lim1 >= 4096);
        }
        // erlang:spawn(fake_mod, echo, [self()]) runs compiled code with a blocking receive.
        let me = p.pid();
        let args = p.list(&[me]);
        let pid = p
            .call_bif("erlang", "spawn", &[a("fake_mod"), a("echo"), args])
            .unwrap();
        assert_eq!(
            p.receive_any(Some(Duration::from_secs(5))),
            Some(a("ready"))
        );
        // Noise first: the echo process must skip it (loop_rec_end) and keep waiting.
        p.send(pid, a("noise"));
        std::thread::sleep(Duration::from_millis(5));
        let ping = p.tuple(&[a("ping"), me]);
        p.send(pid, ping);
        assert_eq!(p.receive_any(Some(Duration::from_secs(5))), Some(a("pong")));
    });
    assert_eq!(r, "normal");
}

/// RT-BLOCKING-THUNK (`RowSem.recvWait`, `Resume.poll`): a compiled receive that blocks in
/// `beamrt_recv_wait` is suspended (status `waiting`), and the wait returns to its call site once:
/// `0` when a message arrives (scan again; the peek then sees it) or `1` on its timeout (the scan
/// reset, nothing to peek). A value the caller holds across the blocking call survives.
#[test]
fn compiled_abi_blocking_recv_wait_returns_to_call_site() {
    beamrt::exports::register_export(
        a("fake_mod"),
        a("recv_probe"),
        2,
        fake_compiled::recv_probe as *const () as usize,
    );
    let r = run(|p| {
        let me = p.pid();
        // Woken by a send.
        let args = p.list(&[me, Eterm::THE_NON_VALUE]);
        let pid = p
            .call_bif("erlang", "spawn", &[a("fake_mod"), a("recv_probe"), args])
            .unwrap();
        assert_eq!(p.receive_any(Some(Duration::from_secs(5))), Some(a("ready")));
        let mut waiting = false;
        for _ in 0..200 {
            let st = p.call_bif("erlang", "process_info", &[pid, a("status")]).unwrap();
            if format!("{st}") == "{status,waiting}" {
                waiting = true;
                break;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        assert!(waiting, "the blocked receive must suspend the process");
        p.send(pid, a("hello"));
        // one return to the call site, the held value kept, `0` (scan again), then the message
        assert_eq!(p.receive_any(Some(Duration::from_secs(5))), Some(Eterm::small(110)));
        assert_eq!(p.receive_any(Some(Duration::from_secs(5))), Some(a("hello")));
        // Woken by its timer.
        let args = p.list(&[me, Eterm::small(20)]);
        p.call_bif("erlang", "spawn", &[a("fake_mod"), a("recv_probe"), args]).unwrap();
        assert_eq!(p.receive_any(Some(Duration::from_secs(5))), Some(a("ready")));
        // one return to the call site, the held value kept, `1` (timed out), nothing to peek
        assert_eq!(p.receive_any(Some(Duration::from_secs(5))), Some(Eterm::small(111)));
        assert_eq!(p.receive_any(Some(Duration::from_secs(5))), Some(a("none")));
    });
    assert_eq!(r, "normal");
}

// ------------------------------------------------------------------------------------------
// 7. Links, monitors, trap_exit, exit signals
// ------------------------------------------------------------------------------------------

#[test]
fn links_monitors_and_exit_signals() {
    let r = run(|p| {
        p.trap_exit(true);
        // Linked child crashing -> {'EXIT', Child, Reason}.
        let child = p.spawn_opt(
            |q| q.exit(a("crash")),
            SpawnOpts {
                link: true,
                ..Default::default()
            },
        );
        let m = p.receive_any(Some(Duration::from_secs(5))).unwrap();
        assert_eq!(format!("{m}"), format!("{{'EXIT',{child},crash}}"));
        // Monitor -> {'DOWN', Ref, process, Pid, Reason}.
        let w = p.spawn(|q| {
            q.receive_any(None);
        });
        let mref = p.monitor(w);
        p.exit_signal(w, a("kill"));
        let m = p.receive_any(Some(Duration::from_secs(5))).unwrap();
        assert_eq!(
            format!("{m}"),
            format!("{{'DOWN',{mref},process,{w},killed}}")
        );
        // Monitor of a dead process -> noproc.
        let mref2 = p.monitor(w);
        let m = p.receive_any(Some(Duration::from_secs(5))).unwrap();
        assert_eq!(
            format!("{m}"),
            format!("{{'DOWN',{mref2},process,{w},noproc}}")
        );
        // Non-trapping linked process dies with its partner; normal exits do not propagate.
        let me = p.pid();
        let victim = p.spawn(move |q| {
            let partner = q.spawn_opt(
                |r| {
                    r.receive_any(Some(Duration::from_millis(20)));
                    r.exit(a("boom"));
                },
                SpawnOpts {
                    link: true,
                    ..Default::default()
                },
            );
            let _ = partner;
            let calm = q.spawn_opt(
                |_| {},
                SpawnOpts {
                    link: true,
                    ..Default::default()
                },
            );
            let _ = calm;
            q.send(me, a("linked"));
            q.receive_any(None); // killed by the 'boom' exit signal while waiting
        });
        let vref = p.monitor(victim);
        assert_eq!(
            p.receive(|m| m == a("linked"), Some(Duration::from_secs(5))),
            Some(a("linked"))
        );
        let m = p
            .receive(
                |m| m.is_tuple() && m.tuple_elems()[0] == a("DOWN"),
                Some(Duration::from_secs(5)),
            )
            .unwrap();
        assert_eq!(
            format!("{m}"),
            format!("{{'DOWN',{vref},process,{victim},boom}}")
        );
        // Registered names.
        assert!(p.register(a("tester_proc")));
        assert_eq!(scheduler::whereis(a("tester_proc")), Some(p.pid()));
        p.send(a("tester_proc"), Eterm::small(5));
        assert_eq!(p.receive_any(None), Some(Eterm::small(5)));
        // Only a process or a port can be registered (OTP: `badarg`); the name stays free.
        for who in [a("not_a_pid"), Eterm::small(7), Eterm::NIL] {
            assert!(
                p.call_bif("erlang", "register", &[a("tester_other"), who])
                    .is_err(),
                "register(tester_other, {who}) accepted"
            );
        }
        assert_eq!(scheduler::whereis(a("tester_other")), None);
        // A remote pid is not registrable either.
        let remote = beamrt::term::make_ext_pid(p.process(), a("remote@host"), 5, 0, 1);
        assert!(p
            .call_bif("erlang", "register", &[a("tester_other"), remote])
            .is_err());
        // An open local port is; once it has closed it is not.
        let driver = p.binary(b"tcp_inet");
        let spec = p.tuple(&[a("spawn_driver"), driver]);
        let port = p
            .call_bif("erlang", "open_port", &[spec, Eterm::NIL])
            .unwrap();
        assert_eq!(
            p.call_bif("erlang", "register", &[a("tester_port"), port])
                .unwrap(),
            Eterm::TRUE
        );
        assert_eq!(scheduler::whereis(a("tester_port")), Some(port));
        p.call_bif("erlang", "port_close", &[port]).unwrap();
        // The close has run to its end once the port's own name is gone (table removal, then
        // unregistration); only then is "refused" about the closed port, not its old name.
        let deadline = Instant::now() + Duration::from_secs(5);
        while scheduler::whereis(a("tester_port")).is_some() {
            assert!(Instant::now() < deadline, "the closed port keeps its name");
            std::thread::sleep(Duration::from_millis(10));
        }
        assert!(p
            .call_bif("erlang", "register", &[a("tester_port_closed"), port])
            .is_err());
        assert_eq!(scheduler::whereis(a("tester_port_closed")), None);
    });
    assert_eq!(r, "normal");
    assert_eq!(
        scheduler::whereis(a("tester_proc")),
        None,
        "name released at exit"
    );
}

// ------------------------------------------------------------------------------------------
// 8. Dirty schedulers, preemptible BIFs, timers
// ------------------------------------------------------------------------------------------

/// As many dirty jobs as there are normal schedulers, each holding its thread until a normal
/// process has run ten times since all of them started: were they on the normal schedulers, that
/// process could not run. No time window, which a late timer of a busy host would miss (a 1 ms
/// timer takes 2.5 to 7 ms on an idle macOS host); the deadline only ends a failing run.
#[test]
fn dirty_scheduler_does_not_block_normal_schedulers() {
    let _g = heavy();
    let r = run(|p| {
        let me = p.pid();
        let jobs = scheduler::runtime().schedulers.len();
        let held = Arc::new(AtomicUsize::new(0));
        let ticks = Arc::new(AtomicUsize::new(0));
        let hold = {
            let (held, ticks) = (held.clone(), ticks.clone());
            move || {
                held.fetch_add(1, Ordering::SeqCst);
                let deadline = Instant::now() + Duration::from_secs(30);
                while ticks.load(Ordering::SeqCst) < 10 {
                    if Instant::now() > deadline {
                        return 0;
                    }
                    std::thread::sleep(Duration::from_millis(1));
                }
                7
            }
        };
        for _ in 0..jobs {
            let hold = hold.clone();
            p.spawn(move |q| {
                let ran = q.run_dirty(false, move |_| hold());
                q.send(me, Eterm::small(ran as i64));
            });
        }
        let ticker = p.spawn(move |q| loop {
            if q.receive_any(Some(Duration::from_millis(1))).is_some() {
                return;
            }
            if held.load(Ordering::SeqCst) > jobs {
                ticks.fetch_add(1, Ordering::SeqCst);
            }
        });
        // Blocking work (I/O-like) on a dirty I/O thread, with every dirty CPU thread held.
        let stalled = "no normal process ran while dirty work blocked";
        assert_eq!(p.run_dirty(true, move |_| hold()), 7, "{stalled}");
        for _ in 0..jobs {
            assert_eq!(p.receive_any(None), Some(Eterm::small(7)), "{stalled}");
        }
        let cpu = p.run_dirty(false, |_proc| {
            (0..1_000_000u64).fold(0, |a, b| a ^ b.wrapping_mul(3))
        });
        assert_eq!(cpu, (0..1_000_000u64).fold(0, |a, b| a ^ b.wrapping_mul(3)));
        p.send(ticker, a("stop"));
    });
    assert_eq!(r, "normal");
    let rt = scheduler::runtime();
    assert!(rt.dirty_io.executed.load(Ordering::Relaxed) >= 1);
    assert!(rt.dirty_cpu.executed.load(Ordering::Relaxed) >= 1);
}

#[test]
fn long_bifs_trap_and_timers() {
    let r = run(|p| {
        // lists:reverse/2 over 300k elements must yield (trap) instead of hogging the core.
        let elems: Vec<Eterm> = (0..300_000).map(Eterm::small).collect();
        let l = p.list(&elems);
        let cs0 = p.process().context_switches;
        let rev = p.call_bif("lists", "reverse", &[l, Eterm::NIL]).unwrap();
        let traps = p.process().context_switches - cs0;
        assert!(traps >= 3, "reverse should trap, got {traps} switches");
        assert_eq!(rev.head(), Eterm::small(299_999));
        assert_eq!(
            p.call_bif("erlang", "length", &[rev]).unwrap(),
            Eterm::small(300_000)
        );
        let hi = p.list(&[Eterm::small(104), Eterm::small(105)]);
        let bin = p.call_bif("erlang", "list_to_binary", &[hi]).unwrap();
        assert_eq!(format!("{bin}"), "<<\"hi\">>");
        // send_after / cancel_timer / start_timer.
        let me = p.pid();
        let t = p
            .call_bif("erlang", "send_after", &[Eterm::small(10), me, a("tick")])
            .unwrap();
        assert!(t.is_ref());
        let t2 = p
            .call_bif(
                "erlang",
                "send_after",
                &[Eterm::small(10_000), me, a("never")],
            )
            .unwrap();
        let left = p.call_bif("erlang", "cancel_timer", &[t2]).unwrap();
        assert!(left.as_small().unwrap() > 9_000);
        assert_eq!(p.receive_any(Some(Duration::from_secs(2))), Some(a("tick")));
        let tr = p
            .call_bif("erlang", "start_timer", &[Eterm::small(5), me, a("hello")])
            .unwrap();
        let m = p.receive_any(Some(Duration::from_secs(2))).unwrap();
        assert_eq!(format!("{m}"), format!("{{timeout,{tr},hello}}"));
        assert_eq!(p.receive_any(Some(Duration::from_millis(30))), None);
        // Process dictionary and a few conversions.
        p.call_bif("erlang", "put", &[a("k"), Eterm::small(1)])
            .unwrap();
        assert_eq!(
            p.call_bif("erlang", "get", &[a("k")]).unwrap(),
            Eterm::small(1)
        );
        p.gc(true);
        assert_eq!(
            p.call_bif("erlang", "get", &[a("k")]).unwrap(),
            Eterm::small(1)
        );
        let s = p.binary(b"-123456789012345678901234567890");
        let big = p.call_bif("erlang", "binary_to_integer", &[s]).unwrap();
        assert_eq!(format!("{big}"), "-123456789012345678901234567890");
        let code = p
            .call_bif("code", "load_binary", &[a("m"), a("f"), Eterm::NIL])
            .unwrap();
        assert_eq!(format!("{code}"), "{error,dynamic_code_loading_disabled}");
    });
    assert_eq!(r, "normal");
}

#[test]
fn context_switch_cost() {
    let _g = heavy();
    let out = Arc::new(Mutex::new(0f64));
    let o2 = out.clone();
    let r = run(move |p| {
        const N: u64 = 200_000;
        let t0 = Instant::now();
        for _ in 0..N {
            p.yield_now();
        }
        *o2.lock().unwrap() = t0.elapsed().as_nanos() as f64 / N as f64;
    });
    assert_eq!(r, "normal");
    eprintln!(
        "context_switch: yield + reschedule round trip {:.0} ns",
        *out.lock().unwrap()
    );
}

// ------------------------------------------------------------------------------------------
// Scheduler hop latency (ping-pong, 100k ring), idle wake-up latency and idle CPU (Track 6D)
// ------------------------------------------------------------------------------------------

/// The process clock includes retired scheduler threads. Summing the live
/// threads in /proc can go backwards when a handoff retires a busy owner.
fn process_cpu_ns() -> Option<u64> {
    #[cfg(target_os = "linux")]
    {
        let mut ts = libc::timespec { tv_sec: 0, tv_nsec: 0 };
        // SAFETY: ts is writable for the duration of the call.
        if unsafe { libc::clock_gettime(libc::CLOCK_PROCESS_CPUTIME_ID, &mut ts) } == 0 {
            return Some(ts.tv_sec as u64 * 1_000_000_000 + ts.tv_nsec as u64);
        }
    }
    None
}

#[test]
fn scheduler_hop_latency_and_idle_cpu() {
    let _g = heavy();
    let rt = scheduler::runtime();
    // Let the runtime settle (idle schedulers park).
    std::thread::sleep(Duration::from_millis(50));

    // 1. Ping-pong between two processes: ns per one-way hop.
    const PP: usize = 200_000;
    let pp_ns = Arc::new(Mutex::new(0f64));
    let o = pp_ns.clone();
    let r = run(move |p| {
        let me = p.pid();
        let pong = p.spawn(move |q| loop {
            let m = q.receive_any(None).unwrap();
            if m == a("stop") {
                return;
            }
            q.send(me, m);
            q.gc_if_needed();
        });
        let t0 = Instant::now();
        for i in 0..PP {
            p.send(pong, Eterm::small(i as i64));
            let m = p.receive_any(None).unwrap();
            assert_eq!(m, Eterm::small(i as i64));
            p.gc_if_needed();
        }
        *o.lock().unwrap() = t0.elapsed().as_nanos() as f64 / (2 * PP) as f64;
        p.send(pong, a("stop"));
    });
    assert_eq!(r, "normal");
    let pp = *pp_ns.lock().unwrap();

    // 2. 100k-process ring, 10 laps: ns per hop.
    const N: usize = 100_000;
    const LAPS: i64 = 10;
    let ring_ns = Arc::new(Mutex::new(0f64));
    let o = ring_ns.clone();
    let r = run(move |p| {
        let mut next = p.pid();
        for _ in 0..N {
            let n = next;
            next = p.spawn(move |q| loop {
                let m = q.receive_any(None).unwrap();
                q.send(n, m);
                if m == a("stop") {
                    return;
                }
            });
        }
        let first = next;
        // Warm-up lap: every process runs once.
        p.send(first, Eterm::small(-1));
        assert_eq!(p.receive_any(None).unwrap(), Eterm::small(-1));
        let t0 = Instant::now();
        for lap in 0..LAPS {
            p.send(first, Eterm::small(lap));
            assert_eq!(p.receive_any(None).unwrap(), Eterm::small(lap));
        }
        *o.lock().unwrap() = t0.elapsed().as_nanos() as f64 / ((N + 1) as f64 * LAPS as f64);
        p.send(first, a("stop"));
        assert_eq!(p.receive_any(None).unwrap(), a("stop"));
    });
    assert_eq!(r, "normal");
    let ring = *ring_ns.lock().unwrap();
    let deadline = Instant::now() + Duration::from_secs(20);
    while rt.process_count() > 0 && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(5));
    }

    // 3. Idle wake-up: an external thread sends to a process blocked in `receive` while
    //    every scheduler is idle; latency from send to the receiver running.
    let wake = |gap: Duration, n: usize| -> (u64, u64) {
        let base = Instant::now();
        let samples = Arc::new(Mutex::new(Vec::<u64>::with_capacity(n)));
        let s2 = samples.clone();
        let (tx, rx) = std::sync::mpsc::channel();
        let rcv = scheduler::spawn_rust(
            move |p| {
                tx.send(()).unwrap();
                for _ in 0..n {
                    let m = p.receive_any(None).unwrap();
                    let now = base.elapsed().as_nanos() as u64;
                    let sent = beamrt::bignum::Int::from_term(m)
                        .and_then(|i| i.to_i64())
                        .unwrap() as u64;
                    s2.lock().unwrap().push(now - sent);
                    p.gc_if_needed();
                }
            },
            SpawnOpts::default(),
            None,
        );
        rx.recv().unwrap();
        std::thread::sleep(Duration::from_millis(5));
        for _ in 0..n {
            let ts = base.elapsed().as_nanos() as i64;
            scheduler::send_external(rcv, |f| heap::make_int(f, ts));
            let until = Instant::now() + gap;
            if gap >= Duration::from_millis(1) {
                std::thread::sleep(gap);
            } else {
                while Instant::now() < until {
                    std::hint::spin_loop();
                }
            }
        }
        let deadline = Instant::now() + Duration::from_secs(10);
        while samples.lock().unwrap().len() < n && Instant::now() < deadline {
            std::thread::sleep(Duration::from_millis(1));
        }
        let mut v = samples.lock().unwrap().clone();
        assert_eq!(v.len(), n);
        (percentile(&mut v, 0.5), percentile(&mut v, 0.99))
    };
    let (w20_p50, w20_p99) = wake(Duration::from_micros(20), 2000);
    let (w2m_p50, w2m_p99) = wake(Duration::from_millis(2), 300);

    // 4. Idle CPU once the short busy-wait window has passed.
    std::thread::sleep(Duration::from_millis(100));
    let c0 = process_cpu_ns();
    let t0 = Instant::now();
    std::thread::sleep(Duration::from_millis(500));
    let idle_cpu_pct = match (c0, process_cpu_ns()) {
        (Some(a), Some(b)) => (b - a) as f64 / t0.elapsed().as_nanos() as f64 * 100.0,
        _ => 0.0,
    };
    eprintln!(
        "sched_hops: {} schedulers; ping-pong {pp:.0} ns/hop; ring_100k {ring:.0} ns/hop; idle wake (20 us gap) p50 {:.1} us p99 {:.1} us; idle wake (2 ms gap) p50 {:.1} us p99 {:.1} us; idle CPU {idle_cpu_pct:.2}% of one core",
        rt.schedulers.len(),
        w20_p50 as f64 / 1e3,
        w20_p99 as f64 / 1e3,
        w2m_p50 as f64 / 1e3,
        w2m_p99 as f64 / 1e3,
    );
    assert!(
        idle_cpu_pct < 5.0,
        "idle schedulers burn {idle_cpu_pct:.2}% CPU"
    );
}

// ------------------------------------------------------------------------------------------
// Fan-out rounds: one coordinator, many short-lived wake-ups per round. Every request must be
// answered (a lost wake-up would stall a round past the receive timeout), and idle
// schedulers must not turn the round trips into a busy-wait herd: Go-style wake-up gating
// keeps at most one scheduler searching per backlog instead of waking one per enqueue.
// ------------------------------------------------------------------------------------------

#[test]
fn fanout_rounds_lose_no_wakeups_and_do_not_herd_spinners() {
    let _g = heavy();
    let rt = scheduler::runtime();
    const WORKERS: usize = 128;
    const ROUNDS: i64 = 1500;
    let c0 = process_cpu_ns();
    let t0 = Instant::now();
    let r = run(move |p| {
        let me = p.pid();
        let workers: Vec<E> = (0..WORKERS)
            .map(|_| {
                p.spawn(move |q| loop {
                    let m = q.receive_any(None).unwrap();
                    if m == a("stop") {
                        return;
                    }
                    let x = m.small_value();
                    let reply = q.tuple(&[a("rep"), E::small(x * 3 + 1)]);
                    q.send(me, reply);
                    q.gc_if_needed();
                })
            })
            .collect();
        let mut sum = 0i64;
        for x in 1..=ROUNDS {
            for &w in &workers {
                p.send(w, E::small(x));
            }
            for _ in 0..WORKERS {
                let m = p
                    .receive_any(Some(Duration::from_secs(10)))
                    .expect("fan-out reply lost: a runnable process was never scheduled");
                sum += m.tuple_elems()[1].small_value();
            }
            p.gc_if_needed();
        }
        assert_eq!(sum, WORKERS as i64 * (3 * ROUNDS * (ROUNDS + 1) / 2 + ROUNDS));
        for &w in &workers {
            p.send(w, a("stop"));
        }
    });
    assert_eq!(r, "normal");
    let wall = t0.elapsed();
    let busy_cores = match (c0, process_cpu_ns()) {
        (Some(a), Some(b)) => (b - a) as f64 / wall.as_nanos() as f64,
        _ => 0.0,
    };
    let n = rt.schedulers.len();
    eprintln!(
        "fanout_rounds: {n} schedulers; {WORKERS} workers x {ROUNDS} rounds in {:.0} ms; {busy_cores:.2} cores busy",
        wall.as_secs_f64() * 1e3
    );
    // One coordinator and its peers: a herd of spinners shows up as most schedulers busy.
    let limit = (n as f64 / 4.0).max(4.0);
    assert!(
        busy_cores < limit,
        "fan-out kept {busy_cores:.2} cores busy (limit {limit:.1}): idle schedulers spin as a herd"
    );
}

// ------------------------------------------------------------------------------------------
// Dirty NIFs migrate the calling process to the dirty pools (Track 6D): normal schedulers
// keep their soft real-time latency while 16 processes sit in a 20 ms dirty C NIF.
// ------------------------------------------------------------------------------------------

fn dirty_sleep_nif() {
    static ONCE: std::sync::OnceLock<()> = std::sync::OnceLock::new();
    ONCE.get_or_init(|| {
        let dir = std::path::PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("t6d_nif");
        std::fs::create_dir_all(&dir).unwrap();
        let so = dir.join("beamc_dirty_sleep.so");
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let cc = std::env::var("CC").unwrap_or_else(|_| "cc".into());
        let mut cmd = std::process::Command::new(cc);
        cmd.args(["-shared", "-fPIC", "-O2", "-Wall", "-Werror"])
            .arg("-I")
            .arg(root.join("include"))
            .arg(root.join("tests/nif_fixtures/dirty_sleep_nif.c"))
            .arg("-o")
            .arg(&so);
        if cfg!(target_os = "macos") {
            cmd.args(["-undefined", "dynamic_lookup"]);
        }
        let out = cmd.output().expect("run cc");
        assert!(
            out.status.success(),
            "cc failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        beamrt::nif::load_nif_dynamic("beamc_dirty_sleep", &so, Eterm::NIL.0)
            .expect("load dirty_sleep NIF");
    });
}

/// Calls `beamc_dirty_sleep:F(Arg)` through the beamc resolver (`beamrt_apply_mfa`), like
/// compiled code does; `Ok(x0)` or `Err(exception reason)`.
fn call_dirty_nif(p: &mut Proc, f: &str, arg: Eterm) -> Result<Eterm, Eterm> {
    let ctx = p.process().ctx_ptr();
    p.set_x(0, arg);
    let code =
        unsafe { beamrt::exports::beamrt_apply_mfa(ctx, a("beamc_dirty_sleep").0, a(f).0, 1) };
    if code == 0 {
        Err(Eterm(p.process().ctx.exc_reason))
    } else {
        assert_eq!(code as usize, beamrt::exports::xret_addr());
        Ok(p.x(0))
    }
}

#[test]
fn dirty_nif_migrates_process_and_keeps_normal_schedulers_responsive() {
    let _g = heavy();
    dirty_sleep_nif();
    let rt = scheduler::runtime();
    // Where each kind of step ran (enif_thread_type: 1 normal, 2 dirty CPU, 3 dirty I/O),
    // including a normal -> dirty CPU -> normal `enif_schedule_nif` chain and a dirty raise.
    let r = run(|p| {
        assert_eq!(
            call_dirty_nif(p, "cpu_block", Eterm::small(1)),
            Ok(Eterm::small(2))
        );
        assert_eq!(
            call_dirty_nif(p, "io_block", Eterm::small(1)),
            Ok(Eterm::small(3))
        );
        assert_eq!(
            call_dirty_nif(p, "normal_block", Eterm::small(0)),
            Ok(Eterm::small(1))
        );
        let t = call_dirty_nif(p, "chain", Eterm::small(1)).unwrap();
        assert_eq!(format!("{t}"), "{2,1}");
        let reason = p.tuple(&[a("boom"), Eterm::small(42)]);
        assert_eq!(call_dirty_nif(p, "dirty_fail", reason), Err(reason));
        assert!(p.process().nif_call.is_none());
    });
    assert_eq!(r, "normal");

    // 16 processes continuously block inside 20 ms dirty NIFs (8 CPU, 8 I/O) while a
    // high-priority process measures its wake latency on the normal schedulers.
    const BLOCKERS: usize = 16;
    const BLOCK_MS: i64 = 20;
    let stop = Arc::new(AtomicUsize::new(0));
    let calls = Arc::new(AtomicUsize::new(0));
    let in_nif = Arc::new(AtomicUsize::new(0));
    let peak = Arc::new(AtomicUsize::new(0));
    let failed = Arc::new(AtomicUsize::new(0));
    let cpu0 = rt.dirty_cpu.executed.load(Ordering::Relaxed);
    let io0 = rt.dirty_io.executed.load(Ordering::Relaxed);
    for i in 0..BLOCKERS {
        let (stop, calls, in_nif, peak) =
            (stop.clone(), calls.clone(), in_nif.clone(), peak.clone());
        let failed = failed.clone();
        scheduler::spawn_rust(
            move |p| {
                let f = if i % 2 == 0 { "cpu_block" } else { "io_block" };
                while stop.load(Ordering::Relaxed) == 0 {
                    let n = in_nif.fetch_add(1, Ordering::SeqCst) + 1;
                    peak.fetch_max(n, Ordering::SeqCst);
                    let r = call_dirty_nif(p, f, Eterm::small(BLOCK_MS));
                    in_nif.fetch_sub(1, Ordering::SeqCst);
                    let count = if r.is_ok() { &calls } else { &failed };
                    count.fetch_add(1, Ordering::Relaxed);
                }
            },
            SpawnOpts::default(),
            None,
        );
    }
    std::thread::sleep(Duration::from_millis(60));
    let base = Instant::now();
    let samples = Arc::new(Mutex::new(Vec::<u64>::with_capacity(1000)));
    let s2 = samples.clone();
    const N: usize = 1000;
    let (tx, rx) = std::sync::mpsc::channel();
    let ping = scheduler::spawn_rust(
        move |p| {
            tx.send(()).unwrap();
            for _ in 0..N {
                let m = p.receive_any(None).unwrap();
                let now = base.elapsed().as_nanos() as u64;
                let sent = beamrt::bignum::Int::from_term(m)
                    .and_then(|i| i.to_i64())
                    .unwrap() as u64;
                s2.lock().unwrap().push(now - sent);
                p.gc_if_needed();
            }
        },
        SpawnOpts {
            priority: Priority::High,
            ..Default::default()
        },
        None,
    );
    rx.recv().unwrap();
    // The host's own share: a plain thread woken in the same loop.
    let (wake, woken) = std::sync::mpsc::channel::<Instant>();
    let control = std::thread::spawn(move || {
        woken.iter().map(|sent| sent.elapsed().as_nanos() as u64).collect::<Vec<_>>()
    });
    for _ in 0..N {
        let ts = base.elapsed().as_nanos() as i64;
        scheduler::send_external(ping, |f| heap::make_int(f, ts));
        wake.send(Instant::now()).unwrap();
        let jitter = (ts as u64 / 7) % 400;
        std::thread::sleep(Duration::from_micros(600 + jitter));
    }
    let deadline = Instant::now() + Duration::from_secs(10);
    while samples.lock().unwrap().len() < N && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(1));
    }
    let elapsed = base.elapsed();
    stop.store(1, Ordering::Relaxed);
    let mut v = samples.lock().unwrap().clone();
    assert_eq!(v.len(), N, "ping process missed messages");
    let (p50, p99, p999) = (
        percentile(&mut v, 0.50),
        percentile(&mut v, 0.99),
        percentile(&mut v, 0.999),
    );
    let max = *v.iter().max().unwrap();
    drop(wake);
    let control_p99 = percentile(&mut control.join().unwrap(), 0.99);
    let ncalls = calls.load(Ordering::Relaxed);
    eprintln!(
        "dirty_softrt: {} normal schedulers, {BLOCKERS} procs in {BLOCK_MS} ms dirty NIFs (peak {} in flight, {ncalls} calls in {:.2} s, dirty cpu/io runs {}/{}); high-prio wake latency p50 {:.1} us, p99 {:.1} us, p99.9 {:.1} us, max {:.1} us; plain thread p99 {:.1} us",
        rt.schedulers.len(),
        peak.load(Ordering::SeqCst),
        elapsed.as_secs_f64(),
        rt.dirty_cpu.executed.load(Ordering::Relaxed) - cpu0,
        rt.dirty_io.executed.load(Ordering::Relaxed) - io0,
        p50 as f64 / 1e3,
        p99 as f64 / 1e3,
        p999 as f64 / 1e3,
        max as f64 / 1e3,
        control_p99 as f64 / 1e3
    );
    assert_eq!(failed.load(Ordering::Relaxed), 0, "dirty NIF calls raised");
    assert_eq!(peak.load(Ordering::SeqCst), BLOCKERS);
    // The dirty jobs ran on the scheduler's dirty pools (migration, not a blocked caller).
    assert!(rt.dirty_cpu.executed.load(Ordering::Relaxed) > cpu0);
    assert!(rt.dirty_io.executed.load(Ordering::Relaxed) > io0);
    // Never stalled behind a 20 ms dirty NIF (a blocked normal scheduler shows up as
    // multi-millisecond latencies; with every scheduler blocked the pinger never runs). The
    // bounds leave room for OS noise on loaded CI hosts; an idle 8-vCPU host measures
    // p99 ~0.15-0.4 ms. A host loaded by other programs wakes any thread late (p99 9-13 ms for
    // the plain one with two busy processes per core on macOS): that is not the runtime's stall.
    // Where that would let the bound reach the length of a dirty call, p99 cannot tell the two
    // apart, and only p50 is judged.
    let bound = (5_000_000).max(2 * control_p99);
    let decided = bound < BLOCK_MS as u64 * 1_000_000;
    if !decided {
        eprintln!("dirty_softrt: host too loaded to judge p99");
    }
    assert!(
        p50 < 1_000_000 && (p99 < bound || !decided),
        "p50 {p50} ns / p99 {p99} ns (bound {bound} ns): normal schedulers stalled by dirty NIFs"
    );
    // Let the blockers finish their last call and exit.
    std::thread::sleep(Duration::from_millis(3 * BLOCK_MS as u64));
}

// ------------------------------------------------------------------------------------------
// Track 6D: runtime library BIFs reachable from compiled code (`bif::BIFS`)
// ------------------------------------------------------------------------------------------

/// Calls `M:F(Args)` through the BIF registry; `Ok(text)` or `Err(class:reason text)`.
fn bif(p: &mut Proc, m: &str, f: &str, args: &[Eterm]) -> Result<String, String> {
    match p.call_bif(m, f, args) {
        Ok(t) => Ok(format!("{t}")),
        Err(e) => Err(format!("{}:{}", e.class_atom(), e.reason)),
    }
}

fn ok(p: &mut Proc, m: &str, f: &str, args: &[Eterm]) -> String {
    bif(p, m, f, args).unwrap_or_else(|e| panic!("{m}:{f}/{} raised {e}", args.len()))
}

fn bin(p: &mut Proc, s: &[u8]) -> Eterm {
    p.binary(s)
}

#[test]
fn append_copies_left_cells_onto_heap_and_charges_reductions() {
    let r = run(|p| {
        let one = Eterm::small(1);
        let l = p.list(&[one, Eterm::small(2), Eterm::small(3)]);
        let r = p.list(&[Eterm::small(4)]);
        assert_eq!(ok(p, "erlang", "++", &[l, r]), "[1,2,3,4]");
        // Right operand shared as the tail, improper tails allowed.
        assert_eq!(ok(p, "erlang", "++", &[l, a("x")]), "[1,2,3|x]");
        assert_eq!(ok(p, "erlang", "++", &[Eterm::NIL, a("x")]), "x");
        assert_eq!(ok(p, "erlang", "append", &[l, Eterm::NIL]), "[1,2,3]");
        // `L ++ []` is `L` itself; otherwise the left cells are fresh copies.
        let same = p.call_bif("erlang", "++", &[l, Eterm::NIL]).unwrap();
        assert_eq!(same, l);
        let joined = p.call_bif("erlang", "++", &[l, r]).unwrap();
        assert_ne!(joined, l);
        assert_eq!(joined.tail().tail().tail(), r);
        // The left operand must be a proper list.
        let improper = p.cons(one, a("x"));
        assert_eq!(
            bif(p, "erlang", "++", &[improper, r]),
            Err("error:badarg".into())
        );
        assert_eq!(bif(p, "erlang", "++", &[one, r]), Err("error:badarg".into()));

        // A long left list is charged per cell walked (soft real-time), and the result
        // survives a collection intact.
        let long: Vec<Eterm> = (0..10_000).map(Eterm::small).collect();
        let long = p.list(&long);
        let before = p.process().ctx.reds_left;
        let joined = p.call_bif("erlang", "++", &[long, r]).unwrap();
        let charged = before - p.process().ctx.reds_left;
        assert!(charged >= 10_000 / 16, "charged {charged} reductions");
        let root = p.push_root(joined);
        p.gc(true);
        let joined = p.root(root);
        let mut t = joined;
        for i in 0..10_000 {
            assert_eq!(t.head(), Eterm::small(i));
            t = t.tail();
        }
        assert_eq!(format!("{t}"), "[4]");
    });
    assert_eq!(r, "normal");
}

#[test]
fn maps_update_replaces_present_keys_and_rejects_absent_ones_without_allocating() {
    let r = run(|p| {
        let small = p.call_bif("maps", "from_list", &[Eterm::NIL]).unwrap();
        let k = a("k");
        let small = p
            .call_bif("maps", "put", &[k, Eterm::small(1), small])
            .unwrap();
        // A HAMT (more than 32 keys) as well as a flat map.
        let mut big = small;
        for i in 0..100 {
            big = p
                .call_bif("maps", "put", &[Eterm::small(i), Eterm::small(i), big])
                .unwrap();
        }
        for m in [small, big] {
            let updated = p
                .call_bif("maps", "update", &[k, Eterm::small(2), m])
                .unwrap();
            assert_eq!(ok(p, "maps", "get", &[k, updated]), "2");
            assert_eq!(
                ok(p, "maps", "get", &[k, m]),
                "1",
                "the original map is untouched"
            );
            let same = p
                .call_bif("maps", "update", &[k, Eterm::small(1), m])
                .unwrap();
            assert_eq!(same, m, "an identical value returns the same map");
            let missing = a("missing");
            let top = p.process().ctx.heap_top;
            assert_eq!(
                bif(p, "maps", "update", &[missing, Eterm::small(3), m]),
                Err("error:{badkey,missing}".into())
            );
            // Only the `{badkey, K}` tuple was allocated (3 words), not a map copy.
            let used = (p.process().ctx.heap_top as usize - top as usize) / 8;
            assert!(used <= 3, "{used} words allocated for a missing key");
        }
        assert_eq!(
            bif(p, "maps", "update", &[k, Eterm::small(1), a("nomap")]),
            Err("error:{badmap,nomap}".into())
        );
    });
    assert_eq!(r, "normal");
}
#[test]
fn bif_registry_has_no_duplicate_mfas() {
    init_bif_families();
    let mut seen = std::collections::HashSet::new();
    for b in beamrt::bif::registered() {
        assert!(
            seen.insert((b.module, b.name, b.arity)),
            "duplicate BIF {}:{}/{}",
            b.module,
            b.name,
            b.arity
        );
    }
    for (m, f, ar) in [
        ("ets", "new", 2),
        ("ets", "lookup_element", 3),
        ("persistent_term", "get", 2),
        ("atomics", "compare_exchange", 4),
        ("counters", "add", 3),
        ("erlang", "term_to_binary", 1),
        ("erlang", "binary_to_term", 2),
        ("erlang", "error", 3),
        ("erlang", "list_to_bitstring", 1),
        ("binary", "split", 3),
        ("binary", "encode_unsigned", 2),
        ("os", "putenv", 2),
        ("math", "atan2", 2),
        ("unicode", "characters_to_binary", 3),
    ] {
        assert!(
            beamrt::bif::lookup(a(m), a(f), ar).is_some(),
            "{m}:{f}/{ar} not registered"
        );
    }
    eprintln!("bif_registry: {} BIF entries", beamrt::bif::registered().len());
}

#[test]
fn bifs_ets_through_registry() {
    let r = run(|p| {
        let t = a("t6d_tab");
        let opts = p.list(&[a("named_table"), a("public"), a("set")]);
        assert_eq!(ok(p, "ets", "new", &[t, opts]), "t6d_tab");
        let opts = p.list(&[a("named_table")]);
        assert!(bif(p, "ets", "new", &[t, opts])
            .unwrap_err()
            .contains("badarg"));
        let k = bin(p, b"key");
        let o1 = p.tuple(&[k, Eterm::small(1), a("x")]);
        let o2 = p.tuple(&[a("b"), Eterm::small(10), a("y")]);
        let both = p.list(&[o1, o2]);
        assert_eq!(ok(p, "ets", "insert", &[t, both]), "true");
        assert_eq!(ok(p, "ets", "insert_new", &[t, o2]), "false");
        let k2 = bin(p, b"key");
        assert_eq!(ok(p, "ets", "lookup", &[t, k2]), "[{<<\"key\">>,1,x}]");
        assert_eq!(
            ok(p, "ets", "lookup_element", &[t, a("b"), Eterm::small(3)]),
            "y"
        );
        assert!(bif(p, "ets", "lookup_element", &[t, a("zz"), Eterm::small(3)]).is_err());
        assert_eq!(
            ok(
                p,
                "ets",
                "lookup_element",
                &[t, a("zz"), Eterm::small(3), a("dflt")]
            ),
            "dflt"
        );
        assert_eq!(ok(p, "ets", "member", &[t, a("b")]), "true");
        assert_eq!(
            ok(p, "ets", "update_counter", &[t, a("b"), Eterm::small(5)]),
            "15"
        );
        let op = p.tuple(&[
            Eterm::small(2),
            Eterm::small(-20),
            Eterm::small(0),
            Eterm::small(0),
        ]);
        assert_eq!(ok(p, "ets", "update_counter", &[t, a("b"), op]), "0");
        let dflt = p.tuple(&[a("c"), Eterm::small(100)]);
        assert_eq!(
            ok(
                p,
                "ets",
                "update_counter",
                &[t, a("c"), Eterm::small(1), dflt]
            ),
            "101"
        );
        assert_eq!(ok(p, "ets", "info", &[t, a("size")]), "3");
        assert_eq!(ok(p, "ets", "info", &[t, a("type")]), "set");
        let info = ok(p, "ets", "info", &[t]);
        assert!(
            info.contains("{named_table,true}") && info.contains("{size,3}"),
            "{info}"
        );
        assert_eq!(ok(p, "ets", "info", &[a("no_such_table")]), "undefined");
        // match / match_object / select
        let pat = p.tuple(&[a("_"), a("$1"), a("$2")]);
        let mut m = ok(p, "ets", "match", &[t, pat]);
        assert!(m.contains("[0,y]") && m.contains("[1,x]"), "{m}");
        let pat = p.tuple(&[a("b"), a("_"), a("_")]);
        assert_eq!(ok(p, "ets", "match_object", &[t, pat]), "[{b,0,y}]");
        // [{{'$1','$2','_'}, [{'>', '$2', 0}], ['$1']}]
        let head = p.tuple(&[a("$1"), a("$2"), a("_")]);
        let guard = p.tuple(&[a(">"), a("$2"), Eterm::small(0)]);
        let guards = p.list(&[guard]);
        let body = p.list(&[a("$1")]);
        let clause = p.tuple(&[head, guards, body]);
        let ms = p.list(&[clause]);
        m = ok(p, "ets", "select", &[t, ms]);
        // {c,101} has arity 2 and {b,0,y} fails the guard.
        assert_eq!(m, "[<<\"key\">>]");
        assert_eq!(ok(p, "ets", "select_count", &[t, ms]), "0");
        // first/next walk visits every key once.
        let mut keys = Vec::new();
        let mut k = p.call_bif("ets", "first", &[t]).unwrap();
        while k != a("$end_of_table") {
            keys.push(format!("{k}"));
            k = p.call_bif("ets", "next", &[t, k]).unwrap();
        }
        keys.sort();
        assert_eq!(keys, ["<<\"key\">>", "b", "c"]);
        assert_eq!(ok(p, "ets", "delete", &[t, a("c")]), "true");
        assert_eq!(ok(p, "ets", "delete_object", &[t, o1]), "true");
        assert_eq!(ok(p, "ets", "tab2list", &[t]), "[{b,0,y}]");
        assert_eq!(ok(p, "ets", "take", &[t, a("b")]), "[{b,0,y}]");
        assert_eq!(ok(p, "ets", "tab2list", &[t]), "[]");
        // Unnamed ordered_set: ordered traversal, tid handle.
        let opts = p.list(&[a("ordered_set")]);
        let tid = p.call_bif("ets", "new", &[a("anon"), opts]).unwrap();
        for i in [3, 1, 2] {
            let o = p.tuple(&[Eterm::small(i), Eterm::small(i * i)]);
            p.call_bif("ets", "insert", &[tid, o]).unwrap();
        }
        assert_eq!(ok(p, "ets", "tab2list", &[tid]), "[{1,1},{2,4},{3,9}]");
        assert_eq!(ok(p, "ets", "first", &[tid]), "1");
        assert_eq!(
            ok(p, "ets", "next", &[tid, Eterm::small(3)]),
            "'$end_of_table'"
        );
        assert_eq!(ok(p, "ets", "delete", &[tid]), "true");
        assert!(bif(p, "ets", "lookup", &[tid, Eterm::small(1)]).is_err());
        assert_eq!(ok(p, "ets", "delete", &[t]), "true");
    });
    assert_eq!(r, "normal");
}

#[test]
fn bifs_ets_ownership_and_exit_cleanup() {
    let r = run(|p| {
        let me = p.pid();
        // A protected table owned by a child: readable, not writable by others, deleted
        // when the owner exits.
        let child = p.spawn(checked(me, move |q| {
            let opts = q.list(&[a("named_table"), a("protected")]);
            q.call_bif("ets", "new", &[a("t6d_owned"), opts]).unwrap();
            let o = q.tuple(&[a("k"), Eterm::small(1)]);
            q.call_bif("ets", "insert", &[a("t6d_owned"), o]).unwrap();
            q.send(me, a("ready"));
            let _ = q.receive_any(None);
        }));
        assert_eq!(p.receive_any(None).unwrap(), a("ready"));
        assert_eq!(ok(p, "ets", "lookup", &[a("t6d_owned"), a("k")]), "[{k,1}]");
        let o = p.tuple(&[a("k"), Eterm::small(2)]);
        assert!(bif(p, "ets", "insert", &[a("t6d_owned"), o]).is_err());
        let mref = p.monitor(child);
        p.send(child, a("go"));
        let down = p.receive_any(None).unwrap();
        assert_eq!(format!("{}", down.tuple_elems()[1]), format!("{mref}"));
        assert_eq!(ok(p, "ets", "info", &[a("t6d_owned")]), "undefined");
    });
    assert_eq!(r, "normal");
}

#[test]
fn bifs_persistent_term_atomics_counters() {
    let r = run(|p| {
        let k = p.tuple(&[a("t6d"), Eterm::small(1)]);
        let v = bin(p, b"value");
        assert_eq!(ok(p, "persistent_term", "put", &[k, v]), "ok");
        let k2 = p.tuple(&[a("t6d"), Eterm::small(1)]);
        assert_eq!(ok(p, "persistent_term", "get", &[k2]), "<<\"value\">>");
        assert_eq!(
            ok(p, "persistent_term", "get", &[a("t6d_missing"), a("d")]),
            "d"
        );
        let e = bif(p, "persistent_term", "get", &[a("t6d_missing")]).unwrap_err();
        assert!(e.contains("badarg"), "{e}");
        assert!(ok(p, "persistent_term", "info", &[]).contains("count"));
        assert_eq!(ok(p, "persistent_term", "erase", &[k2]), "true");
        assert_eq!(ok(p, "persistent_term", "erase", &[k2]), "false");

        let opts = p.list(&[]);
        let at = p
            .call_bif("atomics", "new", &[Eterm::small(4), opts])
            .unwrap();
        assert!(
            format!("{at}").starts_with("#Ref"),
            "atomics ref is a reference: {at}"
        );
        assert_eq!(
            ok(
                p,
                "atomics",
                "put",
                &[at, Eterm::small(1), Eterm::small(40)]
            ),
            "ok"
        );
        assert_eq!(
            ok(
                p,
                "atomics",
                "add_get",
                &[at, Eterm::small(1), Eterm::small(2)]
            ),
            "42"
        );
        assert_eq!(
            ok(p, "atomics", "sub", &[at, Eterm::small(1), Eterm::small(2)]),
            "ok"
        );
        assert_eq!(
            ok(
                p,
                "atomics",
                "exchange",
                &[at, Eterm::small(1), Eterm::small(7)]
            ),
            "40"
        );
        let ce = &[at, Eterm::small(1), Eterm::small(7), Eterm::small(8)];
        assert_eq!(ok(p, "atomics", "compare_exchange", ce), "ok");
        assert_eq!(ok(p, "atomics", "compare_exchange", ce), "8");
        assert!(bif(p, "atomics", "get", &[at, Eterm::small(5)]).is_err());
        assert!(ok(p, "atomics", "info", &[at]).contains("size"));
        // Shared with another process (the magic ref survives copying and GC).
        let me = p.pid();
        let child = p.spawn(checked(me, move |q| {
            let at = q.receive_any(None).unwrap();
            for _ in 0..1000 {
                q.call_bif("atomics", "add", &[at, Eterm::small(2), Eterm::small(1)])
                    .unwrap();
            }
            q.gc(true);
            q.send(me, a("done"));
        }));
        p.send(child, at);
        let slot = p.push_root(at);
        p.gc(true);
        let at = p.root(slot);
        assert_eq!(p.receive_any(None).unwrap(), a("done"));
        assert_eq!(ok(p, "atomics", "get", &[at, Eterm::small(2)]), "1000");

        let opts = p.list(&[a("write_concurrency")]);
        let c = p
            .call_bif("counters", "new", &[Eterm::small(2), opts])
            .unwrap();
        assert_eq!(
            ok(p, "counters", "add", &[c, Eterm::small(1), Eterm::small(5)]),
            "ok"
        );
        assert_eq!(
            ok(p, "counters", "sub", &[c, Eterm::small(1), Eterm::small(2)]),
            "ok"
        );
        assert_eq!(ok(p, "counters", "get", &[c, Eterm::small(1)]), "3");
        assert_eq!(
            ok(
                p,
                "counters",
                "put",
                &[c, Eterm::small(2), Eterm::small(-9)]
            ),
            "ok"
        );
        assert_eq!(ok(p, "counters", "get", &[c, Eterm::small(2)]), "-9");
        assert!(bif(p, "counters", "get", &[at, Eterm::small(1)]).is_err());
    });
    assert_eq!(r, "normal");
}

#[test]
fn bifs_etf_errors_bitstrings() {
    let r = run(|p| {
        let b = bin(p, b"hi");
        let f = p.float(1.5);
        let inner = p.list(&[Eterm::small(1), Eterm::small(-70000), f]);
        let t = p.tuple(&[a("ok"), b, inner]);
        let enc = p.call_bif("erlang", "term_to_binary", &[t]).unwrap();
        // 131 = version, 104 = SMALL_TUPLE_EXT arity 3, 119 = SMALL_ATOM_UTF8_EXT "ok".
        assert!(format!("{enc}").starts_with("<<131,104,3,119,2,111,107,109,0,0,0,2,104,105,"));
        let back = ok(p, "erlang", "binary_to_term", &[enc]);
        assert_eq!(back, "{ok,<<\"hi\">>,[1,-70000,1.5]}");
        // Compressed round trip, `used`, `safe`.
        let big = p.list(&vec![a("aaaaaaaaaa"); 200]);
        let copts = p.list(&[a("compressed")]);
        let c = p
            .call_bif("erlang", "term_to_binary", &[big, copts])
            .unwrap();
        assert!(beamrt::binary::byte_size(c) < 200);
        assert_eq!(
            ok(p, "erlang", "binary_to_term", &[c])
                .matches("aaaaaaaaaa")
                .count(),
            200
        );
        let uopts = p.list(&[a("used")]);
        let enc = p.call_bif("erlang", "term_to_binary", &[a("x")]).unwrap();
        assert_eq!(ok(p, "erlang", "binary_to_term", &[enc, uopts]), "{x,4}");
        let junk = bin(p, &[131, 255]);
        assert!(bif(p, "erlang", "binary_to_term", &[junk])
            .unwrap_err()
            .contains("badarg"));
        // error/2,3
        let args = p.list(&[]);
        assert_eq!(
            bif(p, "erlang", "error", &[a("boom"), args]),
            Err("error:boom".into())
        );
        assert_eq!(
            bif(p, "erlang", "error", &[a("boom"), args, args]),
            Err("error:boom".into())
        );
        // list_to_bitstring/1 with a non-byte-aligned tail.
        let b3 = bin(p, &[0xAB]);
        let bits = beamrt::heap::make_sub_binary(p.process(), b3, 0, 4);
        let l = p.list(&[Eterm::small(1), b3, bits]);
        let r = p.call_bif("erlang", "list_to_bitstring", &[l]).unwrap();
        assert_eq!(beamrt::binary::bit_size(r), 20);
        assert_eq!(format!("{r}"), "<<1,171,10:4>>");
        assert!(bif(p, "erlang", "list_to_bitstring", &[a("x")]).is_err());
    });
    assert_eq!(r, "normal");
}

#[test]
fn binary_split_streams_parts_with_otp_trim_semantics() {
    let r = run(|p| {
        let comma = bin(p, b",");
        let g = p.list(&[a("global")]);
        let gt = p.list(&[a("global"), a("trim")]);
        let gta = p.list(&[a("global"), a("trim_all")]);
        let s = bin(p, b",,a,,");
        // Interior empty parts survive `trim`; only the trailing ones go (OTP 29 output).
        assert_eq!(
            ok(p, "binary", "split", &[s, comma, gt]),
            "[<<>>,<<>>,<<\"a\">>]"
        );
        assert_eq!(ok(p, "binary", "split", &[s, comma, gta]), "[<<\"a\">>]");
        let e = bin(p, b"");
        assert_eq!(ok(p, "binary", "split", &[e, comma, g]), "[<<>>]");
        assert_eq!(ok(p, "binary", "split", &[e, comma, gt]), "[]");
        // Matches stay inside the scope, parts cover the whole subject.
        let abcd = bin(p, b"a,b,c,d");
        let sc = p.tuple(&[Eterm::small(2), Eterm::small(3)]);
        let sco = p.tuple(&[a("scope"), sc]);
        let gs = p.list(&[a("global"), sco]);
        assert_eq!(
            ok(p, "binary", "split", &[abcd, comma, gs]),
            "[<<\"a,b\">>,<<\"c,d\">>]"
        );
        // Non-overlapping, left to right.
        let aaa = bin(p, b"aaa");
        let aa = bin(p, b"aa");
        assert_eq!(ok(p, "binary", "split", &[aaa, aa, g]), "[<<>>,<<\"a\">>]");
        assert_eq!(ok(p, "binary", "matches", &[aaa, aa]), "[{0,2}]");

        // A large split: 100k parts built straight on the heap, intact after a collection.
        let mut text = Vec::new();
        for i in 0..100_000 {
            if i > 0 {
                text.push(b' ');
            }
            text.extend_from_slice(format!("w{i}").as_bytes());
        }
        let big = bin(p, &text);
        let space = bin(p, b" ");
        let parts = p.call_bif("binary", "split", &[big, space, g]).unwrap();
        let root = p.push_root(parts);
        p.gc(true);
        let mut t = p.root(root);
        for i in 0..100_000 {
            assert_eq!(format!("{}", t.head()), format!("<<\"w{i}\">>"));
            t = t.tail();
        }
        assert!(t.is_nil());
    });
    assert_eq!(r, "normal");
}

#[test]
fn binary_split_and_part_share_large_parts_and_copy_small_ones() {
    let r = run(|p| {
        // Parts of 100 bytes (sub-binaries of the subject) and of 3 bytes (heap binaries).
        let long = vec![b'x'; 100];
        let mut text = Vec::new();
        for i in 0..4u8 {
            text.extend_from_slice(&long);
            text.push(b'\n');
            text.extend_from_slice(&[b'a' + i; 3]);
            text.push(b'\n');
        }
        let subject = bin(p, &text);
        let rc = beamrt::binary::root_rc_binary(subject).expect("a 416-byte binary is refc");
        // The same subject seen through a sub-binary 104 bytes in: offsets must compose.
        let size = 8 * text.len() as u64;
        let tail = heap::make_sub_binary(p.process(), subject, 8 * 104, size - 8 * 104);
        let roots = [p.push_root(subject), p.push_root(tail)];
        let expect = |from: usize| -> Vec<Vec<u8>> {
            text[from..]
                .split(|b| *b == b'\n')
                .map(<[u8]>::to_vec)
                .collect()
        };
        for (root, from) in [(roots[0], 0), (roots[1], 104)] {
            // Re-read the subject: the collections below move it.
            let input = p.root(root);
            let (nl, g) = (bin(p, b"\n"), p.list(&[a("global")]));
            let parts = p.call_bif("binary", "split", &[input, nl, g]).unwrap();
            let root = p.push_root(parts);
            p.gc(true);
            let mut t = p.root(root);
            for want in expect(from) {
                let part = t.head();
                assert_eq!(beamrt::binary::as_bytes(part).unwrap(), want.as_slice());
                if want.len() > 64 {
                    assert_eq!(
                        part.subtag(),
                        beamc_core::abi::HDR_SUB_BIN,
                        "large part is shared"
                    );
                    assert_eq!(beamrt::binary::root_rc_binary(part), Some(rc));
                } else {
                    assert_ne!(
                        part.subtag(),
                        beamc_core::abi::HDR_SUB_BIN,
                        "small part is copied"
                    );
                }
                t = t.tail();
            }
            assert!(t.is_nil());
        }
        // binary:part/3 of a large range shares, of a small range copies.
        let tail = p.root(roots[1]);
        let big_part = p
            .call_bif(
                "binary",
                "part",
                &[tail, Eterm::small(4), Eterm::small(200)],
            )
            .unwrap();
        assert_eq!(big_part.subtag(), beamc_core::abi::HDR_SUB_BIN);
        assert_eq!(beamrt::binary::as_bytes(big_part).unwrap(), &text[108..308]);
        let small_part = p
            .call_bif("binary", "part", &[tail, Eterm::small(5), Eterm::small(-3)])
            .unwrap();
        assert_ne!(small_part.subtag(), beamc_core::abi::HDR_SUB_BIN);
        assert_eq!(
            beamrt::binary::as_bytes(small_part).unwrap(),
            &text[106..109]
        );
    });
    assert_eq!(r, "normal");
}

#[test]
fn binary_multi_pattern_search_is_leftmost_longest() {
    let r = run(|p| {
        let g = p.list(&[a("global")]);
        // Five patterns, four distinct first bytes (the byte-table scan) and shared prefixes.
        let pats: Vec<Eterm> = [&b"ab"[..], b"abc", b"x", b"yz", b"q"]
            .iter()
            .map(|s| bin(p, s))
            .collect();
        let pats = p.list(&pats);
        let h = bin(p, b"0abcd1ab2yzy3x4q");
        assert_eq!(
            ok(p, "binary", "split", &[h, pats, g]),
            "[<<\"0\">>,<<\"d1\">>,<<\"2\">>,<<\"y3\">>,<<\"4\">>,<<>>]"
        );
        assert_eq!(
            ok(p, "binary", "matches", &[h, pats]),
            "[{1,3},{6,2},{9,2},{13,1},{15,1}]"
        );
        // Two and three distinct first bytes (memchr2 / memchr3).
        let two: Vec<Eterm> = [&b"ab"[..], b"b"].iter().map(|s| bin(p, s)).collect();
        let two = p.list(&two);
        assert_eq!(ok(p, "binary", "matches", &[h, two]), "[{1,2},{6,2}]");
        let three: Vec<Eterm> = [&b"1"[..], b"2", b"3a"].iter().map(|s| bin(p, s)).collect();
        let three = p.list(&three);
        assert_eq!(ok(p, "binary", "matches", &[h, three]), "[{5,1},{8,1}]");
        // A match must end inside the scope.
        let sc = p.tuple(&[Eterm::small(0), Eterm::small(3)]);
        let sco = p.tuple(&[a("scope"), sc]);
        let so = p.list(&[sco]);
        assert_eq!(ok(p, "binary", "match", &[h, pats, so]), "{1,2}");
    });
    assert_eq!(r, "normal");
}

#[test]
fn setelement_and_append_element_copy_without_temporaries() {
    let r = run(|p| {
        let t = p.tuple(&[Eterm::small(1), Eterm::small(2), Eterm::small(3)]);
        assert_eq!(
            ok(p, "erlang", "setelement", &[Eterm::small(2), t, a("x")]),
            "{1,x,3}"
        );
        assert_eq!(
            ok(p, "erlang", "setelement", &[Eterm::small(3), t, a("x")]),
            "{1,2,x}"
        );
        assert_eq!(format!("{t}"), "{1,2,3}", "the original tuple is untouched");
        for i in [0, 4] {
            assert_eq!(
                bif(p, "erlang", "setelement", &[Eterm::small(i), t, a("x")]),
                Err("error:badarg".into())
            );
        }
        assert_eq!(
            bif(
                p,
                "erlang",
                "setelement",
                &[Eterm::small(1), a("t"), a("x")]
            ),
            Err("error:badarg".into())
        );
        assert_eq!(ok(p, "erlang", "append_element", &[t, a("y")]), "{1,2,3,y}");
        let empty = p.tuple(&[]);
        assert_eq!(ok(p, "erlang", "append_element", &[empty, a("y")]), "{y}");
        assert_eq!(
            bif(p, "erlang", "append_element", &[a("t"), a("y")]),
            Err("error:badarg".into())
        );
    });
    assert_eq!(r, "normal");
}

#[test]
fn bifs_binary_module() {
    let r = run(|p| {
        let s = bin(p, b"a,b,,c,");
        let comma = bin(p, b",");
        assert_eq!(
            ok(p, "binary", "split", &[s, comma]),
            "[<<\"a\">>,<<\"b,,c,\">>]"
        );
        let g = p.list(&[a("global")]);
        assert_eq!(
            ok(p, "binary", "split", &[s, comma, g]),
            "[<<\"a\">>,<<\"b\">>,<<>>,<<\"c\">>,<<>>]"
        );
        let gt = p.list(&[a("global"), a("trim_all")]);
        assert_eq!(
            ok(p, "binary", "split", &[s, comma, gt]),
            "[<<\"a\">>,<<\"b\">>,<<\"c\">>]"
        );
        let gtr = p.list(&[a("global"), a("trim")]);
        assert_eq!(
            ok(p, "binary", "split", &[s, comma, gtr]),
            "[<<\"a\">>,<<\"b\">>,<<>>,<<\"c\">>]"
        );
        // Multiple patterns: leftmost, longest.
        let h = bin(p, b"xx\r\nyy\nzz");
        let crlf = bin(p, b"\r\n");
        let lf = bin(p, b"\n");
        let pats = p.list(&[lf, crlf]);
        assert_eq!(
            ok(p, "binary", "split", &[h, pats, g]),
            "[<<\"xx\">>,<<\"yy\">>,<<\"zz\">>]"
        );
        assert_eq!(ok(p, "binary", "match", &[h, pats]), "{2,2}");
        let nope = bin(p, b"q");
        assert_eq!(ok(p, "binary", "match", &[h, nope]), "nomatch");
        let sc = p.tuple(&[Eterm::small(5), Eterm::small(4)]);
        let sco = p.tuple(&[a("scope"), sc]);
        let so = p.list(&[sco]);
        assert_eq!(ok(p, "binary", "match", &[h, pats, so]), "{6,1}");
        assert_eq!(ok(p, "binary", "matches", &[h, pats]), "[{2,2},{6,1}]");
        let empty = bin(p, b"");
        assert!(bif(p, "binary", "split", &[h, empty]).is_err());
        // replace/3,4
        let x = bin(p, b"x");
        assert_eq!(
            ok(p, "binary", "replace", &[s, comma, x]),
            "<<\"axb,,c,\">>"
        );
        assert_eq!(
            ok(p, "binary", "replace", &[s, comma, x, g]),
            "<<\"axbxxcx\">>"
        );
        let br = bin(p, b"[]");
        let ins = p.tuple(&[a("insert_replaced"), Eterm::small(1)]);
        let gi = p.list(&[a("global"), ins]);
        let ab = bin(p, b"a-b");
        let dash = bin(p, b"-");
        assert_eq!(
            ok(p, "binary", "replace", &[ab, dash, br, gi]),
            "<<\"a[-]b\">>"
        );
        // part/2,3, at, first, last
        let abc = bin(p, b"abcdef");
        let pl = p.tuple(&[Eterm::small(1), Eterm::small(2)]);
        assert_eq!(ok(p, "binary", "part", &[abc, pl]), "<<\"bc\">>");
        assert_eq!(
            ok(
                p,
                "binary",
                "part",
                &[abc, Eterm::small(6), Eterm::small(-2)]
            ),
            "<<\"ef\">>"
        );
        assert!(bif(
            p,
            "binary",
            "part",
            &[abc, Eterm::small(5), Eterm::small(2)]
        )
        .is_err());
        assert_eq!(ok(p, "binary", "at", &[abc, Eterm::small(2)]), "99");
        assert!(bif(p, "binary", "at", &[abc, Eterm::small(6)]).is_err());
        assert_eq!(ok(p, "binary", "first", &[abc]), "97");
        assert_eq!(ok(p, "binary", "last", &[abc]), "102");
        assert!(bif(p, "binary", "first", &[empty]).is_err());
        // longest_common_prefix / suffix
        let b1 = bin(p, b"erlang");
        let b2 = bin(p, b"ergonomy");
        let l = p.list(&[b1, b2]);
        assert_eq!(ok(p, "binary", "longest_common_prefix", &[l]), "2");
        let b3 = bin(p, b"fang");
        let l = p.list(&[b1, b3]);
        assert_eq!(ok(p, "binary", "longest_common_suffix", &[l]), "3");
        // encode/decode_unsigned, including bignums and little endian.
        assert_eq!(
            ok(p, "binary", "encode_unsigned", &[Eterm::small(256)]),
            "<<1,0>>"
        );
        assert_eq!(
            ok(p, "binary", "encode_unsigned", &[Eterm::small(0)]),
            "<<0>>"
        );
        assert_eq!(
            ok(
                p,
                "binary",
                "encode_unsigned",
                &[Eterm::small(258), a("little")]
            ),
            "<<2,1>>"
        );
        assert!(bif(p, "binary", "encode_unsigned", &[Eterm::small(-1)]).is_err());
        let big = p
            .call_bif("erlang", "bsl", &[Eterm::small(1), Eterm::small(80)])
            .unwrap();
        let eb = p.call_bif("binary", "encode_unsigned", &[big]).unwrap();
        assert_eq!(format!("{eb}"), "<<1,0,0,0,0,0,0,0,0,0,0>>");
        assert_eq!(ok(p, "binary", "decode_unsigned", &[eb]), format!("{big}"));
        let le = bin(p, &[2, 1]);
        assert_eq!(
            ok(p, "binary", "decode_unsigned", &[le, a("little")]),
            "258"
        );
        assert_eq!(
            ok(
                p,
                "binary",
                "bin_to_list",
                &[abc, Eterm::small(1), Eterm::small(2)]
            ),
            "\"bc\""
        );
    });
    assert_eq!(r, "normal");
}

#[test]
fn bifs_os_math_unicode() {
    let r = run(|p| {
        let k = p.list(&[
            Eterm::small('T' as i64),
            Eterm::small('6' as i64),
            Eterm::small('D' as i64),
        ]);
        let v = bin(p, b"on");
        assert_eq!(ok(p, "os", "putenv", &[k, v]), "true");
        assert_eq!(ok(p, "os", "getenv", &[k]), "\"on\"");
        assert!(ok(p, "os", "getenv", &[]).contains("T6D=on"));
        assert_eq!(ok(p, "os", "unsetenv", &[k]), "true");
        assert_eq!(ok(p, "os", "getenv", &[k]), "false");
        assert_eq!(ok(p, "os", "getenv", &[k, a("dflt")]), "dflt");
        let st = p.call_bif("os", "system_time", &[]).unwrap();
        assert!(
            beamrt::bignum::Int::from_term(st)
                .unwrap()
                .to_i64()
                .unwrap()
                > 1_700_000_000_000_000_000
        );
        let ts = p.call_bif("os", "timestamp", &[]).unwrap();
        assert_eq!(ts.tuple_elems().len(), 3);

        let f = |p: &mut Proc, name: &str, args: &[Eterm]| -> f64 {
            p.call_bif("math", name, args).unwrap().float_value()
        };
        let m15 = p.float(-1.5);
        assert_eq!(f(p, "floor", &[m15]), -2.0);
        assert_eq!(f(p, "ceil", &[Eterm::small(3)]), 3.0);
        assert_eq!(f(p, "pow", &[Eterm::small(2), Eterm::small(10)]), 1024.0);
        assert!((f(p, "exp", &[Eterm::small(1)]) - std::f64::consts::E).abs() < 1e-15);
        assert_eq!(f(p, "log", &[Eterm::small(1)]), 0.0);
        assert_eq!(f(p, "log2", &[Eterm::small(1024)]), 10.0);
        assert_eq!(f(p, "log10", &[Eterm::small(1000)]), 3.0);
        assert_eq!(f(p, "sqrt", &[Eterm::small(81)]), 9.0);
        assert!((f(p, "sin", &[Eterm::small(0)])).abs() < 1e-15);
        assert_eq!(f(p, "cos", &[Eterm::small(0)]), 1.0);
        let q = p.float(std::f64::consts::FRAC_PI_4);
        assert!((f(p, "tan", &[q]) - 1.0).abs() < 1e-15);
        assert!(
            (f(p, "atan2", &[Eterm::small(1), Eterm::small(1)]) - std::f64::consts::FRAC_PI_4)
                .abs()
                < 1e-15
        );
        assert_eq!(f(p, "pi", &[]), std::f64::consts::PI);
        assert!((f(p, "erf", &[Eterm::small(1)]) - 0.842_700_792_949_714_9).abs() < 1e-14);
        assert!((f(p, "erf", &[Eterm::small(3)]) - 0.999_977_909_503_001_4).abs() < 1e-14);
        assert_eq!(
            bif(p, "math", "log", &[Eterm::small(0)]),
            Err("error:badarith".into())
        );
        assert_eq!(
            bif(p, "math", "sqrt", &[Eterm::small(-1)]),
            Err("error:badarith".into())
        );
        assert_eq!(
            bif(p, "math", "sqrt", &[a("x")]),
            Err("error:badarg".into())
        );
        let huge = p.float(1e300);
        assert_eq!(
            bif(p, "math", "pow", &[huge, Eterm::small(2)]),
            Err("error:badarith".into())
        );

        // unicode:characters_to_list/binary
        let u = bin(p, "héllo €".as_bytes());
        assert_eq!(ok(p, "unicode", "characters_to_list", &[u]), "\"héllo €\"");
        let tail = bin(p, "ö".as_bytes());
        let mixed = p.list(&[Eterm::small(0x1F600), u, tail]);
        let mb = p
            .call_bif("unicode", "characters_to_binary", &[mixed])
            .unwrap();
        assert_eq!(
            beamrt::binary::to_bytes(mb),
            "😀héllo €ö".as_bytes().to_vec()
        );
        let l1 = bin(p, &[0xE9]);
        assert_eq!(
            ok(p, "unicode", "characters_to_list", &[l1, a("latin1")]),
            "\"é\""
        );
        let lb = p
            .call_bif(
                "unicode",
                "characters_to_binary",
                &[l1, a("latin1"), a("utf8")],
            )
            .unwrap();
        assert_eq!(beamrt::binary::to_bytes(lb), vec![0xC3, 0xA9]);
        let to_l1 = p
            .call_bif(
                "unicode",
                "characters_to_binary",
                &[u, a("unicode"), a("latin1")],
            )
            .unwrap();
        assert_eq!(
            format!("{to_l1}"),
            "{error,<<104,233,108,108,111,32>>,<<226,130,172>>}"
        );
        let u16 = p.tuple(&[a("utf16"), a("little")]);
        let w = p
            .call_bif(
                "unicode",
                "characters_to_binary",
                &[tail, a("unicode"), u16],
            )
            .unwrap();
        assert_eq!(beamrt::binary::to_bytes(w), vec![0xF6, 0x00]);
        assert_eq!(ok(p, "unicode", "characters_to_list", &[w, u16]), "\"ö\"");
        // Invalid and truncated UTF-8.
        let bad = bin(p, &[b'a', 0xFF, b'b']);
        assert_eq!(
            ok(p, "unicode", "characters_to_list", &[bad]),
            "{error,\"a\",<<255,98>>}"
        );
        let trunc = bin(p, &[b'a', 0xE2, 0x82]);
        assert_eq!(
            ok(p, "unicode", "characters_to_binary", &[trunc]),
            "{incomplete,<<\"a\">>,<<226,130>>}"
        );
        assert!(bif(p, "unicode", "characters_to_list", &[a("atom")])
            .unwrap_err()
            .contains("badarg"));
    });
    assert_eq!(r, "normal");
}

#[test]
fn new_bifs_resolve_through_apply_mfa() {
    let r = run(|p| {
        let ctx = p.process().ctx_ptr();
        unsafe {
            p.set_x(0, Eterm::small(2));
            p.set_x(1, Eterm::small(8));
            let code = beamrt::exports::beamrt_apply_mfa(ctx, a("math").0, a("pow").0, 2);
            assert_eq!(code as usize, beamrt::exports::xret_addr());
            assert_eq!(p.x(0).float_value(), 256.0);
            let opts = p.list(&[]);
            p.set_x(0, a("t6d_apply"));
            p.set_x(1, opts);
            beamrt::exports::beamrt_apply_mfa(ctx, a("ets").0, a("new").0, 2);
            let tid = p.x(0);
            let o = p.tuple(&[a("k"), a("v")]);
            p.set_x(0, tid);
            p.set_x(1, o);
            beamrt::exports::beamrt_apply_mfa(ctx, a("ets").0, a("insert").0, 2);
            p.set_x(0, tid);
            p.set_x(1, a("k"));
            p.set_x(2, Eterm::small(2));
            beamrt::exports::beamrt_apply_mfa(ctx, a("ets").0, a("lookup_element").0, 3);
            assert_eq!(p.x(0), a("v"));
            // Exceptions propagate through the resolver protocol.
            p.set_x(0, Eterm::small(-1));
            let code =
                beamrt::exports::beamrt_apply_mfa(ctx, a("binary").0, a("encode_unsigned").0, 1);
            assert_eq!(code, 0);
            assert_eq!(Eterm(p.process().ctx.exc_reason), a("badarg"));
        }
    });
    assert_eq!(r, "normal");
}

/// Calls `beamc_dirty_sleep:F(Args...)` through `beamrt_apply_mfa`.
fn call_test_nif(p: &mut Proc, f: &str, args: &[Eterm]) -> Result<Eterm, Eterm> {
    let ctx = p.process().ctx_ptr();
    for (i, x) in args.iter().enumerate() {
        p.set_x(i, *x);
    }
    let code = unsafe {
        beamrt::exports::beamrt_apply_mfa(ctx, a("beamc_dirty_sleep").0, a(f).0, args.len() as u64)
    };
    if code == 0 {
        Err(Eterm(p.process().ctx.exc_reason))
    } else {
        Ok(p.x(0))
    }
}

fn exact_eq(p: &mut Proc, x: Eterm, y: Eterm) -> bool {
    p.call_bif("erlang", "=:=", &[x, y]).unwrap() == Eterm::TRUE
}

#[test]
fn resources_and_magic_refs_survive_ets_persistent_term_gc_and_owner_exit() {
    let _g = heavy();
    dirty_sleep_nif();
    let r = run(|p| {
        let me = p.pid();
        let opts = p.list(&[a("public"), a("named_table")]);
        p.call_bif("ets", "new", &[a("t6d_res"), opts]).unwrap();
        // The creator stores atomics / counters / a C resource in persistent_term and ETS,
        // sends copies to us, collects its heap and exits.
        let child = p.spawn(checked(me, move |q| {
            let none = q.list(&[]);
            let at = q
                .call_bif("atomics", "new", &[Eterm::small(2), none])
                .unwrap();
            q.call_bif("atomics", "put", &[at, Eterm::small(1), Eterm::small(5)])
                .unwrap();
            let c = q
                .call_bif("counters", "new", &[Eterm::small(1), none])
                .unwrap();
            q.call_bif("counters", "add", &[c, Eterm::small(1), Eterm::small(7)])
                .unwrap();
            let res = call_test_nif(q, "make_res", &[Eterm::small(42)]).unwrap();
            let k_at = q.tuple(&[a("t6d"), a("at")]);
            let k_res = q.tuple(&[a("t6d"), a("res")]);
            q.call_bif("persistent_term", "put", &[k_at, at]).unwrap();
            q.call_bif("persistent_term", "put", &[k_res, res]).unwrap();
            let obj = q.tuple(&[a("k"), at, c, res]);
            q.call_bif("ets", "insert", &[a("t6d_res"), obj]).unwrap();
            let msg = q.tuple(&[at, c, res]);
            q.send(me, msg);
            q.gc(true);
        }));
        let mref = p.monitor(child);
        let msg = p.receive_any(None).unwrap();
        let slot = p.push_root(msg);
        let down = p.receive_any(None).unwrap();
        assert_eq!(format!("{}", down.tuple_elems()[1]), format!("{mref}"));
        p.gc(true);
        let msg = p.root(slot);
        let [at, c, res] = [
            msg.tuple_elems()[0],
            msg.tuple_elems()[1],
            msg.tuple_elems()[2],
        ];
        let k_at = p.tuple(&[a("t6d"), a("at")]);
        let k_res = p.tuple(&[a("t6d"), a("res")]);
        let at_pt = p.call_bif("persistent_term", "get", &[k_at]).unwrap();
        let res_pt = p.call_bif("persistent_term", "get", &[k_res]).unwrap();
        let obj = p
            .call_bif("ets", "lookup", &[a("t6d_res"), a("k")])
            .unwrap()
            .head();
        let e = obj.tuple_elems();
        let (at_ets, c_ets, res_ets) = (e[1], e[2], e[3]);
        // One shared object each: identity holds across every path.
        assert!(exact_eq(p, at, at_pt) && exact_eq(p, at, at_ets));
        assert!(exact_eq(p, c, c_ets));
        assert!(exact_eq(p, res, res_pt) && exact_eq(p, res, res_ets));
        assert!(!exact_eq(p, at, c));
        assert_eq!(ok(p, "atomics", "get", &[at_pt, Eterm::small(1)]), "5");
        p.call_bif(
            "atomics",
            "add",
            &[at_ets, Eterm::small(1), Eterm::small(1)],
        )
        .unwrap();
        assert_eq!(ok(p, "atomics", "get", &[at, Eterm::small(1)]), "6");
        assert_eq!(ok(p, "counters", "get", &[c_ets, Eterm::small(1)]), "7");
        assert!(bif(p, "counters", "get", &[at, Eterm::small(1)]).is_err());
        assert!(bif(p, "atomics", "get", &[res, Eterm::small(1)]).is_err());
        assert_eq!(call_test_nif(p, "res_val", &[res_pt]), Ok(Eterm::small(42)));
        assert_eq!(
            call_test_nif(p, "res_val", &[res_ets]),
            Ok(Eterm::small(42))
        );
        assert_eq!(call_test_nif(p, "res_val", &[at]), Err(a("badarg")));
        // Drop every holder: persistent_term, the table, our heap.
        let dtors0 = call_test_nif(p, "res_dtor_count", &[]).unwrap();
        p.call_bif("persistent_term", "erase", &[k_at]).unwrap();
        p.call_bif("persistent_term", "erase", &[k_res]).unwrap();
        p.call_bif("ets", "delete", &[a("t6d_res")]).unwrap();
        p.pop_root();
        p.set_x(0, Eterm::NIL);
        p.gc(true);
        let dtors1 = call_test_nif(p, "res_dtor_count", &[]).unwrap();
        assert_eq!(
            dtors1.small_value(),
            dtors0.small_value() + 1,
            "C resource destructor ran once"
        );
    });
    assert_eq!(r, "normal");
}

#[test]
fn dirty_nif_message_survives_sender_exit_and_gc() {
    let _g = heavy();
    dirty_sleep_nif();
    beamrt::nif_bridge::install_hooks();
    let r = run(|p| {
        let parent = p.pid();
        let child = p.spawn(move |q| {
            let _ = call_dirty_nif(q, "dirty_hold", parent);
            q.receive_any(None);
        });
        let monitor = p.monitor(child);
        let binary = p.receive_any(Some(Duration::from_secs(5))).unwrap();
        assert_eq!(beamrt::binary::as_bytes(binary), Some(&[42; 4096][..]));
        let root = p.push_root(binary);
        assert!(scheduler::lookup(child.pid_id()).is_some_and(|process| {
            process.sh.state.load(Ordering::Acquire) == beamrt::process::ST_DIRTY_RUNNING
        }));

        p.exit_signal(child, a("kill"));
        assert_eq!(call_dirty_nif(p, "release_dirty", Eterm::NIL), Ok(a("ok")));
        let down = p.receive_any(Some(Duration::from_secs(5))).unwrap();
        let down = down.tuple_elems();
        assert_eq!(down[0], a("DOWN"));
        assert!(beamrt::term::eq_exact(down[1], monitor));
        assert_eq!(&down[2..], &[a("process"), child, a("killed")]);
        p.gc(true);
        assert_eq!(beamrt::binary::as_bytes(p.root(root)), Some(&[42; 4096][..]));
    });
    assert_eq!(r, "normal");
}

#[test]
fn dirty_nif_through_erlang_apply_resumes_correctly() {
    let _g = heavy();
    dirty_sleep_nif();
    let r = run(|p| {
        let ctx = p.process().ctx_ptr();
        for (f, want) in [("cpu_block", 2), ("io_block", 3)] {
            let args = p.list(&[Eterm::small(1)]);
            p.set_x(0, a("beamc_dirty_sleep"));
            p.set_x(1, a(f));
            p.set_x(2, args);
            let code =
                unsafe { beamrt::exports::beamrt_apply_mfa(ctx, a("erlang").0, a("apply").0, 3) };
            assert_eq!(code as usize, beamrt::exports::xret_addr());
            assert_eq!(p.x(0), Eterm::small(want));
            assert!(p.process().nif_call.is_none());
        }
        // Through an export fun as well.
        let fun = beamrt::heap::make_export(p.process(), a("beamc_dirty_sleep"), a("chain"), 1);
        p.set_x(0, Eterm::small(1));
        let code = unsafe { beamrt::exports::beamrt_apply_fun(ctx, fun.0, 1) };
        assert_eq!(code as usize, beamrt::exports::xret_addr());
        assert_eq!(format!("{}", p.x(0)), "{2,1}");
    });
    assert_eq!(r, "normal");
}

#[test]
fn bifs_otp_semantics_review_fixes() {
    let r = run(|p| {
        // ets:info(T, heir) reports the heir pid; lookup_element/4 with Pos 0 is badarg.
        let me = p.pid();
        let heir = p.tuple(&[a("heir"), me, a("data")]);
        let opts = p.list(&[heir]);
        let t = p.call_bif("ets", "new", &[a("t6d_heir"), opts]).unwrap();
        assert_eq!(p.call_bif("ets", "info", &[t, a("heir")]).unwrap(), me);
        let opts = p.list(&[]);
        let t2 = p.call_bif("ets", "new", &[a("t6d_noheir"), opts]).unwrap();
        assert_eq!(ok(p, "ets", "info", &[t2, a("heir")]), "none");
        assert!(bif(
            p,
            "ets",
            "lookup_element",
            &[t2, a("missing"), Eterm::small(0), a("d")]
        )
        .is_err());
        assert_eq!(
            ok(
                p,
                "ets",
                "lookup_element",
                &[t2, a("missing"), Eterm::small(1), a("d")]
            ),
            "d"
        );
        p.call_bif("ets", "delete", &[t]).unwrap();
        p.call_bif("ets", "delete", &[t2]).unwrap();
        // binary_to_term ignores trailing bytes; `used` reports how many were decoded.
        let b = bin(p, &[131, 97, 1, 0, 0]);
        assert_eq!(ok(p, "erlang", "binary_to_term", &[b]), "1");
        let used = p.list(&[a("used")]);
        assert_eq!(ok(p, "erlang", "binary_to_term", &[b, used]), "{1,3}");
        // OTP only looks at whether the bytes there are continuation bytes, not at whether
        // the character could be one.
        for bad in [[0xE0u8, 0x80], [0xED, 0xA0], [0xF0, 0x80], [0xF4, 0x90]] {
            let x = bin(p, &bad);
            let r = ok(p, "unicode", "characters_to_binary", &[x]);
            assert!(r.starts_with("{incomplete,"), "{bad:?}: {r}");
        }
        let x = bin(p, &[0xE2, b'A']);
        assert_eq!(ok(p, "unicode", "characters_to_binary", &[x]), "{error,<<>>,<<226,65>>}");
        let x = bin(p, &[0xE2, 0x82]);
        assert!(ok(p, "unicode", "characters_to_binary", &[x]).starts_with("{incomplete,"));
        // An encoding failure keeps the undecoded input in the rest.
        let tail = bin(p, &[0xFF]);
        let l = p.list(&[Eterm::small(0x100), tail]);
        let r = ok(
            p,
            "unicode",
            "characters_to_binary",
            &[l, a("unicode"), a("latin1")],
        );
        // `[[256],<<255>>]`: the display shows `[256]` as a string.
        assert_eq!(r, "{error,<<>>,[\"Ā\",<<255>>]}");
        // `re` reads its pattern the same way: a character may be split over binaries.
        let (first, second) = (bin(p, &[195]), bin(p, &[165]));
        let subject = bin(p, "xå".as_bytes());
        let options = p.list(&[a("unicode")]);
        let split = p.list(&[first, second]);
        assert_eq!(ok(p, "re", "run", &[subject, split, options]), "{match,[{1,2}]}");
        for pattern in [p.list(&[first]), p.list(&[first, Eterm::small(97)])] {
            assert_eq!(bif(p, "re", "run", &[subject, pattern, options]), Err("error:badarg".into()));
        }
        // What may come before a match is looked for in all of a long text.
        let (long, pattern) = (bin(p, &[&[b'a'; 40_000][..], b"b"].concat()), bin(p, b"(ca*)?(b)"));
        assert_eq!(ok(p, "re", "run", &[long, pattern]), "{match,[{40000,1},{-1,0},{40000,1}]}");
    });
    assert_eq!(r, "normal");
}

// ------------------------------------------------------------------------------------------
// F2 (Track 7B): lazily allocated `x_extra` overflow registers x[16..256]
// ------------------------------------------------------------------------------------------

mod f2_xextra {
    use beamc_core::abi;
    use beamrt::process::{from_ctx, ProcessCtx};
    use beamrt::term::Eterm;

    /// Sum of the small integers in `x[0..n]`; tuples `{I}` count as `I`.
    pub fn sum_x(ctx: *mut ProcessCtx, n: usize) -> u64 {
        let p = unsafe { from_ctx(ctx) };
        let mut s = 0i64;
        for i in 0..n {
            let t = p.x(i);
            s += if t.is_tuple() {
                t.tuple_elems()[0].small_value()
            } else {
                t.small_value()
            };
        }
        Eterm::small(s).0
    }

    /// `dbg_ieval`-shaped closure body: 20 user arguments + 1 free variable (x0..x20).
    pub extern "C" fn sum21(ctx: *mut ProcessCtx) -> u64 {
        sum_x(ctx, 21)
    }

    /// `l4h-sandbox sbx@sandboxes`-shaped closure body: 1 user argument + 38 free
    /// variables (x0..x38).
    pub extern "C" fn sum39(ctx: *mut ProcessCtx) -> u64 {
        sum_x(ctx, 39)
    }

    /// 30-argument export (`fake_mod:sum30/30`).
    pub extern "C" fn sum30(ctx: *mut ProcessCtx) -> u64 {
        sum_x(ctx, 30)
    }

    pub const _ASSERT: () = assert!(abi::CTX_X_MAX_ARGS == 256);
}

#[test]
fn f2_x_extra_is_lazy_and_ctx_layout_matches_abi() {
    use beamc_core::abi;
    let r = run(|p| {
        // `ctx.x_extra` is the bottom of the process stack reservation: always valid (no
        // runtime call needed by compiled code), committed by the kernel only when touched.
        let xe = p.process().ctx.x_extra;
        assert!(!xe.is_null());
        assert_eq!(xe as usize, p.process().stack_lo);
        p.set_x(15, Eterm::small(15));
        p.set_x(16, Eterm::small(16));
        p.set_x(255, Eterm::small(255));
        assert_eq!(p.x(16), Eterm::small(16));
        assert_eq!(p.x(255), Eterm::small(255));
        // Raw layout seen by compiled code: ctx.x_extra[i - 16] is x[i].
        unsafe {
            let ctx = p.process().ctx_ptr() as *const u8;
            let raw = *(ctx.add(abi::CTX_OFF_X_EXTRA as usize) as *const *const u64);
            assert_eq!(raw, xe as *const u64);
            assert_eq!(*raw, Eterm::small(16).0);
            assert_eq!(*raw.add(255 - 16), Eterm::small(255).0);
        }
        let ctx = p.process().ctx_ptr();
        let got = unsafe { beamrt::exports::beamrt_ensure_x_extra(ctx) };
        assert_eq!(got as *mut u64, xe);
        assert_eq!(std::mem::size_of::<beamrt::process::ProcessCtx>(), abi::CTX_SIZE_BYTES);
    });
    assert_eq!(r, "normal");
}

#[test]
fn f2_closure_user20_free1_dbg_ieval_shape() {
    use beamrt::exports::*;
    let r = run(|p| {
        let ctx = p.process().ctx_ptr();
        unsafe {
            p.set_x(0, Eterm::small(1000));
            let fun = Eterm(beamrt_make_fun(ctx, f2_xextra::sum21 as *const () as u64, 20, 1));
            assert!(fun.is_fun());
            for i in 0..20 {
                p.set_x(i, Eterm::small(i as i64 + 1));
            }
            let code = beamrt_apply_fun(ctx, fun.0, 20);
            assert_eq!(code as usize, f2_xextra::sum21 as *const () as usize);
            assert_eq!(p.x(20), Eterm::small(1000), "free variable lands in x20 (x_extra[4])");
            assert_eq!(Eterm(f2_xextra::sum21(ctx)), Eterm::small(210 + 1000));
            // erlang:apply(Fun, Args) with 20 args.
            let args: Vec<Eterm> = (1..=20).map(Eterm::small).collect();
            let l = p.list(&args);
            p.set_x(0, fun);
            p.set_x(1, l);
            let code = beamrt_apply_mfa(ctx, a("erlang").0, a("apply").0, 2);
            assert_eq!(code as usize, f2_xextra::sum21 as *const () as usize);
            assert_eq!(Eterm(f2_xextra::sum21(ctx)), Eterm::small(1210));
            // Wrong arity is still badarity.
            assert_eq!(beamrt_apply_fun(ctx, fun.0, 19), 0);
            assert!(format!("{}", Eterm(p.process().ctx.exc_reason)).starts_with("{badarity,"));
            p.process().ctx.exc_class = beamc_core::abi::EXC_NONE;
        }
    });
    assert_eq!(r, "normal");
}

#[test]
fn f2_closure_user1_free38_l4h_shape_survives_gc_with_x_extra_roots() {
    use beamrt::exports::*;
    let r = run(|p| {
        let ctx = p.process().ctx_ptr();
        unsafe {
            // 38 boxed free variables {I}, created in x0..x37 (x16.. in x_extra).
            for i in 0..38 {
                let t = p.tuple(&[Eterm::small(i as i64 + 1)]);
                p.set_x(i, t);
            }
            let fun = Eterm(beamrt_make_fun(ctx, f2_xextra::sum39 as *const () as u64, 1, 38));
            assert!(fun.is_fun());
            let root = p.push_root(fun);
            // Garbage + full GC: the fun (root) and its 38 captures move.
            for i in 0..20_000 {
                let _ = p.tuple(&[Eterm::small(i), Eterm::small(i)]);
            }
            p.gc(true);
            let fun = p.root(root);
            p.set_x(0, Eterm::small(5));
            let code = beamrt_apply_fun(ctx, fun.0, 1);
            assert_eq!(code as usize, f2_xextra::sum39 as *const () as usize);
            // x1..x38 hold the captured tuples; make them the only references (drop the
            // fun root) and GC with all 39 x registers live: x_extra entries are roots.
            let _ = p.pop_root();
            let before: Vec<u64> = (16..39).map(|i| p.x(i).0).collect();
            for i in 0..20_000 {
                let _ = p.tuple(&[Eterm::small(i), Eterm::small(i)]);
            }
            p.process().live_x = 39;
            p.gc(true);
            p.process().live_x = beamc_core::abi::CTX_X_REG_COUNT;
            let after: Vec<u64> = (16..39).map(|i| p.x(i).0).collect();
            assert_ne!(before, after, "overflow registers were evacuated (moved)");
            // Overwrite the freed space and check every capture is intact.
            for i in 0..20_000 {
                let _ = p.tuple(&[Eterm::small(-i), Eterm::small(-i)]);
            }
            for i in 1..39 {
                let t = p.x(i);
                assert!(t.is_tuple(), "x{i} is not a tuple after GC: {t}");
                assert_eq!(t.tuple_elems()[0], Eterm::small(i as i64), "x{i} corrupted");
            }
            assert_eq!(Eterm(f2_xextra::sum39(ctx)), Eterm::small(5 + 38 * 39 / 2));
        }
    });
    assert_eq!(r, "normal");
}

#[test]
fn f2_apply_mfa_with_30_args_and_erlang_apply_3() {
    use beamrt::exports::*;
    register_export(a("fake_mod"), a("sum30"), 30, f2_xextra::sum30 as *const () as usize);
    let r = run(|p| {
        let ctx = p.process().ctx_ptr();
        unsafe {
            for i in 0..30 {
                p.set_x(i, Eterm::small(i as i64));
            }
            let code = beamrt_apply_mfa(ctx, a("fake_mod").0, a("sum30").0, 30);
            assert_eq!(code as usize, f2_xextra::sum30 as *const () as usize);
            assert_eq!(Eterm(f2_xextra::sum30(ctx)), Eterm::small(435));
            // erlang:apply(fake_mod, sum30, [100, ..., 129]).
            let args: Vec<Eterm> = (100..130).map(Eterm::small).collect();
            let l = p.list(&args);
            p.set_x(0, a("fake_mod"));
            p.set_x(1, a("sum30"));
            p.set_x(2, l);
            let code = beamrt_apply_mfa(ctx, a("erlang").0, a("apply").0, 3);
            assert_eq!(code as usize, f2_xextra::sum30 as *const () as usize);
            assert_eq!(Eterm(f2_xextra::sum30(ctx)), Eterm::small(3435));
            // 256 arguments is beyond the register file: undef, no out-of-bounds access.
            assert_eq!(beamrt_apply_mfa(ctx, a("fake_mod").0, a("sum30").0, 256), 0);
            p.process().ctx.exc_class = beamc_core::abi::EXC_NONE;
        }
    });
    assert_eq!(r, "normal");
}

/// Track 7B: `bs_skip` of huge variable-size integer/binary segments is an O(1) position
/// bump with zero heap allocation (CLBG `knucleotide` regression: the skip used to extract
/// the segment as a bignum / sub-binary), and negative / oversized skips fail cleanly.
#[test]
fn bs_skip_large_segments_is_o1_without_heap_allocation() {
    use beamc_core::encode::serialize_prim;
    use beamc_core::ssa::{BsKind, PrimOp};
    use beamrt::prim::beamrt_prim;
    // Descriptor table in the `beamc_prim_table` layout.
    let ops = [
        PrimOp::BsStartMatch,
        PrimOp::BsSkip { kind: BsKind::Binary, unit: 8, flags: 0 },
        PrimOp::BsSkip { kind: BsKind::Integer, unit: 1, flags: 0 },
        PrimOp::BsGetTail,
    ];
    let mut entries = Vec::new();
    let mut blob = Vec::new();
    for op in &ops {
        let off = blob.len() as u32;
        let code = serialize_prim(op, &mut blob);
        entries.push((code, off, blob.len() as u32 - off));
    }
    let mut table: Vec<u8> = Vec::new();
    table.extend((ops.len() as u32).to_le_bytes());
    table.extend(0u32.to_le_bytes());
    for (c, o, l) in entries {
        for w in [c, o, l, 0] {
            table.extend(w.to_le_bytes());
        }
    }
    table.extend(blob);
    beamrt::prim::set_prim_table(Box::leak(table.into_boxed_slice()).as_ptr() as usize);
    const START: u64 = 0;
    const SKIP_BIN: u64 = 1;
    const SKIP_INT: u64 = 2;
    const TAIL: u64 = 3;

    let r = run(|p| {
        let ctx = p.process().ctx_ptr();
        let mut data = vec![7u8; 1 << 20];
        data.extend_from_slice(b"tail");
        let bin = p.binary(&data);
        unsafe {
            p.set_x(0, bin);
            assert_eq!(beamrt_prim(ctx, START, 1), 1);
            let mc = p.x(0);
            let used = |p: &mut Proc| {
                let pr = p.process();
                (pr.ctx.heap_top as usize, pr.heap.overflow.used_words(), pr.heap.frag_words)
            };
            let before = used(p);
            // <<_:Skip/binary, ...>> over 512 KiB, then <<_:N/integer, ...>> over 4 Mbit.
            p.set_x(0, mc);
            p.set_x(1, Eterm::small(512 * 1024));
            assert_eq!(beamrt_prim(ctx, SKIP_BIN, 2), 1);
            p.set_x(0, mc);
            p.set_x(1, Eterm::small((512 * 1024 - 1) * 8));
            assert_eq!(beamrt_prim(ctx, SKIP_INT, 2), 1);
            assert_eq!(used(p), before, "bs_skip must not allocate");
            // Negative and oversized sizes fail (no position change).
            p.set_x(0, mc);
            p.set_x(1, Eterm::small(-1));
            assert_eq!(beamrt_prim(ctx, SKIP_BIN, 2), 0);
            p.set_x(0, mc);
            p.set_x(1, Eterm::small(1 << 40));
            assert_eq!(beamrt_prim(ctx, SKIP_INT, 2), 0);
            p.set_x(0, mc);
            p.set_x(1, Eterm::small(6));
            assert_eq!(beamrt_prim(ctx, SKIP_BIN, 2), 0, "only 5 bytes remain");
            p.process().ctx.exc_class = beamc_core::abi::EXC_NONE;
            // 1 byte of the skipped range is left, then "tail".
            p.set_x(0, mc);
            p.set_x(1, Eterm::small(8));
            assert_eq!(beamrt_prim(ctx, SKIP_INT, 2), 1);
            p.set_x(0, mc);
            assert_eq!(beamrt_prim(ctx, TAIL, 1), 1);
            assert_eq!(format!("{}", p.x(0)), "<<\"tail\">>");
        }
    });
    assert_eq!(r, "normal");
}

// ------------------------------------------------------------------------------------------
// Track 11A: BIFs popular apps need (`bif_apps`, `packet`); expected values from OTP 29 `erl`
// ------------------------------------------------------------------------------------------

#[test]
fn t11a_bifs_registered_and_resolvable() {
    init_bif_families();
    for (m, f, ar) in [
        ("erlang", "float_to_list", 2),
        ("erlang", "float_to_binary", 2),
        ("erlang", "convert_time_unit", 3),
        ("erlang", "is_integer", 3),
        ("erlang", "md5", 1),
        ("erlang", "crc32", 2),
        ("erlang", "adler32", 2),
        ("erlang", "module_loaded", 1),
        ("maps", "from_keys", 2),
        ("binary", "referenced_byte_size", 1),
        ("erlang", "make_fun", 3),
        ("erlang", "monitor", 3),
        ("erlang", "universaltime", 0),
        ("erlang", "localtime", 0),
        ("erlang", "time_offset", 1),
        ("os", "timestamp", 0),
        ("erlang", "delete_element", 2),
        ("erlang", "insert_element", 3),
        ("erlang", "ref_to_list", 1),
        ("erlang", "pid_to_list", 1),
        ("erlang", "port_to_list", 1),
        ("erlang", "bitstring_to_list", 1),
        ("erlang", "nodes", 1),
        ("erlang", "monitor_node", 3),
        ("erlang", "fun_info", 2),
        ("erlang", "cancel_timer", 2),
        ("erlang", "term_to_iovec", 2),
        ("erlang", "decode_packet", 3),
        ("ets", "safe_fixtable", 2),
        ("init", "get_arguments", 0),
        ("erlang", "dt_spread_tag", 1),
        ("erts_internal", "mc_iterator", 1),
        ("erts_internal", "mc_refill", 1),
    ] {
        assert!(
            beamrt::bif::lookup(a(m), a(f), ar).is_some(),
            "{m}:{f}/{ar} not registered"
        );
    }
}

#[test]
fn t11a_float_to_list_binary_options() {
    let r = run(|p| {
        let f = |p: &mut Proc, x: f64| p.float(x);
        let short = p.list(&[a("short")]);
        let x = f(p, 1.5);
        assert_eq!(ok(p, "erlang", "float_to_list", &[x, short]), "\"1.5\"");
        let x = f(p, 0.1);
        assert_eq!(
            ok(p, "erlang", "float_to_binary", &[x, short]),
            "<<\"0.1\">>"
        );
        let x = f(p, 1.0e20);
        assert_eq!(ok(p, "erlang", "float_to_list", &[x, short]), "\"1.0e20\"");
        let x = f(p, -0.0);
        assert_eq!(ok(p, "erlang", "float_to_list", &[x, short]), "\"-0.0\"");
        let dec = p.tuple(&[a("decimals"), Eterm::small(2)]);
        let opts = p.list(&[dec]);
        let x = f(p, 1.5);
        assert_eq!(
            ok(p, "erlang", "float_to_binary", &[x, opts]),
            "<<\"1.50\">>"
        );
        let x = f(p, 0.125);
        assert_eq!(ok(p, "erlang", "float_to_list", &[x, opts]), "\"0.13\"");
        let dec4 = p.tuple(&[a("decimals"), Eterm::small(4)]);
        let opts = p.list(&[dec4, a("compact")]);
        let x = f(p, 1.0);
        assert_eq!(ok(p, "erlang", "float_to_list", &[x, opts]), "\"1.0\"");
        let sci = p.tuple(&[a("scientific"), Eterm::small(3)]);
        let opts = p.list(&[sci]);
        let x = f(p, 1.5);
        assert_eq!(
            ok(p, "erlang", "float_to_list", &[x, opts]),
            "\"1.500e+00\""
        );
        // Later options win; `[]` is the legacy `%.20e`.
        let opts = p.list(&[dec, a("short")]);
        assert_eq!(ok(p, "erlang", "float_to_list", &[x, opts]), "\"1.5\"");
        let nil = p.list(&[]);
        assert_eq!(
            ok(p, "erlang", "float_to_list", &[x, nil]),
            "\"1.50000000000000000000e+00\""
        );
        assert_eq!(
            ok(p, "erlang", "float_to_list", &[x]),
            "\"1.50000000000000000000e+00\""
        );
        // badarg: unknown option, improper list, too many decimals, not a float.
        let bad = p.list(&[a("foo")]);
        assert!(bif(p, "erlang", "float_to_list", &[x, bad]).is_err());
        assert!(bif(p, "erlang", "float_to_list", &[x, a("x")]).is_err());
        let d254 = p.tuple(&[a("decimals"), Eterm::small(254)]);
        let opts = p.list(&[d254]);
        assert!(bif(p, "erlang", "float_to_list", &[x, opts]).is_err());
        let opts = p.list(&[a("short")]);
        assert!(bif(p, "erlang", "float_to_list", &[Eterm::small(1), opts]).is_err());
    });
    assert_eq!(r, "normal");
}

#[test]
fn t11a_time_bifs() {
    let r = run(|p| {
        let ctu = |p: &mut Proc, t: i64, f: Eterm, u: Eterm| {
            bif(p, "erlang", "convert_time_unit", &[Eterm::small(t), f, u])
        };
        let (ms, s, ns, us) = (
            a("millisecond"),
            a("second"),
            a("nanosecond"),
            a("microsecond"),
        );
        assert_eq!(ctu(p, 1500, ms, s).unwrap(), "1");
        assert_eq!(ctu(p, -1500, ms, s).unwrap(), "-2");
        assert_eq!(ctu(p, -1, s, ms).unwrap(), "-1000");
        assert_eq!(ctu(p, -1, ms, s).unwrap(), "-1");
        assert_eq!(ctu(p, 7, Eterm::small(3), Eterm::small(2)).unwrap(), "4");
        assert_eq!(ctu(p, -7, Eterm::small(3), Eterm::small(2)).unwrap(), "-5");
        assert_eq!(ctu(p, 1, a("native"), ns).unwrap(), "1");
        assert_eq!(ctu(p, 1, a("perf_counter"), us).unwrap(), "0");
        assert_eq!(ctu(p, 1, a("seconds"), a("milli_seconds")).unwrap(), "1000");
        assert!(ctu(p, 1, Eterm::small(0), s).is_err());
        assert!(ctu(p, 1, a("foo"), s).is_err());
        let one = p.float(1.0);
        assert!(bif(p, "erlang", "convert_time_unit", &[one, s, s]).is_err());
        // Bignums: (1 bsl 70) ns in seconds.
        let big = p.call_bif("erlang", "bsl", &[Eterm::small(1), Eterm::small(70)]);
        let big = big.unwrap();
        assert_eq!(
            ok(p, "erlang", "convert_time_unit", &[big, ns, s]),
            "1180591620717"
        );
        // A small time with a bignum unit takes the arbitrary-precision path.
        let unit = p.call_bif("erlang", "bsl", &[Eterm::small(1), Eterm::small(80)]);
        let unit = unit.unwrap();
        let perf = a("perf_counter");
        assert_eq!(
            ok(
                p,
                "erlang",
                "convert_time_unit",
                &[Eterm::small(5), perf, unit]
            ),
            "6044629098073145"
        );
        assert_eq!(
            ok(
                p,
                "erlang",
                "convert_time_unit",
                &[Eterm::small(-7), unit, unit]
            ),
            "-7"
        );
        // A reading in a unit agrees with the native reading converted.
        let native = ok(p, "erlang", "monotonic_time", &[]);
        let in_ms = ok(p, "erlang", "monotonic_time", &[ms]);
        let (native, in_ms) = (
            native.parse::<i128>().unwrap(),
            in_ms.parse::<i128>().unwrap(),
        );
        assert!(in_ms >= native.div_euclid(1_000_000), "{in_ms} {native}");
        let sys_s = ok(p, "erlang", "system_time", &[s]).parse::<i64>().unwrap();
        assert!(sys_s > 1_700_000_000, "{sys_s}");
        assert!(bif(p, "erlang", "monotonic_time", &[a("foo")]).is_err());
        assert!(bif(p, "erlang", "system_time", &[Eterm::small(0)]).is_err());
        // Dates.
        let u = ok(p, "erlang", "universaltime", &[]);
        assert!(u.starts_with("{{20") && u.matches(',').count() == 5, "{u}");
        let l = ok(p, "erlang", "localtime", &[]);
        assert!(l.starts_with("{{20"), "{l}");
        let d = p.tuple(&[Eterm::small(2000), Eterm::small(2), Eterm::small(29)]);
        let t = p.tuple(&[Eterm::small(12), Eterm::small(0), Eterm::small(0)]);
        let dt = p.tuple(&[d, t]);
        let back = p
            .call_bif("erlang", "universaltime_to_localtime", &[dt])
            .unwrap();
        assert_eq!(
            ok(p, "erlang", "localtime_to_universaltime", &[back]),
            "{{2000,2,29},{12,0,0}}"
        );
        let bad = p.tuple(&[Eterm::small(2001), Eterm::small(2), Eterm::small(29)]);
        let bad = p.tuple(&[bad, t]);
        assert!(bif(p, "erlang", "universaltime_to_localtime", &[bad]).is_err());
        // time_offset: system time = monotonic time + offset.
        let off = p.call_bif("erlang", "time_offset", &[]).unwrap();
        assert!(off.is_integer());
        let off_s = p.call_bif("erlang", "time_offset", &[s]).unwrap();
        let sys = p.call_bif("erlang", "system_time", &[s]).unwrap();
        let mono = p.call_bif("erlang", "monotonic_time", &[s]).unwrap();
        let diff = sys.as_small().unwrap() - mono.as_small().unwrap() - off_s.as_small().unwrap();
        assert!(diff.abs() <= 1, "{sys} - {mono} - {off_s}");
        let ts = ok(p, "os", "timestamp", &[]);
        assert!(ts.starts_with("{1"), "{ts}");
    });
    assert_eq!(r, "normal");
}

#[test]
fn t11a_term_bifs() {
    let r = run(|p| {
        // is_integer/3 (OTP 29 guard BIF).
        let i3 = |p: &mut Proc, x: Eterm, lo: Eterm, hi: Eterm| {
            bif(p, "erlang", "is_integer", &[x, lo, hi])
        };
        let (one, ten) = (Eterm::small(1), Eterm::small(10));
        assert_eq!(i3(p, Eterm::small(5), one, ten).unwrap(), "true");
        assert_eq!(i3(p, Eterm::small(11), one, ten).unwrap(), "false");
        assert_eq!(i3(p, a("a"), one, ten).unwrap(), "false");
        let big = p
            .call_bif("erlang", "bsl", &[one, Eterm::small(70)])
            .unwrap();
        let big2 = p
            .call_bif("erlang", "bsl", &[one, Eterm::small(80)])
            .unwrap();
        assert_eq!(i3(p, big, Eterm::small(0), big2).unwrap(), "true");
        assert_eq!(i3(p, big2, Eterm::small(0), big).unwrap(), "false");
        assert!(i3(p, one, a("x"), ten).is_err());
        let f = p.float(1.0);
        assert!(i3(p, one, one, f).is_err());
        // delete_element / insert_element.
        let abc = p.tuple(&[a("a"), a("b"), a("c")]);
        assert_eq!(
            ok(p, "erlang", "delete_element", &[Eterm::small(2), abc]),
            "{a,c}"
        );
        assert_eq!(
            ok(
                p,
                "erlang",
                "insert_element",
                &[Eterm::small(4), abc, a("d")]
            ),
            "{a,b,c,d}"
        );
        let empty = p.tuple(&[]);
        assert_eq!(
            ok(
                p,
                "erlang",
                "insert_element",
                &[Eterm::small(1), empty, a("z")]
            ),
            "{z}"
        );
        assert!(bif(p, "erlang", "delete_element", &[Eterm::small(4), abc]).is_err());
        assert!(bif(p, "erlang", "delete_element", &[Eterm::small(1), empty]).is_err());
        assert!(bif(p, "erlang", "insert_element", &[Eterm::small(5), abc, one]).is_err());
        assert!(bif(p, "erlang", "insert_element", &[Eterm::small(0), abc, one]).is_err());
        // maps:from_keys/2.
        let keys = p.list(&[a("a"), a("b"), a("a")]);
        assert_eq!(ok(p, "maps", "from_keys", &[keys, one]), "#{a => 1,b => 1}");
        assert!(bif(p, "maps", "from_keys", &[a("x"), one]).is_err());
        // bitstring_to_list/1.
        let b = p.binary(&[1, 2]);
        assert_eq!(ok(p, "erlang", "bitstring_to_list", &[b]), "[1,2]");
        // <<1, 2:3>> through `binary_to_term` (BIT_BINARY_EXT: 2 bytes, 3 bits in the last).
        let etf = p.binary(&[131, 77, 0, 0, 0, 2, 3, 1, 2 << 5]);
        let bits = p.call_bif("erlang", "binary_to_term", &[etf]).unwrap();
        assert_eq!(ok(p, "erlang", "bitstring_to_list", &[bits]), "[1,<<2:3>>]");
        assert!(bif(p, "erlang", "bitstring_to_list", &[a("abc")]).is_err());
        // pid/port/ref/fun printed forms.
        let me = p.pid();
        assert_eq!(ok(p, "erlang", "pid_to_list", &[me]), format!("\"{me}\""));
        let r = p.make_ref();
        assert!(ok(p, "erlang", "ref_to_list", &[r]).starts_with("\"#Ref<"));
        assert!(bif(p, "erlang", "pid_to_list", &[r]).is_err());
        assert!(bif(p, "erlang", "ref_to_list", &[me]).is_err());
        let pl = p.call_bif("erlang", "pid_to_list", &[me]).unwrap();
        assert_eq!(p.call_bif("erlang", "list_to_pid", &[pl]).unwrap(), me);
        // term_to_iovec/1,2: a one-element iolist.
        assert_eq!(
            ok(p, "erlang", "term_to_iovec", &[a("abc")]),
            "[<<131,119,3,97,98,99>>]"
        );
        let opts = p.list(&[]);
        assert_eq!(
            ok(p, "erlang", "term_to_iovec", &[a("abc"), opts]),
            "[<<131,119,3,97,98,99>>]"
        );
        assert_eq!(ok(p, "erlang", "external_size", &[a("abc")]), "6");
    });
    assert_eq!(r, "normal");
}

#[test]
fn t11a_checksums_and_binaries() {
    let r = run(|p| {
        let abc = p.binary(b"abc");
        assert_eq!(
            ok(p, "erlang", "md5", &[abc]),
            "<<144,1,80,152,60,210,79,176,214,150,63,125,40,225,127,114>>"
        );
        // iodata: [<<"a">>, $b, [$c]].
        let a1 = p.binary(b"a");
        let c = p.list(&[Eterm::small(b'c' as i64)]);
        let io = p.list(&[a1, Eterm::small(b'b' as i64), c]);
        assert_eq!(
            ok(p, "erlang", "md5", &[io]),
            "<<144,1,80,152,60,210,79,176,214,150,63,125,40,225,127,114>>"
        );
        assert_eq!(ok(p, "erlang", "crc32", &[abc]), "891568578");
        assert_eq!(ok(p, "erlang", "crc32", &[io]), "891568578");
        let ab = p.binary(b"ab");
        let c1 = p.call_bif("erlang", "crc32", &[ab]).unwrap();
        let cbin = p.binary(b"c");
        assert_eq!(ok(p, "erlang", "crc32", &[c1, cbin]), "891568578");
        let nil = p.list(&[]);
        assert_eq!(ok(p, "erlang", "crc32", &[nil]), "0");
        let x = p.binary(b"x");
        assert_eq!(
            ok(p, "erlang", "crc32", &[Eterm::small(0), x]),
            "2363233923"
        );
        assert!(bif(p, "erlang", "crc32", &[Eterm::small(-1), x]).is_err());
        assert!(bif(p, "erlang", "crc32", &[Eterm::small(1 << 32), x]).is_err());
        assert_eq!(ok(p, "erlang", "adler32", &[abc]), "38600999");
        let a1 = p.call_bif("erlang", "adler32", &[ab]).unwrap();
        let cl = p.list(&[Eterm::small(b'c' as i64)]);
        assert_eq!(ok(p, "erlang", "adler32", &[a1, cl]), "38600999");
        let e = p.binary(b"");
        assert_eq!(ok(p, "erlang", "adler32", &[e]), "1");
        assert!(bif(p, "erlang", "md5", &[a("x")]).is_err());
        // referenced_byte_size/1: heap binary, refc binary, sub-binary of a refc binary.
        assert_eq!(ok(p, "binary", "referenced_byte_size", &[abc]), "3");
        let big = p.binary(&[b'x'; 100]);
        assert_eq!(ok(p, "binary", "referenced_byte_size", &[big]), "100");
        let part = p
            .call_bif(
                "erlang",
                "binary_part",
                &[big, Eterm::small(0), Eterm::small(80)],
            )
            .unwrap();
        assert_eq!(ok(p, "binary", "referenced_byte_size", &[part]), "100");
        assert!(bif(p, "binary", "referenced_byte_size", &[a("x")]).is_err());
    });
    assert_eq!(r, "normal");
}

#[test]
fn t11a_funs_modules_and_system_info() {
    let r = run(|p| {
        let f = p
            .call_bif(
                "erlang",
                "make_fun",
                &[a("lists"), a("reverse"), Eterm::small(1)],
            )
            .unwrap();
        assert_eq!(format!("{f}"), "fun lists:reverse/1");
        assert_eq!(
            ok(p, "erlang", "is_function", &[f, Eterm::small(1)]),
            "true"
        );
        assert!(bif(
            p,
            "erlang",
            "make_fun",
            &[a("lists"), a("reverse"), Eterm::small(256)]
        )
        .is_err());
        assert!(bif(
            p,
            "erlang",
            "make_fun",
            &[Eterm::small(1), a("reverse"), Eterm::small(1)]
        )
        .is_err());
        assert_eq!(ok(p, "erlang", "fun_info", &[f, a("arity")]), "{arity,1}");
        assert_eq!(
            ok(p, "erlang", "fun_info", &[f, a("type")]),
            "{type,external}"
        );
        assert_eq!(
            ok(p, "erlang", "fun_info", &[f, a("pid")]),
            "{pid,undefined}"
        );
        assert_eq!(ok(p, "erlang", "fun_info", &[f, a("env")]), "{env,[]}");
        assert_eq!(
            ok(p, "erlang", "fun_info", &[f]),
            "[{module,lists},{name,reverse},{arity,1},{env,[]},{type,external}]"
        );
        assert_eq!(ok(p, "erlang", "fun_info_mfa", &[f]), "{lists,reverse,1}");
        assert!(bif(p, "erlang", "fun_info", &[f, a("foo")]).is_err());
        assert!(bif(p, "erlang", "fun_info", &[a("x"), a("arity")]).is_err());
        // module_loaded/1: runtime BIF modules count as loaded.
        assert_eq!(ok(p, "erlang", "module_loaded", &[a("erlang")]), "true");
        assert_eq!(
            ok(p, "erlang", "module_loaded", &[a("t11a_no_such_mod")]),
            "false"
        );
        let s = p.list(&[Eterm::small(120)]);
        assert!(bif(p, "erlang", "module_loaded", &[s]).is_err());
        // system_info(os_type) (P1-2) and friends.
        let os = ok(p, "erlang", "system_info", &[a("os_type")]);
        assert!(os == "{unix,linux}" || os == "{unix,darwin}", "{os}");
        assert_eq!(
            ok(p, "erlang", "system_info", &[a("os_type")]),
            ok(p, "os", "type", &[])
        );
        assert_eq!(ok(p, "erlang", "system_info", &[a("endian")]), "little");
        assert_eq!(ok(p, "erlang", "system_info", &[a("smp_support")]), "true");
        // Misc services.
        let flags = ok(p, "init", "get_arguments", &[]);
        assert!(flags.contains("{mode,[\"embedded\"]}"), "{flags}");
        assert!(flags.contains("{noshell,[]}"), "{flags}");
        assert_eq!(
            ok(p, "init", "get_argument", &[a("mode")]),
            "{ok,[[\"embedded\"]]}"
        );
        assert_eq!(ok(p, "erlang", "dt_spread_tag", &[Eterm::TRUE]), "true");
        assert!(bif(p, "erlang", "dt_spread_tag", &[a("x")]).is_err());
        assert_eq!(ok(p, "erlang", "nodes", &[]), "[]");
        assert_eq!(ok(p, "erlang", "nodes", &[a("visible")]), "[]");
        assert_eq!(ok(p, "erlang", "nodes", &[a("this")]), "[nonode@nohost]");
        let kinds = p.list(&[a("visible"), a("this")]);
        assert_eq!(ok(p, "erlang", "nodes", &[kinds]), "[nonode@nohost]");
        assert!(bif(p, "erlang", "nodes", &[a("foo")]).is_err());
        assert_eq!(
            bif(p, "erlang", "monitor_node", &[a("foo@bar"), Eterm::TRUE]).unwrap_err(),
            "error:notalive"
        );
        assert_eq!(
            ok(
                p,
                "erlang",
                "monitor_node",
                &[a("nonode@nohost"), Eterm::TRUE]
            ),
            "true"
        );
        assert!(bif(p, "erlang", "monitor_node", &[Eterm::small(1), Eterm::TRUE]).is_err());
        // ets:safe_fixtable/2.
        let opts = p.list(&[]);
        let t = p.call_bif("ets", "new", &[a("t11a_fix"), opts]).unwrap();
        assert_eq!(ok(p, "ets", "safe_fixtable", &[t, Eterm::TRUE]), "true");
        assert!(bif(p, "ets", "safe_fixtable", &[t, a("x")]).is_err());
        p.call_bif("ets", "delete", &[t]).unwrap();
        assert!(bif(p, "ets", "safe_fixtable", &[t, Eterm::TRUE]).is_err());
        // get_keys/1.
        p.call_bif("erlang", "put", &[a("k1"), a("v")]).unwrap();
        p.call_bif("erlang", "put", &[a("k2"), a("w")]).unwrap();
        assert_eq!(ok(p, "erlang", "get_keys", &[a("v")]), "[k1]");
    });
    assert_eq!(r, "normal");
}

#[test]
fn t11a_map_comprehension_iterators() {
    let r = run(|p| {
        let x = p.tuple(&[a("x"), Eterm::small(1)]);
        let y = p.tuple(&[a("y"), Eterm::small(2)]);
        let xy = p.list(&[x, y]);
        let m = p.call_bif("maps", "from_list", &[xy]).unwrap();
        // mc_iterator(Map) -> {K, V, NextIter}; mc_refill(NextIter) -> next or none.
        let it = p.call_bif("erts_internal", "mc_iterator", &[m]).unwrap();
        assert!(it.is_tuple() && it.tuple_elems().len() == 3, "{it}");
        let (k1, next) = (it.tuple_elems()[0], it.tuple_elems()[2]);
        let it2 = next;
        let k2 = it2.tuple_elems()[0];
        assert_ne!(k1, k2);
        let last = it2.tuple_elems()[2];
        assert_eq!(last, a("none"));
        // A used iterator is passed through; garbage becomes `[]`.
        assert_eq!(
            p.call_bif("erts_internal", "mc_iterator", &[it]).unwrap(),
            it
        );
        assert_eq!(ok(p, "erts_internal", "mc_iterator", &[a("garbage")]), "[]");
        assert_eq!(ok(p, "erts_internal", "mc_iterator", &[a("none")]), "none");
    });
    assert_eq!(r, "normal");
}

#[test]
fn map_iterator_continuations_keep_order_across_gc_and_refills() {
    assert_eq!(
        run(|p| {
            let start = Eterm::small(0);
            let iterator = a("iterator");
            let none = a("none");
            for n in (0..=33).chain([128, 1024, 10_000]) {
                let pairs: Vec<_> = (0..n)
                    .map(|i| p.tuple(&[Eterm::small(i), Eterm::small(2 * i)]))
                    .collect();
                let pairs = p.list(&pairs);
                let map = p.call_bif("maps", "from_list", &[pairs]).unwrap();
                let seed = p
                    .call_bif("erts_internal", "map_next", &[start, map, iterator])
                    .unwrap();
                p.push_root(seed);
                p.push_root(map);
                p.gc_if_needed();
                let map = p.pop_root().unwrap();
                let seed = p.pop_root().unwrap();
                let expected = p.call_bif("maps", "to_list", &[map]).unwrap();
                let keys = p.call_bif("maps", "keys", &[map]).unwrap();
                let values = p.call_bif("maps", "values", &[map]).unwrap();
                for ((key, value), pair) in keys
                    .list_iter()
                    .zip(values.list_iter())
                    .zip(expected.list_iter())
                {
                    assert_eq!(pair.tuple_elems(), &[key, value]);
                }
                assert_eq!(expected.proper_list_len(), Some(n as usize));
                let mut cursor = seed;
                for pair in expected.list_iter() {
                    if cursor.is_cons() {
                        cursor = p.call_bif("erts_internal", "mc_refill", &[cursor]).unwrap();
                    }
                    assert_eq!(&cursor.tuple_elems()[..2], pair.tuple_elems());
                    cursor = cursor.tuple_elems()[2];
                }
                assert_eq!(cursor, none);
                let replay = p.call_bif("maps", "to_list", &[seed]).unwrap();
                assert!(beamrt::term::eq_exact(expected, replay));

                // Accumulator mode preserves an existing tail and emits the same order.
                let tail = p.list(&[a("tail")]);
                let mut result = p
                    .call_bif("erts_internal", "map_next", &[start, map, tail])
                    .unwrap();
                while result.is_cons() && result.head().is_integer() {
                    let (cursor, rest) = (result.head(), result.tail());
                    result = p
                        .call_bif(
                            "erts_internal",
                            "map_next",
                            &[cursor, rest.head(), rest.tail()],
                        )
                        .unwrap();
                }
                for pair in expected.list_iter() {
                    assert_eq!(result.head().tuple_elems(), pair.tuple_elems());
                    result = result.tail();
                }
                assert_eq!(result, tail);
                p.gc_if_needed();
            }
        }),
        "normal"
    );
}

#[test]
fn map_next_validates_its_path_and_action() {
    assert_eq!(
        run(|p| {
            let key = a("key");
            let empty = beamrt::map::empty(p.process());
            let map = p
                .call_bif("maps", "put", &[key, Eterm::TRUE, empty])
                .unwrap();
            let iterator = a("iterator");
            let start = Eterm::small(0);
            let one = Eterm::small(1);
            let none = a("none");
            assert_eq!(
                ok(p, "erts_internal", "map_next", &[one, map, iterator]),
                "{key,true,none}"
            );
            assert_eq!(
                ok(p, "erts_internal", "map_next", &[Eterm::NIL, map, iterator]),
                "none"
            );
            let missing = p.list(&[a("missing")]);
            let present = p.list(&[key]);
            for args in [
                [Eterm::small(-1), map, iterator],
                [Eterm::small(2), map, iterator],
                [missing, map, iterator],
                [present, map, Eterm::NIL],
                [start, key, iterator],
                [start, map, a("assoc")],
            ] {
                assert_eq!(
                    bif(p, "erts_internal", "map_next", &args).unwrap_err(),
                    "error:badarg"
                );
            }
            assert_eq!(ok(p, "maps", "to_list", &[none]), "[]");
        }),
        "normal"
    );
}

#[test]
fn t11a_monitor3_alias_tag_and_timers() {
    let r = run(|p| {
        // {alias, demonitor}: the monitor ref is an active alias until demonitor.
        let me = p.pid();
        let child = p.spawn(|q| {
            let _ = q.receive_any(None);
        });
        let al = p.tuple(&[a("alias"), a("demonitor")]);
        let opts = p.list(&[al]);
        let mref = p
            .call_bif("erlang", "monitor", &[a("process"), child, opts])
            .unwrap();
        assert!(mref.is_ref());
        p.send(mref, a("via_alias"));
        assert_eq!(
            p.receive(|m| m == a("via_alias"), Some(Duration::from_millis(2000))),
            Some(a("via_alias"))
        );
        assert_eq!(ok(p, "erlang", "demonitor", &[mref]), "true");
        p.send(mref, a("dropped"));
        p.send(me, a("marker"));
        assert_eq!(
            p.receive_any(Some(Duration::from_millis(2000))),
            Some(a("marker")),
            "alias deactivated by demonitor"
        );
        // {tag, Tag}: the 'DOWN' message carries the custom tag.
        let tag = p.tuple(&[a("tag"), a("my_down")]);
        let opts = p.list(&[tag]);
        let mref = p
            .call_bif("erlang", "monitor", &[a("process"), child, opts])
            .unwrap();
        p.send(child, a("stop"));
        let down = p
            .receive(
                |m| m.is_tuple() && m.tuple_elems().len() == 5,
                Some(Duration::from_millis(5000)),
            )
            .unwrap();
        assert_eq!(down.tuple_elems()[0], a("my_down"));
        assert_eq!(format!("{}", down.tuple_elems()[1]), format!("{mref}"));
        // Monitoring a dead process with a tag: immediate tagged noproc.
        let tag = p.tuple(&[a("tag"), a("gone")]);
        let opts = p.list(&[tag]);
        let _ = p
            .call_bif("erlang", "monitor", &[a("process"), child, opts])
            .unwrap();
        let down = p
            .receive(
                |m| m.is_tuple() && m.tuple_elems().len() == 5,
                Some(Duration::from_millis(5000)),
            )
            .unwrap();
        assert_eq!(format!("{}", down.tuple_elems()[0]), "gone");
        assert_eq!(down.tuple_elems()[4], a("noproc"));
        // Bad options.
        let bad = p.tuple(&[a("alias"), a("sometimes")]);
        let opts = p.list(&[bad]);
        assert!(bif(p, "erlang", "monitor", &[a("process"), me, opts]).is_err());
        let opts = p.list(&[a("foo")]);
        assert!(bif(p, "erlang", "monitor", &[a("process"), me, opts]).is_err());
        // cancel_timer/2 options.
        let r = p.make_ref();
        let nil = p.list(&[]);
        assert_eq!(ok(p, "erlang", "cancel_timer", &[r, nil]), "false");
        let async_t = p.tuple(&[a("async"), Eterm::TRUE]);
        let info_f = p.tuple(&[a("info"), Eterm::FALSE]);
        let o = p.list(&[async_t]);
        assert_eq!(ok(p, "erlang", "cancel_timer", &[r, o]), "ok");
        let got = p
            .receive(
                |m| m.is_tuple() && m.tuple_elems()[0] == a("cancel_timer"),
                Some(Duration::from_millis(2000)),
            )
            .unwrap();
        assert_eq!(format!("{}", got.tuple_elems()[1]), format!("{r}"));
        assert_eq!(got.tuple_elems()[2], Eterm::FALSE);
        let o = p.list(&[info_f]);
        assert_eq!(ok(p, "erlang", "cancel_timer", &[r, o]), "ok");
        let t = p
            .call_bif("erlang", "send_after", &[Eterm::small(100_000), me, a("x")])
            .unwrap();
        let o = p.list(&[info_f]);
        assert_eq!(ok(p, "erlang", "cancel_timer", &[t, o]), "ok");
        assert_eq!(ok(p, "erlang", "cancel_timer", &[t]), "false");
        let t = p
            .call_bif("erlang", "send_after", &[Eterm::small(100_000), me, a("x")])
            .unwrap();
        let o = p.list(&[]);
        let left = p.call_bif("erlang", "cancel_timer", &[t, o]).unwrap();
        assert!(left.as_small().is_some_and(|ms| ms > 90_000), "{left}");
        let o = p.list(&[a("foo")]);
        assert!(bif(p, "erlang", "cancel_timer", &[r, o]).is_err());
        assert!(bif(p, "erlang", "cancel_timer", &[a("x"), nil]).is_err());
        // send_after/4 with {abs, true}: an already-passed deadline fires at once.
        let abs = p.tuple(&[a("abs"), Eterm::TRUE]);
        let o = p.list(&[abs]);
        p.call_bif(
            "erlang",
            "send_after",
            &[Eterm::small(0), me, a("fired"), o],
        )
        .unwrap();
        assert_eq!(
            p.receive(|m| m == a("fired"), Some(Duration::from_millis(2000))),
            Some(a("fired"))
        );
    });
    assert_eq!(r, "normal");
}

#[test]
fn t11a_decode_packet() {
    let r = run(|p| {
        let dp = |p: &mut Proc, ty: Eterm, data: &[u8], opts: &[Eterm]| {
            let b = p.binary(data);
            let o = p.list(opts);
            bif(p, "erlang", "decode_packet", &[ty, b, o])
        };
        let line = a("line");
        assert_eq!(
            dp(p, line, b"ab\ncd", &[]).unwrap(),
            "{ok,<<\"ab\\n\">>,<<\"cd\">>}"
        );
        assert_eq!(dp(p, line, b"abcd", &[]).unwrap(), "{more,undefined}");
        assert_eq!(
            dp(p, line, b"ab\r\ncd", &[]).unwrap(),
            "{ok,<<97,98,13,10>>,<<\"cd\">>}"
        );
        let ll = p.tuple(&[a("line_length"), Eterm::small(3)]);
        assert_eq!(
            dp(p, line, b"abcdef", &[ll]).unwrap(),
            "{ok,<<\"abc\">>,<<\"def\">>}"
        );
        assert_eq!(
            dp(p, line, b"abcdef\n", &[ll]).unwrap(),
            "{ok,<<\"abc\">>,<<\"def\\n\">>}"
        );
        let ps = p.tuple(&[a("packet_size"), Eterm::small(3)]);
        assert_eq!(dp(p, line, b"abcdef", &[ps]).unwrap(), "{error,invalid}");
        let ld = p.tuple(&[a("line_delimiter"), Eterm::small(b';' as i64)]);
        assert_eq!(
            dp(p, line, b"a;b", &[ld]).unwrap(),
            "{ok,<<\"a;\">>,<<\"b\">>}"
        );
        assert_eq!(dp(p, a("raw"), b"", &[]).unwrap(), "{more,undefined}");
        assert_eq!(
            dp(p, Eterm::small(0), b"xy", &[]).unwrap(),
            "{ok,<<\"xy\">>,<<>>}"
        );
        assert_eq!(
            dp(p, Eterm::small(1), b"\x02abc", &[]).unwrap(),
            "{ok,<<\"ab\">>,<<\"c\">>}"
        );
        assert_eq!(dp(p, Eterm::small(1), b"\x05abc", &[]).unwrap(), "{more,6}");
        assert_eq!(
            dp(p, Eterm::small(2), b"\x00\x01zq", &[]).unwrap(),
            "{ok,<<\"z\">>,<<\"q\">>}"
        );
        assert_eq!(
            dp(p, Eterm::small(4), b"\0\0\0\x03abcd", &[]).unwrap(),
            "{ok,<<\"abc\">>,<<\"d\">>}"
        );
        assert_eq!(
            dp(p, Eterm::small(4), b"\0\0", &[]).unwrap(),
            "{more,undefined}"
        );
        let ps4 = p.tuple(&[a("packet_size"), Eterm::small(4)]);
        assert_eq!(
            dp(p, Eterm::small(2), b"\x00\x05abc", &[ps4]).unwrap(),
            "{error,invalid}"
        );
        // A large body is a sub-binary of the input (no copy) with the right bytes.
        let mut big = vec![0u8, 0, 0, 200];
        big.extend((0..200u32).map(|i| i as u8));
        big.extend_from_slice(b"rest");
        let got = dp(p, Eterm::small(4), &big, &[]).unwrap();
        let want_body: Vec<String> = (0..200u32).map(|i| i.to_string()).collect();
        assert!(
            got.starts_with(&format!("{{ok,<<{}", want_body[..3].join(","))),
            "{got}"
        );
        assert!(got.ends_with(",199>>,<<\"rest\">>}"), "{got}");
        // HTTP.
        let req = b"GET /index.html HTTP/1.1\r\nHost: x\r\n\r\n";
        assert_eq!(
            dp(p, a("http"), req, &[]).unwrap(),
            "{ok,{http_request,'GET',{abs_path,\"/index.html\"},{1,1}},<<72,111,115,116,58,32,120,13,10,13,10>>}"
        );
        assert_eq!(
            dp(p, a("http_bin"), req, &[]).unwrap(),
            "{ok,{http_request,'GET',{abs_path,<<\"/index.html\">>},{1,1}},<<72,111,115,116,58,32,120,13,10,13,10>>}"
        );
        assert_eq!(
            dp(p, a("http"), b"HTTP/1.0 404 Not Found\r\n", &[]).unwrap(),
            "{ok,{http_response,{1,0},404,\"Not Found\"},<<>>}"
        );
        assert_eq!(
            dp(p, a("http_bin"), b"HTTP/1.1 200 \r\n", &[]).unwrap(),
            "{ok,{http_response,{1,1},200,<<>>},<<>>}"
        );
        assert_eq!(
            dp(p, a("httph"), b"content-type: text/html\r\nX", &[]).unwrap(),
            "{ok,{http_header,42,'Content-Type',\"content-type\",\"text/html\"},<<\"X\">>}"
        );
        assert_eq!(
            dp(p, a("httph_bin"), b"x-my-HEADER:  v1\r\n", &[]).unwrap(),
            "{more,undefined}"
        );
        assert_eq!(
            dp(p, a("httph_bin"), b"x-my-HEADER:  v1\r\nZ", &[]).unwrap(),
            "{ok,{http_header,0,<<\"X-My-Header\">>,<<\"x-my-HEADER\">>,<<\"v1\">>},<<\"Z\">>}"
        );
        assert_eq!(
            dp(p, a("httph_bin"), b"\r\n", &[]).unwrap(),
            "{ok,http_eoh,<<>>}"
        );
        assert_eq!(
            dp(p, a("httph"), b"Foo: a\r\n b\r\nNext: c\r\n", &[]).unwrap(),
            "{ok,{http_header,0,\"Foo\",\"Foo\",[97,13,10,32,98]},<<78,101,120,116,58,32,99,13,10>>}"
        );
        assert_eq!(
            dp(p, a("http"), b"GET http://example.com:8080/p?q=1 HTTP/1.1\r\n", &[]).unwrap(),
            "{ok,{http_request,'GET',{absoluteURI,http,\"example.com\",8080,\"/p?q=1\"},{1,1}},<<>>}"
        );
        assert_eq!(
            dp(p, a("http"), b"GET https://example.com HTTP/1.0\r\n", &[]).unwrap(),
            "{ok,{http_request,'GET',{absoluteURI,https,\"example.com\",undefined,\"/\"},{1,0}},<<>>}"
        );
        assert_eq!(
            dp(p, a("http"), b"OPTIONS * HTTP/1.1\r\n", &[]).unwrap(),
            "{ok,{http_request,'OPTIONS','*',{1,1}},<<>>}"
        );
        assert_eq!(
            dp(p, a("http"), b"CONNECT host:443 HTTP/1.1\r\n", &[]).unwrap(),
            "{ok,{http_request,\"CONNECT\",{scheme,\"host\",\"443\"},{1,1}},<<>>}"
        );
        assert_eq!(
            dp(p, a("http_bin"), b"PATCH foo HTTP/1.1\r\n", &[]).unwrap(),
            "{ok,{http_request,<<\"PATCH\">>,<<\"foo\">>,{1,1}},<<>>}"
        );
        assert_eq!(
            dp(p, a("http"), b"GET /\r\n", &[]).unwrap(),
            "{ok,{http_request,'GET',{abs_path,\"/\"},{0,9}},<<>>}"
        );
        assert_eq!(
            dp(p, a("http"), b"GET / HTTP/1.1", &[]).unwrap(),
            "{more,undefined}"
        );
        assert_eq!(
            dp(p, a("http"), b"bad line\r\n", &[]).unwrap(),
            "{ok,{http_request,\"bad\",\"line\",{0,9}},<<>>}"
        );
        assert_eq!(
            dp(p, a("http"), b"GET http://[::1]:4000/x HTTP/1.1\r\n", &[]).unwrap(),
            "{ok,{http_request,'GET',{absoluteURI,http,\"[::1]\",4000,\"/x\"},{1,1}},<<>>}"
        );
        assert_eq!(
            dp(p, a("http"), b"GET / HTTP/x\r\n", &[]).unwrap(),
            "{ok,{http_error,[71,69,84,32,47,32,72,84,84,80,47,120,13,10]},<<>>}"
        );
        // fcgi / tpkt / sunrm.
        assert_eq!(
            dp(
                p,
                a("fcgi"),
                b"\x01\x01\x00\x01\x00\x02\x01\x00abprest",
                &[]
            )
            .unwrap(),
            "{ok,<<1,1,0,1,0,2,1,0,97,98>>,<<\"rest\">>}"
        );
        assert_eq!(
            dp(p, a("tpkt"), b"\x03\x00\x00\x06abz", &[]).unwrap(),
            "{ok,<<3,0,0,6,97,98>>,<<\"z\">>}"
        );
        assert_eq!(
            dp(p, a("sunrm"), b"\x80\x00\x00\x02abc", &[]).unwrap(),
            "{ok,<<128,0,0,2,97,98>>,<<\"c\">>}"
        );
        // badarg: unknown type, bad option.
        assert!(dp(p, a("foo"), b"", &[]).is_err());
        assert!(dp(p, line, b"a", &[a("x")]).is_err());
    });
    assert_eq!(r, "normal");
}

/// `undef` raises with the missing MFA (and its arguments) at the head of the stack trace,
/// as in OTP (P1-1 fidelity note of the audit; `exports::undef`).
#[test]
fn t11a_undef_stacktrace_head_is_missing_mfa() {
    use beamrt::exports::*;
    let r = run(|p| {
        let ctx = p.process().ctx_ptr();
        p.set_x(0, Eterm::small(1));
        p.set_x(1, a("two"));
        let code = unsafe { beamrt_apply_mfa(ctx, a("t11a_nomod").0, a("nofun").0, 2) };
        assert_eq!(code, 0);
        let pr = p.process();
        assert_eq!(pr.ctx.exc_reason, a("undef").0);
        let st = Eterm(pr.ctx.exc_trace);
        assert!(st.is_cons(), "{st}");
        assert_eq!(format!("{}", st.head()), "{t11a_nomod,nofun,[1,two],[]}");
        pr.ctx.exc_class = beamc_core::abi::EXC_NONE;
    });
    assert_eq!(r, "normal");
}

#[test]
fn t11a_review_boundary_guards() {
    let r = run(|p| {
        // 1. OTP 29.1.2 NIF version is 2.18.
        assert_eq!(
            ok(p, "erlang", "system_info", &[a("nif_version")]),
            "\"2.18\""
        );
        // 2. list_to_pid rejects ids exceeding immediate pid payload bits.
        let huge_pid = beamrt::heap::make_charlist(p.process(), "<0.18446744073709551615.0>");
        assert!(bif(p, "erlang", "list_to_pid", &[huge_pid]).is_err());
        // list_to_pid takes OTP 29.1.2's "<0.N.S>": N below 2^28, a non-zero serial,
        // leading zeros; it round-trips through pid_to_list.
        for (text, printed) in [
            ("<0.5.1>", "\"<0.5.1>\""),
            ("<0.05.01>", "\"<0.5.1>\""),
            ("<0.268435455.0>", "\"<0.268435455.0>\""),
        ] {
            let l = beamrt::heap::make_charlist(p.process(), text);
            let pid = p.call_bif("erlang", "list_to_pid", &[l]).unwrap();
            assert_eq!(ok(p, "erlang", "pid_to_list", &[pid]), printed, "{text}");
        }
        for text in ["<0.268435456.0>", "<0.5.1.>", "<0.5>", "<1.5.0>", "<0.5.67108864>"] {
            let l = beamrt::heap::make_charlist(p.process(), text);
            assert!(bif(p, "erlang", "list_to_pid", &[l]).is_err(), "{text}");
        }
        // list_to_ref takes OTP 29.1.2's "#Ref<0.A.B.C>" (32-bit words, C below 2^18), a large
        // A as OTP makes, and five numbers (a reference to a process, the first two dropped);
        // it round-trips through ref_to_list and stays equal.
        for (text, printed) in [
            ("#Ref<0.1.2.3>", "\"#Ref<0.1.2.3>\""),
            ("#Ref<0.16384.2.3>", "\"#Ref<0.16384.2.3>\""),
            ("#Ref<0.3863932530.629932050.216533>", "\"#Ref<0.3863932530.629932050.216533>\""),
            ("#Ref<0.4294967295.4294967295.1.2.3>", "\"#Ref<0.1.2.3>\""),
            ("#Ref<0.0.1283.3863932530.629997586.216538>", "\"#Ref<0.3863932530.629997586.216538>\""),
        ] {
            let l = beamrt::heap::make_charlist(p.process(), text);
            let r = p.call_bif("erlang", "list_to_ref", &[l]).unwrap();
            assert_eq!(ok(p, "erlang", "ref_to_list", &[r]), printed, "{text}");
            let again = p.call_bif("erlang", "ref_to_list", &[r]).unwrap();
            let r2 = p.call_bif("erlang", "list_to_ref", &[again]).unwrap();
            assert_eq!(ok(p, "erlang", "=:=", &[r, r2]), "true", "{text}");
        }
        for text in [
            "#Ref<0.1.2>",
            "#Ref<0.1.2.3.4>",
            "#Ref<0.1.1.262144>",
            "#Ref<0.4294967296.1.1>",
            "#Ref<0.1.4294967296.3>",
            "#Ref<0.4294967296.0.1.2.3>",
            "#Ref<0.1.2.3.4.262144>",
        ] {
            let l = beamrt::heap::make_charlist(p.process(), text);
            assert!(bif(p, "erlang", "list_to_ref", &[l]).is_err(), "{text}");
        }
        // The latin1 encoding of atom_to_binary/2, binary_to_atom/2 and
        // binary_to_existing_atom/2, as OTP 29.1.2: one byte per character.
        let e_acute = beamrt::atom::atom("\u{e9}");
        let latin1 = a("latin1");
        let b = p.call_bif("erlang", "atom_to_binary", &[e_acute, latin1]).unwrap();
        assert_eq!(beamrt::heap::binary_bytes(b).unwrap(), [233]);
        let zhong = beamrt::atom::atom("\u{4e2d}");
        assert!(bif(p, "erlang", "atom_to_binary", &[zhong, latin1]).is_err());
        let ff = p.binary(&[255]);
        let y = p.call_bif("erlang", "binary_to_atom", &[ff, latin1]).unwrap();
        assert_eq!(y, beamrt::atom::atom("\u{ff}"));
        assert_eq!(p.call_bif("erlang", "binary_to_existing_atom", &[ff, latin1]).unwrap(), y);
        let utf8 = a("utf8");
        assert!(bif(p, "erlang", "binary_to_atom", &[ff, utf8]).is_err());
        let max = p.binary(&[255; 255]);
        assert!(bif(p, "erlang", "binary_to_atom", &[max, latin1]).is_ok());
        let over = p.binary(&[255; 256]);
        assert_eq!(
            bif(p, "erlang", "binary_to_atom", &[over, latin1]),
            Err("error:system_limit".to_string())
        );
        let ab = p.binary(b"ab");
        for enc in [a("bogus"), Eterm::small(1)] {
            assert!(bif(p, "erlang", "binary_to_atom", &[ab, enc]).is_err());
            assert!(bif(p, "erlang", "binary_to_existing_atom", &[ab, enc]).is_err());
            assert!(bif(p, "erlang", "atom_to_binary", &[a("ab"), enc]).is_err());
        }
        assert_eq!(ok(p, "erlang", "atom_to_binary", &[a("ab"), a("unicode")]), "<<\"ab\">>");
        // binary_to_term refuses, as OTP 29.1.2: a map with a key twice, an empty
        // BIT_BINARY_EXT, and under `safe` an export of a function that does not exist.
        let dup = p.binary(&[131, 116, 0, 0, 0, 2, 97, 1, 97, 1, 97, 1, 97, 2]);
        assert!(bif(p, "erlang", "binary_to_term", &[dup]).is_err());
        let two = p.binary(&[131, 116, 0, 0, 0, 2, 97, 1, 97, 1, 97, 2, 97, 3]);
        let m = p.call_bif("erlang", "binary_to_term", &[two]).unwrap();
        assert_eq!(ok(p, "erlang", "map_size", &[m]), "2");
        for bits in [0, 1, 8] {
            let empty = p.binary(&[131, 77, 0, 0, 0, 0, bits]);
            assert!(bif(p, "erlang", "binary_to_term", &[empty]).is_err(), "{bits}");
        }
        let safe = p.list(&[a("safe")]);
        // fun l:f/1, l not a module here; fun erlang:abs/1 exists.
        let missing = p.binary(&[131, 113, 119, 1, b'l', 119, 1, b'f', 97, 1]);
        assert!(bif(p, "erlang", "binary_to_term", &[missing, safe]).is_err());
        assert!(bif(p, "erlang", "binary_to_term", &[missing]).is_ok());
        let abs = p.binary(b"\x83q\x77\x06erlang\x77\x03abs\x61\x01");
        assert!(bif(p, "erlang", "binary_to_term", &[abs, safe]).is_ok());
        // term_to_binary's {minor_version, N} and ports, byte for byte as OTP 29.1.2.
        let t2b = |p: &mut Proc, t: Eterm, minor: Option<i64>| -> Result<Vec<u8>, String> {
            let opts = match minor {
                Some(m) => {
                    let o = p.tuple(&[a("minor_version"), Eterm::small(m)]);
                    p.list(&[o])
                }
                None => p.list(&[]),
            };
            match p.call_bif("erlang", "term_to_binary", &[t, opts]) {
                Ok(b) => Ok(beamrt::heap::binary_bytes(b).unwrap()),
                Err(e) => Err(format!("{}", e.reason)),
            }
        };
        let f = beamrt::heap::make_float(p.process(), 1.5);
        let mut text = vec![131, 99];
        text.extend_from_slice(b"1.50000000000000000000e+00");
        text.extend_from_slice(&[0; 5]);
        assert_eq!(t2b(p, f, Some(0)).unwrap(), text);
        let new_float = [131, 70, 0x3F, 0xF8, 0, 0, 0, 0, 0, 0];
        assert_eq!(t2b(p, f, Some(1)).unwrap(), new_float);
        assert_eq!(t2b(p, f, Some(2)).unwrap(), new_float);
        assert_eq!(t2b(p, a("abc"), Some(1)).unwrap(), [131, 100, 0, 3, b'a', b'b', b'c']);
        assert_eq!(t2b(p, a("abc"), Some(2)).unwrap(), [131, 119, 3, b'a', b'b', b'c']);
        let e_acute = beamrt::atom::atom("\u{e9}");
        assert_eq!(t2b(p, e_acute, Some(0)).unwrap(), [131, 100, 0, 1, 0xE9]);
        assert_eq!(t2b(p, e_acute, None).unwrap(), [131, 119, 2, 0xC3, 0xA9]);
        let zhong = beamrt::atom::atom("\u{4e2d}");
        assert_eq!(t2b(p, zhong, Some(1)).unwrap(), [131, 119, 3, 0xE4, 0xB8, 0xAD]);
        for bad in [3, -1] {
            assert_eq!(t2b(p, Eterm::small(5), Some(bad)), Err("badarg".to_string()));
        }
        let port_text = beamrt::heap::make_charlist(p.process(), "#Port<0.5>");
        let port = p.call_bif("erlang", "list_to_port", &[port_text]).unwrap();
        let encoded = t2b(p, port, None).unwrap();
        assert_eq!(encoded[1], 120, "V4_PORT_EXT");
        assert_eq!(encoded[encoded.len() - 12..encoded.len() - 4], 5u64.to_be_bytes());
        // 3. Datetime conversions reject huge years without overflow/wrap.
        let big_d = p.tuple(&[
            Eterm::small(999_999_999_999_999),
            Eterm::small(1),
            Eterm::small(1),
        ]);
        let zero_t = p.tuple(&[Eterm::small(0), Eterm::small(0), Eterm::small(0)]);
        let big_dt = p.tuple(&[big_d, zero_t]);
        assert!(bif(p, "erlang", "universaltime_to_localtime", &[big_dt]).is_err());
        assert!(bif(p, "erlang", "localtime_to_universaltime", &[big_dt]).is_err());
        // 4. decode_packet rejects an empty HTTP header name, and reads a number past INT_MAX
        //    into a wrapping C int as ERTS does (the terms are OTP 29's), without tag corruption.
        let dp = |p: &mut Proc, ty: Eterm, data: &[u8]| {
            let b = p.binary(data);
            let o = p.list(&[]);
            bif(p, "erlang", "decode_packet", &[ty, b, o]).unwrap()
        };
        assert!(dp(p, a("httph"), b": val\r\nX").starts_with("{ok,{http_error,"));
        assert_eq!(
            dp(p, a("http"), b"HTTP/99999999999999999999.1 200 OK\r\n"),
            "{ok,{http_response,{1661992959,1},200,\"OK\"},<<>>}"
        );
        assert_eq!(
            dp(
                p,
                a("http"),
                b"GET http://h:99999999999999999999/p HTTP/1.1\r\n"
            ),
            "{ok,{http_request,'GET',{absoluteURI,http,\"h\",1661992959,\"/p\"},{1,1}},<<>>}"
        );
    });
    assert_eq!(r, "normal");
}

// ------------------------------------------------------------------------------------------
// Track 12B: OTP 29 semantics fixes, process dictionary in place, young heap adaptation
// ------------------------------------------------------------------------------------------

#[test]
fn t12b_neg_zero_and_bignum_shifts_match_otp() {
    let r = run(|p| {
        // `-(0.0)` is `-0.0` (sign bit set), `-(-0.0)` is `0.0`.
        let z = p.float(0.0);
        let nz = p.call_bif("erlang", "-", &[z]).unwrap();
        assert!(nz.is_float() && nz.float_value() == 0.0 && nz.float_value().is_sign_negative());
        let pz = p.call_bif("erlang", "-", &[nz]).unwrap();
        assert!(pz.float_value().is_sign_positive());
        let f = p.float(2.5);
        assert_eq!(ok(p, "erlang", "-", &[f]), "-2.5");
        assert_eq!(ok(p, "erlang", "-", &[Eterm::small(-576460752303423488)]), "576460752303423488");
        assert_eq!(bif(p, "erlang", "-", &[a("foo")]), Err("error:badarith".into()));
        // Bignum shift amounts (OTP 29.1.2): left by a huge positive amount is
        // `system_limit` unless the value is 0; right is 0 / -1.
        let big = p.call_bif("erlang", "bsl", &[Eterm::small(1), Eterm::small(80)]).unwrap();
        let nbig = p.call_bif("erlang", "-", &[big]).unwrap();
        let one = Eterm::small(1);
        let m5 = Eterm::small(-5);
        let zero = Eterm::small(0);
        assert_eq!(bif(p, "erlang", "bsl", &[one, big]), Err("error:system_limit".into()));
        assert_eq!(ok(p, "erlang", "bsl", &[zero, big]), "0");
        assert_eq!(ok(p, "erlang", "bsr", &[one, big]), "0");
        assert_eq!(ok(p, "erlang", "bsr", &[Eterm::small(-1), big]), "-1");
        assert_eq!(ok(p, "erlang", "bsl", &[one, nbig]), "0");
        assert_eq!(ok(p, "erlang", "bsl", &[m5, nbig]), "-1");
        assert_eq!(bif(p, "erlang", "bsr", &[one, nbig]), Err("error:system_limit".into()));
        assert_eq!(ok(p, "erlang", "bsr", &[zero, nbig]), "0");
        assert_eq!(bif(p, "erlang", "bsl", &[a("a"), big]), Err("error:badarith".into()));
        let fl = p.float(1.0);
        assert_eq!(bif(p, "erlang", "bsl", &[one, fl]), Err("error:badarith".into()));
        assert_eq!(bif(p, "erlang", "bsl", &[fl, one]), Err("error:badarith".into()));
        assert_eq!(ok(p, "erlang", "bsl", &[big, Eterm::small(-80)]), "1");
        // The most negative small shift: its negation is not a small (no wrap-around).
        let min_small = Eterm::small(-576460752303423488);
        assert_eq!(bif(p, "erlang", "bsr", &[one, min_small]), Err("error:system_limit".into()));
        assert_eq!(ok(p, "erlang", "bsr", &[zero, min_small]), "0");
        assert_eq!(ok(p, "erlang", "bsl", &[one, min_small]), "0");
        assert_eq!(ok(p, "erlang", "bsl", &[m5, min_small]), "-1");
        let max_small = Eterm::small(576460752303423487);
        assert_eq!(bif(p, "erlang", "bsl", &[one, max_small]), Err("error:system_limit".into()));
        assert_eq!(ok(p, "erlang", "bsr", &[m5, max_small]), "-1");
    });
    assert_eq!(r, "normal");
}

#[test]
fn dictionary_put_returns_old_values_across_collections() {
    let r = run(|p| {
        for k in 1..=10 {
            assert_eq!(ok(p, "erlang", "put", &[Eterm::small(k), Eterm::small(k * 10)]), "undefined");
        }
        // Old values come back; minor and major GC keep both immediate and boxed values.
        for round in 0..2000i64 {
            let k = Eterm::small(round % 10 + 1);
            let prev = p.call_bif("erlang", "get", &[k]).unwrap();
            let v = if round % 3 == 0 {
                let s = format!("v{round}");
                let b = p.binary(s.as_bytes());
                p.tuple(&[b, Eterm::small(round)])
            } else {
                Eterm::small(round)
            };
            let old = p.call_bif("erlang", "put", &[k, v]).unwrap();
            assert_eq!(format!("{old}"), format!("{prev}"));
            if round % 97 == 0 {
                p.gc(round % 2 == 0);
            }
        }
        let all = ok(p, "erlang", "get", &[]);
        for round in 1990..2000i64 {
            let want = if round % 3 == 0 { format!("{{<<\"v{round}\">>,{round}}}") } else { format!("{round}") };
            assert!(all.contains(&format!(",{want}}}")), "{all} lacks {want}");
        }
        assert_eq!(ok(p, "erlang", "erase", &[Eterm::small(3)]), "{<<\"v1992\">>,1992}");
        assert_eq!(ok(p, "erlang", "get", &[Eterm::small(3)]), "undefined");
        assert_eq!(ok(p, "erlang", "put", &[Eterm::small(3), a("x")]), "undefined");
    });
    assert_eq!(r, "normal");
}

#[test]
fn dictionary_hash_keys_and_values_survive_relocation() {
    let r = run(|p| {
        for k in 0..64 {
            let k = Eterm::small(k);
            p.call_bif("erlang", "put", &[k, k]).unwrap();
        }
        let b = p.binary(b"boxed key");
        let key = p.tuple(&[b, Eterm::small(17)]);
        let b = p.binary(b"canary");
        let value = p.tuple(&[b, Eterm::small(123)]);
        p.call_bif("erlang", "put", &[key, value]).unwrap();
        p.gc(true);

        for round in 0..7 {
            for i in 0..400 {
                let junk = p.binary(b"XXXXXX");
                let _ = p.tuple(&[junk, Eterm::small(-i - round)]);
            }
            p.gc(false);
            let b = p.binary(b"boxed key");
            let key = p.tuple(&[b, Eterm::small(17)]);
            assert_eq!(ok(p, "erlang", "get", &[key]), "{<<\"canary\">>,123}");
        }
        assert!(p.process().heap.minor_since_major >= 7);
        let b = p.binary(b"boxed key");
        let key = p.tuple(&[b, Eterm::small(17)]);
        assert_eq!(ok(p, "erlang", "erase", &[key]), "{<<\"canary\">>,123}");
        assert_eq!(ok(p, "erlang", "get", &[key]), "undefined");
        let all = ok(p, "erlang", "erase", &[]);
        assert!(all.contains("{63,63}"), "{all}");
        assert_eq!(ok(p, "erlang", "get_keys", &[]), "[]");
    });
    assert_eq!(r, "normal");
}

#[test]
fn t12b_young_heap_grows_with_allocation_rate_and_shrinks_back() {
    use beamrt::process::{MIN_HEAP_SIZE, YOUNG_ADAPT_MAX};
    let r = run(|p| {
        let pr = p.process();
        let slice = pr.context_switches;
        // Many GCs in one slice: the young heap steps up to the cap.
        for _ in 0..40 {
            p.gc(false);
        }
        let pr = p.process();
        assert_eq!(pr.heap.young_target, YOUNG_ADAPT_MAX);
        assert_eq!(pr.heap.young.words(), YOUNG_ADAPT_MAX);
        // One GC per slice: back down one step per slice to `min_heap`.
        for i in 1..=40u64 {
            p.process().context_switches = slice + i;
            p.gc(false);
        }
        let pr = p.process();
        assert_eq!(pr.heap.young_target, MIN_HEAP_SIZE);
        assert_eq!(pr.heap.young.words(), MIN_HEAP_SIZE);
        // Grown again, an explicit `garbage_collect/0` resets it at once.
        for _ in 0..10 {
            p.gc(false);
        }
        assert!(p.process().heap.young_target > MIN_HEAP_SIZE);
        p.call_bif("erlang", "garbage_collect", &[]).unwrap();
        p.gc(false);
        assert_eq!(p.process().heap.young_target, MIN_HEAP_SIZE);
        // One GC per slice (message passing rings, servers) never grows it.
        for i in 0..50u64 {
            p.process().context_switches = slice + 1000 + i;
            p.gc(false);
        }
        assert_eq!(p.process().heap.young_target, MIN_HEAP_SIZE);
        // Two GCs per slice (`YOUNG_GROW_GCS_PER_SLICE = 2`) steps it up.
        p.process().context_switches = slice + 2000;
        p.gc(false);
        p.gc(false);
        assert!(p.process().heap.young_target > MIN_HEAP_SIZE);
    });
    assert_eq!(r, "normal");
}

#[test]
fn t12b_gc_statistics_are_striped_but_exact() {
    use beamrt::gc::{GC_MAJOR, GC_MINOR};
    let _g = heavy();
    let before = GC_MINOR.load(Ordering::Relaxed) + GC_MAJOR.load(Ordering::Relaxed);
    let n = 8;
    let done = Arc::new(AtomicUsize::new(0));
    let mut hs = Vec::new();
    for _ in 0..n {
        let d = done.clone();
        hs.push(std::thread::spawn(move || {
            let r = run(move |p| {
                for _ in 0..100 {
                    p.gc(false);
                }
                d.fetch_add(1, Ordering::SeqCst);
            });
            assert_eq!(r, "normal");
        }));
    }
    for h in hs {
        h.join().unwrap();
    }
    let after = GC_MINOR.load(Ordering::Relaxed) + GC_MAJOR.load(Ordering::Relaxed);
    assert_eq!(done.load(Ordering::SeqCst), n);
    assert!(after - before >= (n * 100) as u64, "{before} -> {after}");
}

fn call_bif_sync(p: &mut Proc, m: &str, f: &str, args: &[Eterm]) -> Result<Eterm, beamrt::bif::Exc> {
    // Proc::call_bif drives both traps and waits to completion.
    p.call_bif(m, f, args)
}

#[test]
fn ordered_is_process_alive_observes_prior_exit_kill_across_schedulers() {
    let _g = heavy();
    let r = run(|p| {
        // Self is always alive; non-pid raises badarg.
        assert_eq!(
            call_bif_sync(p, "erlang", "is_process_alive", &[p.pid()]).unwrap(),
            Eterm::TRUE
        );
        assert!(call_bif_sync(p, "erlang", "is_process_alive", &[a("not_a_pid")]).is_err());

        // Strict OTP signal order: `exit(Pid, kill)` followed immediately by
        // `is_process_alive(Pid)` must never observe a stale `true`.
        for i in 0..100usize {
            let child = if i % 2 == 0 {
                // Waiting process
                p.spawn(|c| {
                    let _ = c.receive(|_| true, Some(Duration::from_secs(30)));
                })
            } else {
                // Active spinning process
                p.spawn(|c| loop {
                    c.bump_reds(100);
                })
            };
            assert_eq!(
                call_bif_sync(p, "erlang", "is_process_alive", &[child]).unwrap(),
                Eterm::TRUE
            );
            p.call_bif("erlang", "exit", &[child, a("kill")]).unwrap();
            let alive = call_bif_sync(p, "erlang", "is_process_alive", &[child]).unwrap();
            assert_eq!(
                alive,
                Eterm::FALSE,
                "iter {i}: is_process_alive observed stale true after exit(Pid, kill)"
            );
            // Calling again on already-dead pid returns false synchronously.
            assert_eq!(
                p.call_bif("erlang", "is_process_alive", &[child]).unwrap(),
                Eterm::FALSE
            );
        }

        // Suspended process still answers `is_process_alive/1` (`true`), then `false` after kill.
        let susp = p.spawn(|c| {
            let _ = c.receive(|_| true, Some(Duration::from_secs(30)));
        });
        assert_eq!(
            call_bif_sync(p, "erlang", "suspend_process", &[susp]).unwrap(),
            Eterm::TRUE
        );
        assert_eq!(
            call_bif_sync(p, "erlang", "is_process_alive", &[susp]).unwrap(),
            Eterm::TRUE
        );
        p.call_bif("erlang", "exit", &[susp, a("kill")]).unwrap();
        assert_eq!(
            call_bif_sync(p, "erlang", "is_process_alive", &[susp]).unwrap(),
            Eterm::FALSE
        );
    });
    assert_eq!(r, "normal");
}

/// `group_leader/2` is ordered after the caller's earlier signals to the target (OTP 29.1.2: after
/// `exit(Pid, kill)` it is always `badarg`), and answers as OTP does for each kind of pid.
#[test]
fn group_leader_is_ordered_after_the_callers_earlier_signals() {
    let _g = heavy();
    let r = run(|p| {
        let leader = p.pid();
        let set = |p: &mut Proc, target| p.call_bif("erlang", "group_leader", &[leader, target]);
        for i in 0..100usize {
            let child = if i % 2 == 0 {
                p.spawn(|c| {
                    let _ = c.receive(|_| true, Some(Duration::from_secs(30)));
                })
            } else {
                p.spawn(|c| loop {
                    c.bump_reds(100);
                })
            };
            assert_eq!(set(p, child).unwrap(), Eterm::TRUE);
            p.call_bif("erlang", "exit", &[child, a("kill")]).unwrap();
            assert!(set(p, child).is_err(), "iter {i}: set the leader of a killed process");
            assert!(set(p, child).is_err(), "iter {i}: set the leader of a dead process");
        }

        // Another live process is left to `group_leader/3`; the caller's own leader is set at once.
        let live = p.spawn(|c| {
            let _ = c.receive(|_| true, Some(Duration::from_secs(30)));
        });
        let internal = |p: &mut Proc, args: &[Eterm]| p.call_bif("erts_internal", "group_leader", args).unwrap();
        assert_eq!(internal(p, &[leader, live]), Eterm::FALSE);
        assert_eq!(internal(p, &[leader, leader]), Eterm::TRUE);
        assert_eq!(internal(p, &[a("foo"), leader]), Eterm::BADARG);
        assert_eq!(p.call_bif("erlang", "group_leader", &[]).unwrap(), leader);
        assert!(set(p, a("foo")).is_err());
        assert!(p.call_bif("erlang", "group_leader", &[a("foo"), live]).is_err());

        // A process of a node that cannot be reached: `true`, nothing is sent.
        let external = [131, 88, 119, 3, b'a', b'@', b'b', 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 1];
        let external = p.binary(&external);
        let external = p.call_bif("erlang", "binary_to_term", &[external]).unwrap();
        assert_eq!(set(p, external).unwrap(), Eterm::TRUE);
    });
    assert_eq!(r, "normal");
}

#[test]
fn gc_heap_options_consistent_across_process_flag_and_process_info() {
    let _g = heavy();
    let r = run(|p| {
        let expected_min = beamrt::process::next_heap_size(10_000);
        let old_min = p
            .call_bif("erlang", "process_flag", &[a("min_heap_size"), Eterm::small(10_000)])
            .unwrap();
        assert_eq!(old_min, Eterm::small(beamrt::process::MIN_HEAP_SIZE as i64));
        assert_eq!(p.process().heap.min_heap, expected_min);
        assert!(p.process().heap.young_target >= expected_min);

        p.call_bif(
            "erlang",
            "process_flag",
            &[a("min_bin_vheap_size"), Eterm::small(12_345)],
        )
        .unwrap();
        p.call_bif(
            "erlang",
            "process_flag",
            &[a("fullsweep_after"), Eterm::small(42)],
        )
        .unwrap();
        p.call_bif(
            "erlang",
            "process_flag",
            &[a("max_heap_size"), Eterm::small(100_000)],
        )
        .unwrap();

        // Setting `min_heap_size > max_heap_size` must fail with badarg and leave state intact.
        assert!(p
            .call_bif("erlang", "process_flag", &[a("min_heap_size"), Eterm::small(200_000)])
            .is_err());
        assert_eq!(p.process().heap.min_heap, expected_min);

        // Single-item `process_info/2` matches configured values.
        let min_info = call_bif_sync(p, "erlang", "process_info", &[p.pid(), a("min_heap_size")]).unwrap();
        assert_eq!(min_info.tuple_elems()[1].as_small().unwrap() as usize, expected_min);
        let bin_info = call_bif_sync(p, "erlang", "process_info", &[p.pid(), a("min_bin_vheap_size")]).unwrap();
        let bin_val = bin_info.tuple_elems()[1].as_small().unwrap() as usize;
        assert!(bin_val >= 12_345, "got {bin_val}");
        let fs_info = call_bif_sync(p, "erlang", "process_info", &[p.pid(), a("fullsweep_after")]).unwrap();
        assert_eq!(fs_info.tuple_elems()[1], Eterm::small(42));
        let mh_info = call_bif_sync(p, "erlang", "process_info", &[p.pid(), a("max_heap_size")]).unwrap();
        assert_eq!(
            beamrt::map::get(mh_info.tuple_elems()[1], a("size")),
            Some(Eterm::small(100_000))
        );

        // `erlang:system_info(system_version)` returns OTP 29 banner string.
        let sys_ver = p
            .call_bif("erlang", "system_info", &[a("system_version")])
            .unwrap();
        assert!(sys_ver.is_cons());
        let ver_str: String = sys_ver
            .list_iter()
            .map(|c| char::from_u32(c.as_small().unwrap() as u32).unwrap())
            .collect();
        assert!(ver_str.starts_with("Erlang/OTP 29"), "got {ver_str:?}");
    });
    assert_eq!(r, "normal");
}
