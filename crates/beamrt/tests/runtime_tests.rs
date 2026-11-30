//! Runtime integration and stress tests for `beamrt` (Track 4).
//!
//! Heavy tests take `HEAVY` so that latency/memory measurements are not disturbed by other
//! tests in the same binary.

use beamrt::atom;
use beamrt::heap;
use beamrt::process::{Priority, Proc};
use beamrt::scheduler::{self, SpawnOpts};
use beamrt::term::Eterm;
use beamrt::Eterm as E;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

static HEAVY: Mutex<()> = Mutex::new(());

fn heavy() -> std::sync::MutexGuard<'static, ()> {
    HEAVY.lock().unwrap_or_else(|e| e.into_inner())
}

fn run(f: impl FnOnce(&mut Proc) + Send + 'static) -> String {
    let r = scheduler::spawn_and_wait(f, SpawnOpts::default());
    format!("{}", r.term)
}

fn a(s: &str) -> E {
    atom::atom(s)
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
fn panic_becomes_exit_reason() {
    let r = run(|_| panic!("boom"));
    assert_eq!(r, "{rust_panic,<<\"boom\">>}");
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
                move |q| {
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
                },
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

#[test]
fn soft_realtime_preemption_latency() {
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
    let deadline = Instant::now() + Duration::from_secs(10);
    while samples.lock().unwrap().len() < N && Instant::now() < deadline {
        std::thread::sleep(Duration::from_millis(1));
    }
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
    // Bounded tail: an urgent process never waits behind more than about one time slice.
    let bound_ns = ((mean_slice_us * 2.0 * 1e3) as u64).max(20_000) + 200_000;
    assert!(p99 <= bound_ns, "p99 {p99} ns exceeds bound {bound_ns} ns");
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
    #[cfg(target_arch = "x86_64")]
    pub const FRAME: u16 = 24;
    #[cfg(target_arch = "aarch64")]
    pub const FRAME: u16 = 48;

    /// Called once by `build_list` with the address right after its `beamrt_gc_alloc` call:
    /// registers the stack map `{frame_size, roots = [StackSlot 0: TaggedTerm]}` there.
    pub extern "C" fn register_site(_ctx: *mut ProcessCtx, ret_addr: usize, fn_start: usize) {
        static ONCE: Once = Once::new();
        ONCE.call_once(|| {
            gc::register_code_module(CodeModule {
                name: beamrt::atom::atom("fake_gc"),
                base: fn_start,
                len: ret_addr - fn_start + 256,
                stack_maps: vec![StackMapEntry {
                    pc_offset: (ret_addr - fn_start) as u32,
                    frame_size: FRAME,
                    roots: vec![StackMapRoot {
                        loc_kind: GcLocKind::StackSlot,
                        root_kind: GcRootKind::TaggedTerm,
                        reg_or_slot: 0,
                    }],
                }],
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

    /// A boxed-ABI "compiled" export: `add_one(X) -> X + 1`.
    pub extern "C" fn add_one(ctx: *mut ProcessCtx) -> u64 {
        unsafe { beamrt_bif_add(ctx, (*ctx).x_regs[0], Eterm::small(1).0) }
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

#[test]
fn dirty_scheduler_does_not_block_normal_schedulers() {
    // Measures normal-scheduler progress: must not share the cores with the CPU floods.
    let _g = heavy();
    let r = run(|p| {
        let me = p.pid();
        let ticks = Arc::new(AtomicUsize::new(0));
        let t2 = ticks.clone();
        let ticker = p.spawn(move |q| loop {
            if q.receive_any(Some(Duration::from_millis(1))).is_some() {
                return;
            }
            t2.fetch_add(1, Ordering::Relaxed);
        });
        let before = ticks.load(Ordering::Relaxed);
        let t0 = Instant::now();
        let r = p.run_dirty(true, |_proc| {
            // Blocking work (I/O-like) on a dirty I/O thread.
            std::thread::sleep(Duration::from_millis(60));
            7
        });
        let dt = t0.elapsed();
        assert_eq!(r, 7);
        assert!(dt >= Duration::from_millis(60));
        let during = ticks.load(Ordering::Relaxed) - before;
        assert!(
            during >= 10,
            "normal schedulers kept running while dirty work blocked ({during} ticks)"
        );
        let cpu = p.run_dirty(false, |_proc| {
            (0..1_000_000u64).fold(0, |a, b| a ^ b.wrapping_mul(3))
        });
        assert_eq!(cpu, (0..1_000_000u64).fold(0, |a, b| a ^ b.wrapping_mul(3)));
        p.send(ticker, a("stop"));
        let _ = me;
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
