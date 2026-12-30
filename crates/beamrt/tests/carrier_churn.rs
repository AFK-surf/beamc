//! Gate A measurement (#1399 review P1-2), not a regression test: one process per normal
//! scheduler builds its share of LIVE_MIB of live binaries, then builds and drops binaries
//! (a window of 8 kept) while the others do the same, so allocations and frees run on the
//! schedulers, as the runtime's do. Run with
//! `MODE=… LIVE_MIB=… cargo test --release -p beamrt --test carrier_churn -- --ignored --nocapture`.
//!
//! MODE (the live set; churn is 4–64 KiB unless noted):
//! - `holes` (default): 4–256 KiB, every third freed, so live carriers have holes;
//! - `order`: as `holes`, but 16 MiB of 64 KiB binaries (in all) are built before the live
//!   set and freed before the churn;
//! - `dense`: 4–256 KiB, none freed;
//! - `frag`: 4 KiB only, every eighth freed (one-page holes); churn 8–64 KiB;
//! - `tail`: as `frag`, but 64 MiB of 64 KiB binaries (in all) are built first and every
//!   other one is freed before the churn, so the churn fits only in those carriers.
//!
//! Where carriers sit depends on the kernel's mapping order; the worst case for the carrier
//! search, independent of it, is `search_cost_when_only_the_highest_carriers_fit` in
//! `carrier.rs`.

use beamrt::binary::RcBinary;
use beamrt::scheduler::{self, SpawnOpts};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

#[global_allocator]
static GLOBAL: beamrt::fatal::FailStop = beamrt::fatal::FailStop;

fn env(name: &str, default: usize) -> usize {
    std::env::var(name)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

struct Shape {
    mode: String,
    live_bytes: usize,
    ops: usize,
    early: usize,
}

fn next(x: &mut u64) -> u64 {
    *x ^= *x << 13;
    *x ^= *x >> 7;
    *x ^= *x << 17;
    *x
}

/// One worker: its share of the live set, then the churn. Returns the churn's start, end
/// and per-operation latencies.
fn worker(shape: &Shape, seed: u64) -> (Instant, Instant, Vec<u32>, usize) {
    let src = vec![0x5au8; 256 << 10];
    let frag = shape.mode == "frag" || shape.mode == "tail";
    let early: Vec<*mut RcBinary> = (0..shape.early)
        .map(|_| RcBinary::from_slice_inline(&src[..64 << 10]))
        .collect();
    let mut x = 0x9e3779b97f4a7c15 ^ seed;
    let mut live = Vec::new();
    let mut bytes = 0usize;
    while bytes < shape.live_bytes {
        let len = if frag {
            4096
        } else {
            4096 * (1 + (next(&mut x) % 64) as usize)
        };
        live.push(RcBinary::from_slice_inline(&src[..len]));
        bytes += len;
    }
    // Free some, so live carriers have holes as a long-running node's do.
    let every = match shape.mode.as_str() {
        "dense" => usize::MAX,
        "frag" | "tail" => 8,
        _ => 3,
    };
    let mut kept = Vec::new();
    for (i, b) in live.into_iter().enumerate() {
        if i % every == every - 1 {
            unsafe { RcBinary::dec(b) };
        } else {
            kept.push(b);
        }
    }
    for (i, b) in early.into_iter().enumerate() {
        if shape.mode == "tail" && i % 2 == 0 {
            kept.push(b);
        } else {
            unsafe { RcBinary::dec(b) };
        }
    }
    let (min_pages, span) = if frag { (2, 15) } else { (1, 16) };
    let mut window: Vec<*mut RcBinary> = Vec::with_capacity(8);
    let mut lat = Vec::with_capacity(shape.ops);
    let start = Instant::now();
    for i in 0..shape.ops {
        let len = 4096 * (min_pages + (next(&mut x) % span) as usize);
        let a = Instant::now();
        let b = RcBinary::from_slice_inline(&src[..len]);
        if window.len() == 8 {
            unsafe { RcBinary::dec(window[i % 8]) };
            window[i % 8] = b;
        } else {
            window.push(b);
        }
        lat.push(a.elapsed().as_nanos().min(u32::MAX as u128) as u32);
    }
    let end = Instant::now();
    for b in window.into_iter().chain(kept.iter().copied()) {
        unsafe { RcBinary::dec(b) };
    }
    (start, end, lat, kept.len())
}

type Results = Arc<Mutex<Vec<(Instant, Instant, Vec<u32>, usize)>>>;

#[test]
#[ignore]
fn churn_with_live_binaries() {
    beamrt::bif::link_all_bif_families();
    let rt = scheduler::runtime();
    let workers = env("THREADS", rt.schedulers.len());
    let mode = std::env::var("MODE").unwrap_or_else(|_| "holes".into());
    let live_mib = env("LIVE_MIB", 2048);
    let early_total = match mode.as_str() {
        "order" => 256,
        "tail" => 1024,
        _ => 0,
    };
    let shape = Arc::new(Shape {
        mode: mode.clone(),
        live_bytes: (live_mib << 20) / workers,
        ops: env("OPS", 50_000),
        early: early_total / workers,
    });
    let results: Results = Arc::new(Mutex::new(Vec::new()));
    let t0 = Instant::now();
    let (shape2, results2) = (shape.clone(), results.clone());
    scheduler::spawn_and_wait(
        move |p| {
            let me = p.pid();
            for w in 0..workers {
                let (shape, results) = (shape2.clone(), results2.clone());
                p.spawn(move |q| {
                    let r = worker(&shape, w as u64 + 1);
                    results.lock().unwrap().push(r);
                    q.send(me, beamrt::Eterm::small(w as i64));
                });
            }
            for _ in 0..workers {
                p.receive_any(Some(Duration::from_secs(600)))
                    .expect("a churn worker finished");
            }
        },
        SpawnOpts::default(),
    );
    let total = t0.elapsed();
    let results = std::mem::take(&mut *results.lock().unwrap());
    assert_eq!(results.len(), workers);
    let first = results.iter().map(|r| r.0).min().unwrap();
    let last = results.iter().map(|r| r.1).max().unwrap();
    let wall = last - first;
    let live_bins: usize = results.iter().map(|r| r.3).sum();
    let mut all: Vec<u32> = results.into_iter().flat_map(|r| r.2).collect();
    all.sort_unstable();
    let p = |q: f64| Duration::from_nanos(all[((all.len() - 1) as f64 * q) as usize] as u64);
    println!(
        "CHURN mode={mode} live_mib={live_mib} live_bins={live_bins} workers={workers} schedulers={} ops={} total={total:.2?} wall={wall:.3?} ops_per_s={:.0} p50={:?} p99={:?} p999={:?} max={:?}",
        rt.schedulers.len(),
        all.len(),
        all.len() as f64 / wall.as_secs_f64(),
        p(0.5),
        p(0.99),
        p(0.999),
        p(1.0)
    );
}
