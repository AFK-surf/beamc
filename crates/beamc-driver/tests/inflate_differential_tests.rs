//! TCB-RT-INFLATE (closed `U-RT-INFLATE`): beamrt decodes the object's compressed tables with
//! `zlib_rs`, while the compiler checked them with the extracted core decoder
//! (`encode::verify::inflate`). On every zlib stream the compiler writes, each decoding site of
//! beamrt (`beamrt::inflate_sites`: lazy blocks, line table, reflection, literals) must answer the
//! bytes the core decoder answers; on damaged copies of those streams and on generated streams of
//! every block type, a site that accepts must answer what the core decoder does, and a site that
//! refuses only makes loading fail.
//!
//! The streams of an object are found with a third decoder (`miniz_oxide`), so a stream only one
//! of the two compared decoders understands is still found. `BEAMC_INFLATE_IMAGE=<file>` runs the
//! same comparison on an executable.

#[allow(unused)]
mod objtab;

use beamc_core::encode::verify::inflate::inflate_zlib;
use beamc_core::Target;
use miniz_oxide::deflate::core::{
    compress, create_comp_flags_from_zip_params, CompressorOxide, TDEFLFlush, TDEFLStatus,
};
use miniz_oxide::inflate::core::{decompress, inflate_flags, DecompressorOxide};
use miniz_oxide::inflate::TINFLStatus;
use std::collections::BTreeMap;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
}

/// Reusable `miniz_oxide` scanner state so false zlib header hits avoid reallocating the
/// decompressor and output buffer on every candidate offset.
struct StreamScanner {
    decomp: DecompressorOxide,
    buf: Vec<u8>,
}

impl StreamScanner {
    fn new() -> Self {
        Self {
            decomp: DecompressorOxide::new(),
            buf: vec![0u8; 1 << 12],
        }
    }

    /// The zlib stream at the start of `bytes`: its length and its output (Adler-32 checked).
    fn stream_at(&mut self, bytes: &[u8]) -> Option<(usize, Vec<u8>)> {
        let [cmf, flg] = *bytes.first_chunk()?;
        if cmf & 0x0f != 8
            || cmf >> 4 > 7
            || (u32::from(cmf) * 256 + u32::from(flg)) % 31 != 0
            || flg & 0x20 != 0
        {
            return None;
        }
        let flags = inflate_flags::TINFL_FLAG_PARSE_ZLIB_HEADER
            | inflate_flags::TINFL_FLAG_COMPUTE_ADLER32
            | inflate_flags::TINFL_FLAG_USING_NON_WRAPPING_OUTPUT_BUF;
        let mut size = self.buf.len().max(1 << 12);
        loop {
            if self.buf.len() < size {
                self.buf.resize(size, 0);
            }
            self.decomp.init();
            let (status, used, written) =
                decompress(&mut self.decomp, bytes, &mut self.buf[..size], 0, flags);
            match status {
                TINFLStatus::Done => return Some((used, self.buf[..written].to_vec())),
                TINFLStatus::HasMoreOutput if size < 1 << 28 => size *= 8,
                _ => return None,
            }
        }
    }
}

/// Every zlib stream in `bytes`, in order. A false header match cannot pass the Adler-32.
fn streams(bytes: &[u8]) -> Vec<(&[u8], Vec<u8>)> {
    let mut scanner = StreamScanner::new();
    let (mut at, mut found) = (0, Vec::new());
    while at < bytes.len() {
        match scanner.stream_at(&bytes[at..]) {
            Some((used, out)) => {
                found.push((&bytes[at..at + used], out));
                at += used;
            }
            None => at += 1,
        }
    }
    found
}

fn block_type(stream: &[u8]) -> &'static str {
    ["stored", "fixed", "dynamic", "reserved"][usize::from(stream[2] >> 1 & 3)]
}

/// The core decoder and every beamrt site answer `want` on `stream`.
fn all_answer(what: &str, stream: &[u8], want: &[u8]) {
    assert_eq!(
        inflate_zlib(stream, want.len()).as_deref(),
        Some(want),
        "{what}: core"
    );
    for (site, got) in beamrt::inflate_sites::decode_all(stream, want.len()) {
        assert!(got.as_deref() == Some(want), "{what}: {site} answers {:?} bytes, not the {} of the core decoder", got.map(|b| b.len()), want.len());
    }
}

/// On any input, a site that accepts answers the core decoder's bytes. Returns (accepted by the
/// core decoder, accepted by a site).
fn accepted_agree(what: &str, input: &[u8], len: usize) -> (bool, bool) {
    // the literal site has no declared length: compare it with the unbounded core answer
    let core = inflate_zlib(input, 1 << 26);
    let mut any = false;
    for (site, got) in beamrt::inflate_sites::decode_all(input, len) {
        if let Some(got) = got {
            any = true;
            assert!(site == "literals" || got.len() == len, "{what}: {site} accepts {} bytes, {len} declared", got.len());
            assert!(core.as_ref() == Some(&got), "{what}: {site} accepts {} bytes, the core decoder {:?}", got.len(), core.as_ref().map(Vec::len));
        }
    }
    (core.is_some(), any)
}

/// Damaged copies of `stream`: cut short, one bit flipped, a byte appended, another length declared.
fn damage(rng: &mut Rng, stream: &[u8], len: usize, tally: &mut BTreeMap<&'static str, [usize; 3]>) {
    let mut run = |kind: &'static str, input: &[u8], len: usize| {
        let (core, site) = accepted_agree(kind, input, len);
        let t = tally.entry(kind).or_default();
        t[0] += 1;
        t[1] += usize::from(core);
        t[2] += usize::from(site);
    };
    for _ in 0..8 {
        run("cut short", &stream[..rng.below(stream.len())], len);
    }
    for _ in 0..24 {
        let mut m = stream.to_vec();
        let at = rng.below(m.len());
        m[at] ^= 1 << rng.below(8);
        run("bit flipped", &m, len);
    }
    let mut long = stream.to_vec();
    long.push(0);
    run("byte appended", &long, len);
    run("longer declared", stream, len + 1);
    // not for a declared length of 0: `lazy_blocks` answers the empty block without reading the
    // stream, which the core decoder refuses (a stream longer than declared)
    if len > 1 {
        run("shorter declared", stream, len - 1);
    }
}

fn check_image(name: &str, bytes: &[u8]) -> (BTreeMap<&'static str, usize>, String) {
    let found = streams(bytes);
    let (mut types, mut raw) = (BTreeMap::new(), 0);
    let mut rng = Rng(0x1951_1950_dead_beef);
    let mut tally = BTreeMap::new();
    for (i, (stream, out)) in found.iter().enumerate() {
        all_answer(&format!("{name}: stream {i}"), stream, out);
        *types.entry(block_type(stream)).or_insert(0) += 1;
        raw += out.len();
        if i % (found.len() / 200 + 1) == 0 {
            damage(&mut rng, stream, out.len(), &mut tally);
        }
    }
    let summary = format!(
        "{name}: {} streams {types:?}, {} bytes -> {raw}; damaged (inputs, core accepts, a site accepts) {tally:?}",
        found.len(),
        found.iter().map(|(s, _)| s.len()).sum::<usize>(),
    );
    (types, summary)
}

/// The object the driver writes for a program of every repository fixture that compiles (OTP
/// modules among them), in the executables' form (startup glue), on every native target: large
/// enough that each table the runtime inflates is written compressed.
#[test]
fn beamrt_decodes_every_written_stream_as_the_core_decoder_does() {
    let raws: Vec<Vec<u8>> = objtab::corpus()
        .iter()
        .map(|p| std::fs::read(p).unwrap())
        .collect();
    let threads = std::thread::available_parallelism()
        .map_or(1, |n| n.get())
        .min(8)
        .min(raws.len().max(1));
    let mut order: Vec<usize> = (0..raws.len()).collect();
    order.sort_by_key(|&i| std::cmp::Reverse(raws[i].len()));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let ok: Vec<std::sync::atomic::AtomicBool> = (0..raws.len())
        .map(|_| std::sync::atomic::AtomicBool::new(false))
        .collect();
    std::thread::scope(|s| {
        for _ in 0..threads {
            let raws = &raws;
            let order = &order;
            let next = &next;
            let ok = &ok;
            s.spawn(move || {
                beamc_driver::pipeline::with_serial_workers(|| {
                    while let Some(&i) = order.get(next.fetch_add(1, std::sync::atomic::Ordering::Relaxed)) {
                        if beamc_driver::compile_beams(&[&raws[i]], Target::LinuxX86_64, false).is_ok() {
                            ok[i].store(true, std::sync::atomic::Ordering::Relaxed);
                        }
                    }
                });
            });
        }
    });
    // a closed program holds a module once: the first fixture of each name
    let mut seen = std::collections::BTreeSet::new();
    let raws: Vec<Vec<u8>> = raws
        .into_iter()
        .zip(ok)
        .filter_map(|(r, compiles)| compiles.into_inner().then_some(r))
        .filter(|r| {
            seen.insert(beamc_core::beam::decode_module(r).expect("a fixture that compiles").name)
        })
        .collect();
    let refs: Vec<&[u8]> = raws.iter().map(Vec::as_slice).collect();
    let targets = [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64];
    let reports: Vec<String> = std::thread::scope(|s| {
        let handles: Vec<_> = targets
            .into_iter()
            .map(|target| {
                let refs = &refs;
                s.spawn(move || beamc_driver::pipeline::with_serial_workers(|| {
                    let mut p = beamc_driver::compile_beams(refs, target, false).expect("build");
                    let x = beamc_driver::entry_xentry_symbol(&p, "e2e_f2", "main", 0).expect("entry");
                    beamc_driver::append_entry_glue(&mut p, &x, 0).expect("glue");
                    let obj = beamc_driver::write_object(&p).expect("object");
                    let header = format!(
                        "{target:?}: {} modules, line table (packed, delta) {:?}, stack maps (packed, compact, deflated) {:?}",
                        refs.len(),
                        objtab::pcln_mode_of(&obj),
                        objtab::mode_of(&obj),
                    );
                    assert!(objtab::pcln_mode_of(&obj).0, "{target:?}: line table not packed");
                    assert!(objtab::mode_of(&obj).2, "{target:?}: stack maps not deflated");
                    let (types, summary) = check_image(&format!("{target:?}"), &obj);
                    // a lower bound on the total only (the kinds of table are not told apart): finding none, or
                    // hardly any (a changed header, say), must not pass
                    assert!(types.values().sum::<usize>() >= 4, "{target:?}: too few streams found: {types:?}");
                    format!("{header}\n{summary}")
                }))
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("target check thread")).collect()
    });
    for report in reports {
        println!("{report}");
    }
}

#[test]
fn beamrt_decodes_an_executables_streams_as_the_core_decoder_does() {
    let Some(path) = std::env::var_os("BEAMC_INFLATE_IMAGE") else {
        eprintln!("BEAMC_INFLATE_IMAGE not set: no executable compared");
        return;
    };
    let (types, summary) = check_image(&path.to_string_lossy(), &std::fs::read(&path).unwrap());
    println!("{summary}");
    assert!(!types.is_empty(), "no zlib stream in the image");
}

fn zlib(data: &[u8], level: i32, strategy: i32) -> Vec<u8> {
    let mut c = CompressorOxide::new(create_comp_flags_from_zip_params(level, 15, strategy));
    let mut out = vec![0u8; data.len() * 2 + 1024];
    let (status, used, written) = compress(&mut c, data, &mut out, TDEFLFlush::Finish);
    assert!(status == TDEFLStatus::Done && used == data.len());
    out.truncate(written);
    out
}

/// Streams of every RFC 1951 block type and match shape, from another compressor, and damaged.
#[test]
fn beamrt_decodes_generated_streams_as_the_core_decoder_does() {
    let mut rng = Rng(0x1234_5678_9abc_def1);
    let mut inputs: Vec<Vec<u8>> = vec![
        vec![7],
        vec![0; 100_000],
        (0..70_000).map(|_| rng.next() as u8).collect(),
        b"beamc stack map row ".iter().cycle().take(40_000).copied().collect(),
        (0..20_000u32).flat_map(|i| (i * 4 + i % 7).to_le_bytes()).collect(),
    ];
    // matches at the greatest distance, 32768
    let noise: Vec<u8> = (0..32_768).map(|_| rng.next() as u8).collect();
    inputs.push([&noise[..], &noise[..], &noise[..300]].concat());
    let (mut types, mut tally) = (BTreeMap::new(), BTreeMap::new());
    for (i, data) in inputs.iter().enumerate() {
        // level 0: stored; strategy 0 default, 1 filtered, 2 Huffman only, 3 RLE, 4 fixed codes
        for (level, strategy) in [(0, 0), (1, 0), (6, 0), (9, 0), (6, 1), (6, 2), (6, 3), (6, 4)] {
            let z = zlib(data, level, strategy);
            all_answer(&format!("input {i}, level {level}, strategy {strategy}"), &z, data);
            *types.entry(block_type(&z)).or_insert(0) += 1;
            damage(&mut rng, &z, data.len(), &mut tally);
        }
    }
    println!("generated {types:?}; damaged (inputs, core accepts, a site accepts) {tally:?}");
    assert_eq!(types.len(), 3, "stored, fixed and dynamic blocks: {types:?}");
}
