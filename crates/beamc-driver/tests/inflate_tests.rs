//! `beamc_core::encode::verify::inflate::inflate_zlib` (V1.7d): round trips against `flate2` at
//! every compression level (stored, fixed and dynamic blocks), and fail-closed behaviour on
//! malformed input: truncation, bit flips, a wrong Adler-32, trailing bytes, an output bound
//! smaller than the data. It must never panic.

use beamc_core::beam::decode_module;
use beamc_core::beam::inflate::zlib_decompress;
use beamc_core::encode::verify::inflate::inflate_zlib;
use flate2::{write::ZlibEncoder, Compression};
use std::io::Write;
use std::path::Path;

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

fn zlib(data: &[u8], level: u32) -> Vec<u8> {
    let mut e = ZlibEncoder::new(Vec::new(), Compression::new(level));
    e.write_all(data).unwrap();
    e.finish().unwrap()
}

/// Inputs with different statistics: random bytes, runs, repeated text, table-like words.
fn samples(rng: &mut Rng) -> Vec<Vec<u8>> {
    let mut v = vec![Vec::new(), vec![0u8; 1], vec![7u8; 70_000]];
    v.push((0..5000).map(|_| rng.next() as u8).collect());
    v.push(b"beamc stack map row ".iter().cycle().take(40_000).copied().collect());
    let mut words = Vec::new();
    for i in 0..20_000u32 {
        words.extend_from_slice(&(i * 4 + (i % 7)).to_le_bytes());
    }
    v.push(words);
    let mut mixed = Vec::new();
    for _ in 0..3000 {
        let run = rng.below(40);
        let byte = rng.next() as u8;
        for _ in 0..run {
            mixed.push(if rng.below(5) == 0 { rng.next() as u8 } else { byte });
        }
    }
    v.push(mixed);
    v
}

#[test]
fn round_trips_every_level() {
    let mut rng = Rng(0x1234_5678_9abc_def1);
    for data in samples(&mut rng) {
        for level in 0..=9 {
            let z = zlib(&data, level);
            assert_eq!(inflate_zlib(&z, data.len()).as_deref(), Some(&data[..]), "level {level}, {} bytes", data.len());
            assert_eq!(inflate_zlib(&z, data.len() + 17).as_deref(), Some(&data[..]), "slack bound level {level}");
            assert_eq!(zlib_decompress(&z, data.len()).as_deref(), Ok(&data[..]), "beam level {level}, {} bytes", data.len());
            assert_eq!(
                zlib_decompress(&z, data.len() + 1).unwrap_err().stage,
                "beam_inflate",
                "beam exact-len not enforced at level {level}"
            );
            if !data.is_empty() {
                assert_eq!(inflate_zlib(&z, data.len() - 1), None, "output bound not enforced");
                assert_eq!(zlib_decompress(&z, data.len() - 1).unwrap_err().stage, "beam_inflate");
            }
        }
    }
}

#[test]
fn compat_differences_between_verify_and_beam_interfaces() {
    // 1. CINFO window bound: RLE run of 'a' only needs distance 1, so CINFO=0 (256-byte window)
    //    is accepted by both interfaces.
    let mut small_dist = zlib(&vec![b'a'; 300], 6);
    small_dist[0] = 0x08;
    small_dist[1] = 0x1d;
    assert_eq!(inflate_zlib(&small_dist, 300).as_deref(), Some(&vec![b'a'; 300][..]));
    assert_eq!(zlib_decompress(&small_dist, 300).unwrap(), vec![b'a'; 300]);

    // Repeating a 300-byte pseudo-random block emits a back-reference at distance 300 (> 256,
    // <= 32768). Rewriting the header to CINFO=0 must fail closed in Verify (`inflate_zlib`),
    // while BEAM (`zlib_decompress`) preserves the 32 KiB DEFLATE window contract.
    let mut rng = Rng(0x55aa_1234_9988_7766);
    let block: Vec<u8> = (0..300).map(|_| rng.next() as u8).collect();
    let plain = [&block[..], &block[..]].concat();
    let mut big_dist = zlib(&plain, 6);
    assert_eq!(inflate_zlib(&big_dist, plain.len()).as_deref(), Some(&plain[..]));
    assert_eq!(zlib_decompress(&big_dist, plain.len()).unwrap(), plain);
    big_dist[0] = 0x08;
    big_dist[1] = 0x1d;
    assert_eq!(inflate_zlib(&big_dist, plain.len()), None);
    assert_eq!(zlib_decompress(&big_dist, plain.len()).unwrap(), plain);

    // 2. Trailing bytes after Adler-32: Verify rejects them; BEAM accepts them when output length
    //    matches `expected_len`.
    let mut with_trailing = zlib(&plain, 6);
    with_trailing.extend_from_slice(&[0xde, 0xad]);
    assert_eq!(inflate_zlib(&with_trailing, plain.len()), None);
    assert_eq!(zlib_decompress(&with_trailing, plain.len()).unwrap(), plain);
    assert_eq!(zlib_decompress(&with_trailing, plain.len() + 1).unwrap_err().stage, "beam_inflate");
}

#[test]
fn real_beam_compressed_litt_fixtures_agree() {
    let manifest = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fixtures = [
        manifest.join("tests/e2e_fixtures/e2e_bs_ensure_at_least.beam"),
        manifest.join("tests/e2e_fixtures/e2e_cmp_thunk.beam"),
    ];
    for path in fixtures {
        let beam = std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let pos = beam.windows(4).position(|w| w == b"LitT").expect("LitT chunk");
        let chunk_len = u32::from_be_bytes(beam[pos + 4..pos + 8].try_into().unwrap()) as usize;
        let payload = &beam[pos + 8..pos + 8 + chunk_len];
        let expected_len = u32::from_be_bytes(payload[0..4].try_into().unwrap()) as usize;
        assert!(expected_len > 0, "{}: expected compressed LitT", path.display());
        let stream = &payload[4..];
        let a = zlib_decompress(stream, expected_len).unwrap();
        let b = inflate_zlib(stream, expected_len).unwrap();
        assert_eq!(a, b, "{}", path.display());
        assert_eq!(inflate_zlib(stream, expected_len + 128).as_deref(), Some(a.as_slice()));
        assert_eq!(zlib_decompress(stream, expected_len + 1).unwrap_err().stage, "beam_inflate");
        let m = decode_module(&beam).unwrap();
        assert!(!m.literals.is_empty(), "{}", path.display());
    }
}

#[test]
fn malformed_input_fails_closed() {
    let mut rng = Rng(0x0bad_cafe_f00d_1234);
    let mut checked = 0usize;
    for data in samples(&mut rng) {
        for level in [0, 1, 6, 9] {
            let z = zlib(&data, level);
            // Truncation anywhere, trailing bytes.
            for _ in 0..20 {
                let cut = rng.below(z.len());
                assert_eq!(inflate_zlib(&z[..cut], data.len()), None);
            }
            let mut long = z.clone();
            long.push(0);
            assert_eq!(inflate_zlib(&long, data.len()), None);
            // Bit flips: either rejected or (a flip in a don't-care bit) the same data; never a
            // different accepted output, thanks to the Adler-32 check; never a panic.
            for _ in 0..200 {
                let mut m = z.clone();
                let p = rng.below(m.len());
                m[p] ^= 1 << rng.below(8);
                if let Some(out) = inflate_zlib(&m, data.len()) {
                    assert_eq!(out, data, "corrupted stream accepted with other data");
                }
                checked += 1;
            }
        }
    }
    // Random garbage with a valid header.
    for _ in 0..2000 {
        let mut g: Vec<u8> = (0..rng.below(300)).map(|_| rng.next() as u8).collect();
        if g.len() >= 2 {
            g[0] = 0x78;
            g[1] = 0x9c;
        }
        let _ = inflate_zlib(&g, 1 << 16);
        checked += 1;
    }
    assert!(checked > 5000);
}
