//! `beamc_core::encode::verify::inflate::inflate_zlib` (V1.7d): round trips against `flate2` at
//! every compression level (stored, fixed and dynamic blocks), and fail-closed behaviour on
//! malformed input: truncation, bit flips, a wrong Adler-32, trailing bytes, an output bound
//! smaller than the data. It must never panic.

use beamc_core::encode::verify::inflate::inflate_zlib;
use flate2::{write::ZlibEncoder, Compression};
use std::io::Write;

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
            if !data.is_empty() {
                assert_eq!(inflate_zlib(&z, data.len() - 1), None, "output bound not enforced");
            }
        }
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
