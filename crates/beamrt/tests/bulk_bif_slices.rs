//! Bulk byte BIFs give the scheduler back after a bounded amount of work: over inputs of
//! several MiB each runs in many 4000-reduction slices (one BEAM quantum) and still
//! returns OTP 29's result, whatever byte offset its binaries start at.

mod common;

use beamrt::atom;
use beamrt::bif;
use beamrt::binary;
use beamrt::heap;
use beamrt::process::Proc;
use beamrt::scheduler::SpawnOpts;
use beamrt::term::Eterm;

const MIB: usize = 1 << 20;
const PATTERN: &[u8] = b"0123456789abcdef";

fn run(f: impl FnOnce(&mut Proc) + Send + 'static) {
    static INIT: std::sync::Once = std::sync::Once::new();
    INIT.call_once(bif::link_all_bif_families);
    let r = common::spawn_and_wait(f, SpawnOpts::default());
    assert_eq!(format!("{}", r.term), "normal");
}

/// Calls `m:f(args)` in slices of `reds` reductions; the result and the number of slices.
fn sliced(p: &mut Proc, reds: i64, m: &str, f: &str, args: &[Eterm]) -> (Eterm, usize) {
    let idx = bif::lookup(atom::atom(m), atom::atom(f), args.len()).expect("registered BIF");
    let mut slices = 0;
    loop {
        slices += 1;
        p.process().ctx.reds_left.set(reds);
        match bif::call(p.process(), idx, args) {
            Ok(t) => return (t, slices),
            Err(e) if e.is_trap() => {}
            Err(e) => panic!(
                "{m}:{f}/{} raised {}:{}",
                args.len(),
                e.class_atom(),
                e.reason
            ),
        }
    }
}

fn quantum(p: &mut Proc, m: &str, f: &str, args: &[Eterm]) -> (Eterm, usize) {
    sliced(p, 4000, m, f, args)
}

fn pattern(len: usize) -> Vec<u8> {
    PATTERN.iter().copied().cycle().take(len).collect()
}

/// Bytes `bytes` placed 3 bits into a fresh binary: a non-byte-aligned sub-binary.
fn unaligned(p: &mut Proc, bytes: &[u8]) -> Eterm {
    let mut shifted = vec![0; bytes.len() + 1];
    for (i, &b) in bytes.iter().enumerate() {
        shifted[i] |= b >> 3;
        shifted[i + 1] |= b << 5;
    }
    let orig = p.binary(&shifted);
    heap::make_sub_binary(p.process(), orig, 3, bytes.len() as u64 * 8)
}

fn bytes_of(t: Eterm) -> Vec<u8> {
    binary::to_bytes(t)
}

#[test]
fn binary_copy_fills_one_exact_buffer_across_slices() {
    run(|p| {
        let unit = p.binary(PATTERN);
        let times = Eterm::small(MIB as i64);
        let (out, slices) = quantum(p, "binary", "copy", &[unit, times]);
        assert!(slices >= 4, "16 MiB in {slices} slices");
        assert_eq!(bytes_of(out), pattern(16 * MIB));

        let big = p.binary(&pattern(16 * MIB + 5));
        let (out, slices) = quantum(p, "binary", "copy", &[big]);
        assert!(slices >= 4, "16 MiB in {slices} slices");
        assert_eq!(bytes_of(out), pattern(16 * MIB + 5));

        // A 3-bit offset source, repeated: copied a chunk at a time, never packed whole.
        let odd = pattern(3 * MIB + 7);
        let shifted = unaligned(p, &odd);
        let (out, slices) = quantum(p, "binary", "copy", &[shifted, Eterm::small(3)]);
        assert!(slices >= 2, "{slices} slices");
        assert_eq!(bytes_of(out), odd.repeat(3));
        let (small, slices) = quantum(p, "binary", "copy", &[shifted, Eterm::small(0)]);
        assert_eq!((bytes_of(small), slices), (vec![], 1));
        let tiny = unaligned(p, b"ab");
        let (out, _) = quantum(p, "binary", "copy", &[tiny, Eterm::small(5)]);
        assert_eq!(bytes_of(out), b"ababababab");
    });
}

#[test]
fn iolist_size_counts_millions_of_cells_across_slices() {
    run(|p| {
        let bytes: Vec<Eterm> = (0..256).map(Eterm::small).collect();
        let row = p.list(&bytes);
        let big = p.binary(&pattern(MIB));
        let rows: Vec<Eterm> = (0..16384)
            .map(|i| if i % 4096 == 0 { big } else { row })
            .collect();
        let iodata = p.list(&rows);
        let (size, slices) = quantum(p, "erlang", "iolist_size", &[iodata]);
        assert!(slices >= 32, "4M cells in {slices} slices");
        assert_eq!(size, Eterm::small((16380 * 256 + 4 * MIB) as i64));
        let bad = p.list(&[row, Eterm::small(256)]);
        let rows = p.list(&[iodata, bad]);
        let idx = bif::lookup(atom::atom("erlang"), atom::atom("iolist_size"), 1).unwrap();
        let mut result = Err(bif::Exc::badarg());
        for _ in 0..10_000 {
            p.process().ctx.reds_left.set(4000);
            result = bif::call(p.process(), idx, &[rows]);
            if !matches!(&result, Err(e) if e.is_trap()) {
                break;
            }
        }
        assert_eq!(result, Err(bif::Exc::badarg()));
    });
}

#[test]
fn list_to_bitstring_copies_across_slices() {
    run(|p| {
        let big = p.binary(&pattern(16 * MIB));
        let bits = p.binary(&[0b1010_0000]);
        let three = heap::make_sub_binary(p.process(), bits, 0, 3);
        let shifted = unaligned(p, b"xyz");
        let tail = p.cons(shifted, three);
        let nested = p.list(&[Eterm::small(7), tail]);
        let list = p.list(&[big, nested]);
        let (out, slices) = quantum(p, "erlang", "list_to_bitstring", &[list]);
        assert!(slices >= 4, "16 MiB in {slices} slices");
        assert_eq!(binary::bit_size(out), (16 * MIB as u64 + 4) * 8 + 3);
        let mut want = pattern(16 * MIB);
        want.extend_from_slice(&[7, b'x', b'y', b'z', 0b1010_0000]);
        assert_eq!(bytes_of(out), want);
    });
}

#[test]
fn longest_common_affixes_compare_across_slices() {
    run(|p| {
        let data = pattern(16 * MIB);
        let a = p.binary(&data);
        let b = unaligned(p, &data);
        let mut differ = data.clone();
        differ[12 * MIB] = b'!';
        let c = p.binary(&differ);
        let list = p.list(&[a, b, c]);
        let (prefix, slices) = quantum(p, "binary", "longest_common_prefix", &[list]);
        assert!(slices >= 4, "{slices} slices");
        assert_eq!(prefix, Eterm::small(12 * MIB as i64));
        let (suffix, slices) = quantum(p, "binary", "longest_common_suffix", &[list]);
        assert!(slices >= 2, "{slices} slices");
        assert_eq!(suffix, Eterm::small(4 * MIB as i64 - 1));
        let empty = p.binary(&[]);
        let with_empty = p.list(&[a, empty]);
        assert_eq!(
            quantum(p, "binary", "longest_common_prefix", &[with_empty]).0,
            Eterm::small(0)
        );
    });
}

#[test]
fn portable_record_hashes_resume_in_field_and_atom_order() {
    run(|p| {
        // OTP 29.1.2 binary_to_term(RECORD_EXT), including nested records.
        let m = atom::atom("erlang");
        let f = Eterm::FALSE;
        let t = Eterm::TRUE;
        let empty = beamrt::record::make(p.process(), m, Eterm::OK, true, &[], &[]);
        let one = beamrt::record::make(p.process(), m, Eterm::OK, true, &[t, f], &[Eterm::small(3), Eterm::small(2)]);
        let nested = beamrt::record::make(p.process(), m, Eterm::OK, true, &[f, t], &[one, empty]);
        let range = Eterm::small(1 << 32);
        for (record, legacy, modern) in [
            (empty, 2_954_884_749, 4_159_033_345),
            (one, 3_597_725_676, 3_205_954_492),
            (nested, 369_810_062, 1_585_849_084),
        ] {
            for (name, want) in [("phash", legacy), ("phash2", modern)] {
                let (hash, slices) = sliced(p, 1, "erlang", name, &[record, range]);
                assert_eq!(hash, Eterm::small(want), "{name} {record}");
                if record != empty {
                    assert!(slices > 1);
                }
            }
        }
    });
}

#[test]
fn phash_and_phash2_hash_large_binaries_across_slices() {
    run(|p| {
        let data = pattern(16 * MIB);
        let big = p.binary(&data);
        let shifted = unaligned(p, &data);
        let bits = {
            let mut tail = data.clone();
            tail.push(0b1010_0000);
            let whole = p.binary(&tail);
            heap::make_sub_binary(p.process(), whole, 0, 16 * MIB as u64 * 8 + 3)
        };
        let part = p.binary(&data[..16 * MIB - 5]);
        let both = p.list(&[big, part]);
        // erlang:phash2/1 and erlang:phash/2 of the same terms under OTP 29.
        for (term, want) in [
            (big, 109_780_386),
            (bits, 107_074_666),
            (shifted, 109_780_386),
            (part, 33_264_814),
            (both, 5_687_366),
        ] {
            let (hash, slices) = quantum(p, "erlang", "phash2", &[term]);
            assert!(slices >= 8, "{slices} slices");
            assert_eq!(hash, Eterm::small(want));
        }
        let range = Eterm::small(1 << 32);
        for (term, want) in [(big, 1_203_765_249), (bits, 525_065_965)] {
            let (hash, slices) = quantum(p, "erlang", "phash", &[term, range]);
            assert!(slices >= 8, "{slices} slices");
            assert_eq!(hash, Eterm::small(want));
        }
    });
}

#[test]
fn byte_lists_of_large_binaries_build_across_slices() {
    run(|p| {
        let data = pattern(MIB);
        let big = p.binary(&data);
        let shifted = unaligned(p, &data);
        let check = |list: Eterm, want: &[u8], tail: &str| {
            let mut cur = list;
            for &b in want {
                assert_eq!(cur.head(), Eterm::small(i64::from(b)));
                cur = cur.tail();
            }
            assert_eq!(format!("{cur}"), tail);
        };
        for bin in [big, shifted] {
            let (list, slices) = quantum(p, "binary", "bin_to_list", &[bin]);
            assert!(slices >= 4, "{slices} slices");
            check(list, &data, "[]");
            let scope = p.tuple(&[Eterm::small(MIB as i64), Eterm::small(-(MIB as i64 - 10))]);
            let (list, _) = quantum(p, "binary", "bin_to_list", &[bin, scope]);
            check(list, &data[10..], "[]");
        }
        let bits = {
            let mut tail = data.clone();
            tail.push(0b1010_0000);
            let whole = p.binary(&tail);
            heap::make_sub_binary(p.process(), whole, 0, MIB as u64 * 8 + 3)
        };
        let (list, slices) = quantum(p, "erlang", "bitstring_to_list", &[bits]);
        assert!(slices >= 4, "{slices} slices");
        check(list, &data, "[<<5:3>>]");
    });
}

/// Large iodata comes out the same with any budget, as a binary or an iovec (natively the
/// output grows; the Wasm path, which measures first, is in `bulk`'s unit tests).
#[test]
fn iolist_to_binary_large_outputs_across_slices() {
    run(|p| {
        let data = pattern(3 * MIB + 11);
        let big = p.binary(&data);
        let shifted = unaligned(p, &data[..MIB + 3]);
        let bytes: Vec<Eterm> = data[..300]
            .iter()
            .map(|&b| Eterm::small(i64::from(b)))
            .collect();
        let row = p.list(&bytes);
        let small = p.binary(&data[..600]);
        let mut items = Vec::new();
        let mut want = Vec::new();
        for i in 0..6000 {
            items.push(row);
            want.extend_from_slice(&data[..300]);
            if i % 1500 == 0 {
                items.push(shifted);
                want.extend_from_slice(&data[..MIB + 3]);
                items.push(small);
                want.extend_from_slice(&data[..600]);
            }
        }
        let rows = p.list(&items);
        let iodata = p.cons(rows, big);
        want.extend_from_slice(&data);
        for reds in [1, 37, 4000, i64::MAX / 2] {
            let (out, slices) = sliced(p, reds, "erlang", "iolist_to_binary", &[iodata]);
            assert_eq!(bytes_of(out), want, "{reds} reductions a slice");
            if reds == 4000 {
                assert!(slices >= 4, "{slices} slices");
            }
            let (iovec, _) = sliced(p, reds, "erlang", "iolist_to_iovec", &[iodata]);
            let mut flat = Vec::new();
            let mut cur = iovec;
            while cur.is_cons() {
                flat.extend_from_slice(&bytes_of(cur.head()));
                cur = cur.tail();
            }
            assert_eq!(flat, want, "{reds} reductions a slice (iovec)");
        }
    });
}

/// Outputs of unknown length past 1 MiB continue in 1 MiB chunks joined at the end, a
/// slice at a time: the bytes are the same with any budget.
#[test]
fn chunked_outputs_join_to_the_same_bytes_with_any_budget() {
    run(|p| {
        let data = pattern(5 * MIB + 3);
        let big = p.binary(&data);
        let small = p.binary(b"tail");
        let pair = p.list(&[big, small]);
        let mut etf = vec![131, 108, 0, 0, 0, 2, 109];
        etf.extend_from_slice(&(data.len() as u32).to_be_bytes());
        etf.extend_from_slice(&data);
        etf.extend_from_slice(&[109, 0, 0, 0, 4]);
        etf.extend_from_slice(b"tail");
        etf.push(106);
        let compressed = {
            let opt = atom::atom("compressed");
            p.list(&[opt])
        };
        let mut replaced = data.clone();
        for i in 0..replaced.len() - 1 {
            if replaced[i..i + 2] == *b"f0" {
                replaced[i] = b'F';
            }
        }
        let (from, to, global) = (p.binary(b"f0"), p.binary(b"F0"), atom::atom("global"));
        let global = p.list(&[global]);
        let utf16 = {
            let little = atom::atom("little");
            let utf16 = atom::atom("utf16");
            p.tuple(&[utf16, little])
        };
        let utf8 = atom::atom("utf8");
        for reds in [3, 4000, i64::MAX / 2] {
            let (bin, slices) = sliced(p, reds, "erlang", "term_to_binary", &[pair]);
            assert_eq!(bytes_of(bin), etf, "{reds} reductions a slice");
            if reds == 4000 {
                assert!(slices >= 2, "{slices} slices");
            }
            let (packed, _) = sliced(p, reds, "erlang", "term_to_binary", &[pair, compressed]);
            let (back, _) = sliced(p, reds, "erlang", "binary_to_term", &[packed]);
            assert_eq!(bytes_of(back.head()), data);

            let (out, _) = sliced(p, reds, "binary", "replace", &[big, from, to, global]);
            assert_eq!(bytes_of(out), replaced, "{reds} reductions a slice");

            let (out, _) = sliced(p, reds, "unicode", "characters_to_binary", &[pair]);
            let mut text = data.clone();
            text.extend_from_slice(b"tail");
            assert_eq!(bytes_of(out), text);
            let (out, _) = sliced(
                p,
                reds,
                "unicode",
                "characters_to_binary",
                &[big, utf8, utf16],
            );
            let wide: Vec<u8> = data.iter().flat_map(|&b| [b, 0]).collect();
            assert_eq!(bytes_of(out), wide);
        }
    });
}

/// A list of very many binaries is collected across slices too.
#[test]
fn longest_common_affixes_of_many_binaries_across_slices() {
    run(|p| {
        let a = p.binary(b"prefix-a-suffix");
        let b = p.binary(b"prefix-b-suffix");
        let items: Vec<Eterm> = (0..200_000).map(|i| if i % 2 == 0 { a } else { b }).collect();
        let list = p.list(&items);
        let (prefix, slices) = quantum(p, "binary", "longest_common_prefix", &[list]);
        assert!(slices >= 2, "{slices} slices");
        assert_eq!(prefix, Eterm::small(7));
        let (suffix, _) = quantum(p, "binary", "longest_common_suffix", &[list]);
        assert_eq!(suffix, Eterm::small(7));
        // The same 2 KiB binary 100,000 times: about 200 MiB to compare, not one slice.
        let same = p.binary(&pattern(2048));
        let copies = p.list(&vec![same; 100_000]);
        for f in ["longest_common_prefix", "longest_common_suffix"] {
            let (len, slices) = quantum(p, "binary", f, &[copies]);
            assert!(slices >= 16, "{f}: {slices} slices");
            assert_eq!(len, Eterm::small(2048));
        }
        let bad = p.list(&[a, Eterm::small(1)]);
        let idx = bif::lookup(atom::atom("binary"), atom::atom("longest_common_prefix"), 1).unwrap();
        p.process().ctx.reds_left.set(4000);
        assert_eq!(bif::call(p.process(), idx, &[bad]), Err(bif::Exc::badarg()));
    });
}
