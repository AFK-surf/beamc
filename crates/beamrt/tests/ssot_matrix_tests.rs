//! Full-type SSOT matrix & deep-nesting regression tests for `beamrt`.
//!
//! Verifies that EVERY immediate and boxed term type shares one canonical layout across:
//! 1. `term_to_binary` ↔ `binary_to_term` (uncompressed & compressed ETF)
//! 2. ETS `insert` ↔ `lookup` (`set` & `ordered_set`)
//! 3. Deep copy (`heap::copy_term`, `nif::heap::copy_term`, `OwnedTerm`, `nif_bridge::to_nif`/`from_nif`)
//! 4. Real per-process GC survival (`gc::collect` minor & major fullsweep)
//! 5. Ordering, exact equality, and hashing (`term::eq_exact`, `term::cmp`, `term::cmp_exact`,
//!    `term::hash_term`, `nif::heap::compare`, `nif::heap::hash_exact`)
//! 6. Iterative deep-nesting stress (200,000-deep left-nested lists & 200,000-deep nested tuples)
//! 7. Checked binary segment arithmetic (negative size & overflow -> `Err(BadArg)`, never panics)
//! 8. Exhaustive `float_fmt` short-mode ties-to-even comparison against local OTP 29 `erl`

use beamc_core::abi;
use beamrt::asm_ctx;
use beamrt::binary::{
    self, bs_create, BsError, BsSegment, BS_BINARY, BS_FLOAT, BS_INTEGER,
};
use beamrt::dist::etf::{self, EncodeOpts};
use beamrt::ets::{self, TableOpts, TableType};
use beamrt::float_fmt;
use beamrt::gc;
use beamrt::heap::{self, HeapFrag, TermAlloc};
use beamrt::map;
use beamrt::nif::env::{EnvKind, ErlNifEnv};
use beamrt::nif::ffi::{ErlNifResourceTypeInit, ERL_NIF_RT_CREATE};
use beamrt::nif::heap::{self as nh, Heap as NHeap, OwnedTerm};
use beamrt::nif::resource::{self, ResourceType};
use beamrt::nif_bridge::{from_nif, to_nif};
use beamrt::process::{Entry, Process, ProcessCtx};
use beamrt::record;
use beamrt::term::{self, Eterm, FunEntry};
use core::cmp::Ordering;
use core::ffi::c_void;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering as AO};

fn a(s: &str) -> Eterm {
    beamrt::atom::atom(s)
}

extern "C" fn dummy_fun_entry(_ctx: *mut ProcessCtx) -> u64 {
    Eterm::OK.0
}

fn new_test_proc(id: u64) -> Process {
    Process::new(
        id,
        Entry::Compiled(dummy_fun_entry as *const () as usize),
        233,
        asm_ctx::alloc_stack(64 * 1024),
    )
}

fn static_fun_entry(module: &str, arity: u32, num_free: u32, index: u32, uniq: u32) -> &'static FunEntry {
    Box::leak(Box::new(FunEntry {
        code: dummy_fun_entry as *const () as usize,
        module: a(module).0,
        name: a("-ssot_fun-").0,
        arity,
        num_free,
        index,
        uniq,
    }))
}

static MATRIX_RES_DROPS: AtomicUsize = AtomicUsize::new(0);

unsafe extern "C" fn matrix_res_dtor(_env: *mut ErlNifEnv, _obj: *mut c_void) {
    MATRIX_RES_DROPS.fetch_add(1, AO::SeqCst);
}

fn matrix_res_type() -> *const ResourceType {
    static RT: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    *RT.get_or_init(|| {
        let env = ErlNifEnv::new(EnvKind::Load);
        let init = ErlNifResourceTypeInit {
            dtor: Some(matrix_res_dtor),
            stop: None,
            down: None,
            members: 1,
            dyncall: None,
        };
        let mut tried = 0;
        let rt = resource::open_type(
            &env,
            Some("ssot_matrix"),
            "box",
            init,
            ERL_NIF_RT_CREATE,
            Some(&mut tried),
        );
        assert!(!rt.is_null());
        rt as usize
    }) as *const ResourceType
}

/// Builds every immediate and boxed type in `a` and returns `(label, term, etf_exact_roundtrip)`.
/// Note: magic resources travel over ETF as opaque external references (like ERTS), so their
/// ETF roundtrip is verified separately rather than `=:=` with the original resource handle.
fn build_all_types<A: TermAlloc + ?Sized>(alloc: &mut A) -> Vec<(&'static str, Eterm, bool)> {
    let mut out = Vec::with_capacity(32);

    // 1. Smalls
    out.push(("small_zero", Eterm::small(0), true));
    out.push(("small_pos", Eterm::small(123_456_789), true));
    out.push(("small_neg", Eterm::small(-987_654_321), true));
    out.push(("small_max", Eterm::small(term::MAX_SMALL), true));
    out.push(("small_min", Eterm::small(term::MIN_SMALL), true));

    // 2. Bignums
    out.push(("bignum_pos_1", heap::make_uint(alloc, u64::MAX), true));
    out.push(("bignum_neg_2", heap::make_int_i128(alloc, -(1i128 << 100)), true));
    out.push((
        "bignum_pos_4",
        heap::make_bignum(alloc, false, &[1, 2, 3, 4]),
        true,
    ));

    // 3. Floats
    out.push(("float_pos", heap::make_float(alloc, 1.5), true));
    out.push(("float_neg_zero", heap::make_float(alloc, -0.0), true));
    out.push(("float_2m25", heap::make_float(alloc, 2f64.powi(-25)), true));
    out.push(("float_subnormal", heap::make_float(alloc, f64::from_bits(1)), true));

    // 4. Atoms
    out.push(("atom_ok", Eterm::OK, true));
    out.push(("atom_utf8", a("ünïcødé_atom"), true));

    // 5. Local & external pids
    out.push(("local_pid", Eterm::from_pid((3u64 << 32) | 42), true));
    out.push((
        "ext_pid",
        term::make_ext_pid(alloc, a("remote@host"), 123, 7, 2),
        true,
    ));

    // 6. Local & external ports
    out.push(("local_port", Eterm::from_port(77), true));
    out.push((
        "ext_port_32",
        term::make_ext_port(alloc, a("remote@host"), 999, 2),
        true,
    ));
    out.push((
        "ext_port_64",
        term::make_ext_port(alloc, a("remote@host"), (1u64 << 40) + 5, 2),
        true,
    ));

    // 7. Local & external refs
    let r2w = heap::make_ref(alloc, 0x1234_5678_9ABC_DEF0, 0);
    // Verify `nif::heap::view` unpacks `View::LocalRef` into `[lo, hi]` u32 words (PR #47 contract).
    if let nh::View::LocalRef(ws) = nh::view(r2w.0) {
        assert_eq!(ws, &[0x9ABC_DEF0u64, 0x1234_5678u64]);
    } else {
        panic!("expected View::LocalRef");
    }
    out.push(("local_ref_2w", r2w, true));
    out.push(("local_ref_alias", heap::make_ref(alloc, 0xCAFE_BABE, 42), true));
    out.push(("local_ref_3w", term::make_local_ref_words(alloc, &[9, 8, 7]), true));
    out.push((
        "ext_ref_5w",
        term::make_ext_ref(alloc, a("remote@host"), 3, &[11, 22, 33, 44, 55]),
        true,
    ));

    // 8. Magic resource (canonical 2-word HDR_RESOURCE_BIN)
    let raw_obj = unsafe { resource::alloc(matrix_res_type(), 16) };
    assert!(!raw_obj.is_null());
    let res_hdr = resource::hdr_of(raw_obj);
    let res_term = unsafe { term::make_resource_box(alloc, res_hdr.cast()) };
    // Release our initial alloc reference so `alloc` exclusively owns it.
    unsafe { resource::release(res_hdr) };
    assert_eq!(res_term.subtag(), abi::HDR_RESOURCE_BIN);
    assert_eq!(res_term.arity(), 2, "canonical HDR_RESOURCE_BIN must have arity 2");
    out.push(("magic_resource", res_term, false));

    // 9. Tuples & Lists
    let fl_neg = heap::make_float(alloc, -2.5);
    let tup = heap::make_tuple(alloc, &[a("tag"), Eterm::small(1), fl_neg]);
    out.push(("tuple", tup, true));
    out.push(("nil", Eterm::NIL, true));
    let lst = heap::make_list_with_tail(alloc, &[a("a"), Eterm::small(2)], a("improper"));
    out.push(("list_improper", lst, true));
    out.push(("list_string", heap::make_bytelist(alloc, b"hello"), true));

    // 10. Heap binary (<= 64 bytes; verify word(0) == bit_size)
    let hbin = heap::make_binary(alloc, b"short_bin");
    assert_eq!(hbin.subtag(), abi::HDR_HEAP_BIN);
    assert_eq!(hbin.word(0), 9 * 8, "canonical HDR_HEAP_BIN word(0) must be bit_size");
    out.push(("heap_bin", hbin, true));

    // 11. Refc binary (> 64 bytes; verify canonical 2-word HDR_REFC_BIN)
    let rbytes: Vec<u8> = (0..256u16).map(|i| (i & 0xFF) as u8).collect();
    let rbin = heap::make_binary(alloc, &rbytes);
    assert_eq!(rbin.subtag(), abi::HDR_REFC_BIN);
    assert_eq!(rbin.arity(), 2, "canonical HDR_REFC_BIN must have arity 2");
    out.push(("refc_bin", rbin, true));

    // 12. Unaligned sub-binaries (bit_offset % 8 != 0 AND bit_size % 8 != 0)
    let src_bin = heap::make_binary(alloc, &[0b1011_0100, 0b1100_1010, 0b0111_0001]);
    let sub_unaligned_bits = heap::make_sub_binary(alloc, src_bin, 3, 11);
    assert_eq!(sub_unaligned_bits.subtag(), abi::HDR_SUB_BIN);
    out.push(("sub_bin_unaligned_bits", sub_unaligned_bits, true));
    let sub_unaligned_bytes = heap::make_sub_binary(alloc, src_bin, 5, 16);
    out.push(("sub_bin_unaligned_bytes", sub_unaligned_bytes, true));
    let sub_refc = heap::make_sub_binary(alloc, rbin, 13, 29);
    out.push(("sub_bin_refc_unaligned", sub_refc, true));

    // 13. Flat map (<= 32 keys, including N=15 and N=31!)
    let flat_pairs: Vec<(Eterm, Eterm)> = (0..15i64)
        .map(|i| (Eterm::small(i), Eterm::small(i * 10)))
        .collect();
    let fmap15 = map::from_pairs(alloc, &flat_pairs);
    assert_eq!(map::size(fmap15), 15);
    out.push(("flat_map_15", fmap15, true));

    let flat_pairs31: Vec<(Eterm, Eterm)> = (0..31i64)
        .map(|i| (Eterm::small(i), heap::make_binary(alloc, format!("v{i}").as_bytes())))
        .collect();
    let fmap31 = map::from_pairs(alloc, &flat_pairs31);
    assert_eq!(map::size(fmap31), 31);
    out.push(("flat_map_31", fmap31, true));

    // 14. HAMT map (> 32 keys: 64 keys)
    let hamt_pairs: Vec<(Eterm, Eterm)> = (0..64i64)
        .map(|i| (Eterm::small(i), Eterm::small(i * i)))
        .collect();
    let hmap = map::from_pairs(alloc, &hamt_pairs);
    assert_eq!(map::size(hmap), 64);
    assert!(map::flat_parts(hmap).is_none(), "64-key map must be HAMT");
    out.push(("hamt_map_64", hmap, true));

    // 15. Native record (0 fields & 3 fields)
    let rec0_id = record::register(a("ssot_mod"), a("empty_rec"), false, &[]);
    let rec0 = record::make(alloc, record::desc(rec0_id).unwrap(), &[]);
    out.push(("native_record_0", rec0, true));

    let rec3_id = record::register(
        a("ssot_mod"),
        a("point3"),
        true,
        &[a("x"), a("y"), a("label")],
    );
    let lbl = heap::make_binary(alloc, b"origin");
    let rec3 = record::make(
        alloc,
        record::desc(rec3_id).unwrap(),
        &[Eterm::small(10), Eterm::small(20), lbl],
    );
    out.push(("native_record_3", rec3, true));

    // 16. Closures (`HDR_FUN`: 0, 1, and 8 free vars)
    let fe0 = static_fun_entry("ssot_fun_mod", 1, 0, 1, 0x1111);
    let fun0 = heap::make_fun(alloc, fe0, &[]);
    out.push(("fun_0free", fun0, true));

    let fe1 = static_fun_entry("ssot_fun_mod", 2, 1, 2, 0x2222);
    let fv1 = heap::make_binary(alloc, b"captured_bin");
    let fun1 = heap::make_fun(alloc, fe1, &[fv1]);
    out.push(("fun_1free", fun1, true));

    let fe8 = static_fun_entry("ssot_fun_mod", 0, 8, 3, 0x3333);
    let fvs8: Vec<Eterm> = (0..8i64)
        .map(|i| heap::make_tuple(alloc, &[a("fv"), Eterm::small(i)]))
        .collect();
    let fun8 = heap::make_fun(alloc, fe8, &fvs8);
    out.push(("fun_8free", fun8, true));

    // 17. Export fun
    let exp = heap::make_export(alloc, a("lists"), a("map"), 2);
    out.push(("export_fun", exp, true));

    out
}

#[test]
fn ssot_full_type_matrix_six_pipelines() {
    let mut src = HeapFrag::new();
    let items = build_all_types(&mut src);

    let owner = nh::local_pid(9001);
    let ets_set = ets::new_table(
        a("ssot_matrix_set").0,
        TableOpts {
            ty: TableType::Set,
            ..Default::default()
        },
        owner,
    )
    .unwrap();
    let ets_os = ets::new_table(
        a("ssot_matrix_os").0,
        TableOpts {
            ty: TableType::OrderedSet,
            ..Default::default()
        },
        owner,
    )
    .unwrap();

    for (idx, &(label, orig, etf_exact)) in items.iter().enumerate() {
        // Pipeline 1: nif_bridge `to_nif` -> `from_nif`
        let mut nh = NHeap::new();
        let on_nif = to_nif(orig, &mut nh);
        let mut dst_frag = HeapFrag::new();
        let back_rt = from_nif(on_nif, &mut dst_frag);
        assert!(
            term::eq_exact(orig, back_rt),
            "[{label}] to_nif/from_nif mismatch: {orig} vs {back_rt}"
        );
        assert_eq!(
            term::hash_term(orig, 0),
            term::hash_term(back_rt, 0),
            "[{label}] hash mismatch after nif_bridge roundtrip"
        );
        assert_eq!(
            term::hash_term(orig, 7),
            nh::hash_exact(on_nif, 7),
            "[{label}] term::hash_term vs nh::hash_exact mismatch"
        );

        // Pipeline 2: Deep copy (`heap::copy_term` & `OwnedTerm`)
        let (copied, _cfrag) = heap::copy_to_frag(orig);
        assert!(term::eq_exact(orig, copied), "[{label}] heap::copy_to_frag mismatch");
        let owned = OwnedTerm::new(on_nif);
        assert!(
            nh::eq_exact(owned.term(), on_nif),
            "[{label}] OwnedTerm::new mismatch"
        );
        assert!(
            term::eq_exact(Eterm(owned.term()), orig),
            "[{label}] OwnedTerm vs Eterm layout mismatch"
        );

        // Pipeline 3: ETS `insert` <-> `lookup` (both `set` and `ordered_set`)
        let key = nh::small(idx as i64);
        let rec_obj = nh.tuple(&[key, on_nif]);
        ets_set.insert(owner, &[rec_obj]).unwrap();
        ets_os.insert(owner, &[rec_obj]).unwrap();
        let mut out_h = NHeap::new();
        let got_set = ets_set.lookup(owner, key, &mut out_h).unwrap();
        let got_os = ets_os.lookup(owner, key, &mut out_h).unwrap();
        assert_eq!(got_set.len(), 1, "[{label}] ETS set lookup failed");
        assert_eq!(got_os.len(), 1, "[{label}] ETS ordered_set lookup failed");
        let v_set = nh::tuple_elems(got_set[0]).unwrap()[1];
        let v_os = nh::tuple_elems(got_os[0]).unwrap()[1];
        assert!(
            term::eq_exact(Eterm(v_set), orig),
            "[{label}] ETS set value mismatch: {} vs {orig}",
            Eterm(v_set)
        );
        assert!(
            term::eq_exact(Eterm(v_os), orig),
            "[{label}] ETS ordered_set value mismatch"
        );

        // Pipeline 4: ETF `term_to_binary` <-> `binary_to_term` (raw + compressed)
        let enc = etf::encode(orig.0).unwrap_or_else(|e| panic!("[{label}] etf::encode: {e}"));
        let mut dec_h = NHeap::new();
        let dec = etf::decode(&enc, &mut dec_h)
            .unwrap_or_else(|e| panic!("[{label}] etf::decode: {e}"));
        let enc_z = etf::encode_with(
            orig.0,
            EncodeOpts {
                compressed: true,
                ..Default::default()
            },
        )
        .unwrap();
        let dec_z = etf::decode(&enc_z, &mut dec_h).unwrap();
        if etf_exact {
            assert!(
                term::eq_exact(Eterm(dec), orig),
                "[{label}] ETF roundtrip mismatch: {} vs {orig}",
                Eterm(dec)
            );
            assert!(
                term::eq_exact(Eterm(dec_z), orig),
                "[{label}] compressed ETF roundtrip mismatch"
            );
            assert_eq!(
                term::hash_term(Eterm(dec), 42),
                term::hash_term(orig, 42),
                "[{label}] hash mismatch after ETF roundtrip"
            );
        } else {
            // Magic resource encodes as opaque ref.
            assert!(Eterm(dec).is_ref(), "[{label}] resource ETF did not decode as ref");
        }
    }

    // Pipeline 5: Real per-process GC survival (minor + major fullsweep) for EVERY type!
    let mut proc = new_test_proc(100);
    let mut gc_items = Vec::new();
    for &(label, orig, _) in &items {
        let on_proc = heap::copy_term(orig, &mut proc);
        proc.roots.push(on_proc);
        gc_items.push((label, orig));
    }
    gc::collect(&mut proc, 0, false); // minor GC
    gc::collect(&mut proc, 0, false); // second minor GC (promotes to old heap)
    gc::collect(&mut proc, 0, true); // major fullsweep GC
    for (i, &(label, orig)) in gc_items.iter().enumerate() {
        let survived = proc.roots[i];
        assert!(
            term::eq_exact(survived, orig),
            "[{label}] term corrupted by GC: {survived} vs {orig}"
        );
        assert_eq!(
            term::hash_term(survived, 0),
            term::hash_term(orig, 0),
            "[{label}] hash changed after GC"
        );
    }

    // Pipeline 6: Total-order reflexivity, antisymmetry & `term::cmp` == `nh::compare`
    for &(_, a_t, _) in &items {
        assert_eq!(term::cmp(a_t, a_t), Ordering::Equal);
        assert_eq!(term::cmp_exact(a_t, a_t), Ordering::Equal);
        for &(_, b_t, _) in &items {
            let ab = term::cmp(a_t, b_t);
            let ba = term::cmp(b_t, a_t);
            assert_eq!(ab, ba.reverse(), "cmp not antisymmetric: {a_t} vs {b_t}");
            assert_eq!(ab, nh::compare(a_t.0, b_t.0));
            let abe = term::cmp_exact(a_t, b_t);
            let bae = term::cmp_exact(b_t, a_t);
            assert_eq!(abe, bae.reverse(), "cmp_exact not antisymmetric: {a_t} vs {b_t}");
            assert_eq!(abe, nh::compare_exact(a_t.0, b_t.0));
        }
    }

    // Cleanup ETS tables & verify resource destructor fires once everything referencing it drops.
    let drops_before = MATRIX_RES_DROPS.load(AO::SeqCst);
    ets::delete_table(&ets_set, owner).unwrap();
    ets::delete_table(&ets_os, owner).unwrap();
    drop(ets_set);
    drop(ets_os);
    drop(proc);
    drop(src);
    assert_eq!(
        MATRIX_RES_DROPS.load(AO::SeqCst),
        drops_before + 1,
        "magic resource destructor must fire exactly once after ETS + GC + HeapFrag drop"
    );
}

#[test]
fn unknown_remote_fun_etf_decodes_to_safe_canonical_fun() {
    // Craft a synthetic OTP 29 NEW_FUN_EXT from an unknown remote module (with 2 free vars).
    let mut h = NHeap::new();
    let uniq = [0xAAu8; 16];
    let pid = nh::local_pid(1);
    let fv0 = h.binary(b"free_var_0");
    let fv1 = nh::small(999);
    let remote = h.fun(
        2,
        uniq,
        7,
        nh::mk_atom("unknown_remote_mod"),
        nh::small(7),
        nh::small(12345),
        pid,
        &[fv0, fv1],
    );
    let et = Eterm(remote);
    assert!(et.is_fun());
    assert_eq!(et.subtag(), abi::HDR_FUN);
    assert_eq!(et.arity(), 3, "HDR_FUN with 2 free vars must have arity 1 + 2 = 3");
    // Encode -> decode roundtrip preserves exact equality and valid FunEntry pointer.
    let bytes = etf::encode(remote).unwrap();
    let mut h2 = NHeap::new();
    let back = etf::decode(&bytes, &mut h2).unwrap();
    assert!(term::eq_exact(Eterm(back), et));
    assert_eq!(term::hash_term(Eterm(back), 0), term::hash_term(et, 0));
    // Re-encoding produces the exact same bytes (original uniq preserved).
    assert_eq!(etf::encode(back).unwrap(), bytes);
    // Survives GC without crashing.
    let mut proc = new_test_proc(101);
    let on_proc = from_nif(back, &mut proc);
    proc.roots.push(on_proc);
    gc::collect(&mut proc, 0, true);
    assert!(term::eq_exact(proc.roots[0], et));
}

#[test]
fn deep_200k_left_nested_list_and_tuple_zero_stack_overflow() {
    const DEPTH: usize = 200_000;
    let mut frag = HeapFrag::new();

    // 1. 200,000-deep left-nested list: `[[[[0], 1], 2], ...]`
    let mut left_list = Eterm::small(0);
    for i in 1..=DEPTH as i64 {
        let tail = heap::make_cons(&mut frag, Eterm::small(i), Eterm::NIL);
        left_list = heap::make_cons(&mut frag, left_list, tail);
    }

    // `term_to_binary` <-> `binary_to_term`
    let enc_list = etf::encode(left_list.0).unwrap();
    let mut dec_h = NHeap::new();
    let dec_list = etf::decode(&enc_list, &mut dec_h).unwrap();
    assert!(term::eq_exact(left_list, Eterm(dec_list)));
    assert_eq!(term::cmp(left_list, Eterm(dec_list)), Ordering::Equal);
    assert_eq!(
        term::hash_term(left_list, 0),
        term::hash_term(Eterm(dec_list), 0)
    );

    // `copy_term` + ETS `insert` / `lookup`
    let (copied_list, _cfrag) = heap::copy_to_frag(left_list);
    assert!(term::eq_exact(left_list, copied_list));
    let owner = nh::local_pid(9002);
    let tab = ets::new_table(a("ssot_deep_tab").0, TableOpts::default(), owner).unwrap();
    let row = dec_h.tuple(&[nh::small(1), dec_list]);
    tab.insert(owner, &[row]).unwrap();
    let mut out_h = NHeap::new();
    let got = tab.lookup(owner, nh::small(1), &mut out_h).unwrap();
    assert!(term::eq_exact(
        Eterm(nh::tuple_elems(got[0]).unwrap()[1]),
        left_list
    ));

    // 2. A distinct boxed sibling at each level forces the tuple comparison
    // to spill pending work and then drain it when comparing the equal copy.
    let sibling = heap::make_float(&mut frag, 1.25);
    let mut deep_tup = Eterm::small(42);
    let mut deep_tup_bigger = Eterm::small(43);
    for _ in 0..DEPTH {
        deep_tup = heap::make_tuple(&mut frag, &[deep_tup, sibling]);
        deep_tup_bigger = heap::make_tuple(&mut frag, &[deep_tup_bigger, sibling]);
    }
    assert_eq!(term::cmp(deep_tup, deep_tup_bigger), Ordering::Less);
    assert!(term::eq_exact(deep_tup, deep_tup));
    let enc_tup = etf::encode(deep_tup.0).unwrap();
    let mut dec_h2 = NHeap::new();
    let dec_tup = etf::decode(&enc_tup, &mut dec_h2).unwrap();
    assert!(term::eq_exact(deep_tup, Eterm(dec_tup)));
    assert_eq!(term::cmp(deep_tup, Eterm(dec_tup)), Ordering::Equal);
    assert_eq!(
        term::hash_term(deep_tup, 123),
        term::hash_term(Eterm(dec_tup), 123)
    );
    let (copied_tup, _cfrag2) = heap::copy_to_frag(deep_tup);
    assert!(term::eq_exact(deep_tup, copied_tup));

    ets::delete_table(&tab, owner).unwrap();
}

#[test]
fn binary_bs_create_checked_arithmetic_no_panic() {
    let mut frag = HeapFrag::new();
    let bin = heap::make_binary(&mut frag, b"abcd");
    let bad_cases = [
        // Negative size with unit 8 (previously panicked on `(-1i64 as u64) * 8`)
        BsSegment {
            kind: BS_INTEGER,
            flags: 0,
            value: Eterm::small(1).0,
            size: Eterm::small(-1).0,
            unit: 8,
            _pad: 0,
        },
        BsSegment {
            kind: BS_BINARY,
            flags: 0,
            value: bin.0,
            size: Eterm::small(-1).0,
            unit: 8,
            _pad: 0,
        },
        BsSegment {
            kind: BS_FLOAT,
            flags: 0,
            value: heap::make_float(&mut frag, 1.5).0,
            size: Eterm::small(-64).0,
            unit: 1,
            _pad: 0,
        },
        BsSegment {
            kind: BS_INTEGER,
            flags: 0,
            value: Eterm::small(1).0,
            size: Eterm::small(term::MIN_SMALL).0,
            unit: 256,
            _pad: 0,
        },
        // Positive `size * unit` u64 overflow
        BsSegment {
            kind: BS_INTEGER,
            flags: 0,
            value: Eterm::small(1).0,
            size: Eterm::small(term::MAX_SMALL).0,
            unit: 256,
            _pad: 0,
        },
        BsSegment {
            kind: BS_BINARY,
            flags: 0,
            value: bin.0,
            size: Eterm::small(term::MAX_SMALL).0,
            unit: 256,
            _pad: 0,
        },
        // Huge non-overflowing bit size that would OOM
        BsSegment {
            kind: BS_INTEGER,
            flags: 0,
            value: Eterm::small(1).0,
            size: Eterm::small(1 << 40).0,
            unit: 8,
            _pad: 0,
        },
    ];
    for seg in bad_cases {
        // A positive size whose bits with the unit are not a signed 64-bit number is
        // `system_limit`, as in OTP (`<<B:(1 bsl 58)/binary-unit:32>>`); every other bad size
        // is `badarg`.
        let overflows = Eterm(seg.size).as_small().is_some_and(|n| {
            n > 0 && (n as u64).checked_mul(u64::from(seg.unit)).is_none_or(|bits| bits > i64::MAX as u64)
        });
        let want = if overflows { BsError::SystemLimit } else { BsError::BadArg };
        assert_eq!(bs_create(&mut frag, &[seg]), Err(want), "seg={seg:?}");
    }
    // Sanity: zero-size segment still succeeds.
    let zero_seg = BsSegment {
        kind: BS_INTEGER,
        flags: 0,
        value: Eterm::small(42).0,
        size: Eterm::small(0).0,
        unit: 8,
        _pad: 0,
    };
    let empty = bs_create(&mut frag, &[zero_seg]).unwrap();
    assert_eq!(binary::bit_size(empty), 0);
}

#[test]
fn float_short_matches_otp29_across_powers_of_two_and_midpoints() {
    let erl = std::env::var_os("PATH").and_then(|paths| {
        std::env::split_paths(&paths)
            .map(|d| d.join("erl"))
            .find(|p| p.is_file())
    });
    let Some(erl) = erl else {
        eprintln!("SKIP: `erl` not on PATH");
        return;
    };

    // Build a comprehensive list of f64 bit patterns:
    // - All 2098 exact powers of two (2^-1074 .. 2^1023)
    // - Selected 3*2^k, 5*2^k, subnormals, extremes, and decimal midpoints
    let mut bits_list: Vec<u64> = Vec::with_capacity(2500);
    // Subnormal powers of two: 2^-1074 .. 2^-1023
    for shift in 0..52u32 {
        bits_list.push(1u64 << shift);
    }
    // Normal powers of two: 2^-1022 .. 2^1023
    for exp in 1..2047u64 {
        bits_list.push(exp << 52);
    }
    // Near-boundary normal/subnormal & 3*2^k / 5*2^k / 7*2^k / max / min values
    for exp in [0u64, 1, 2, 100, 990, 998, 999, 1000, 1022, 1023, 1024, 1075, 1076, 1077, 2046] {
        for frac in [0u64, 1, 2, 3, (1 << 51), (1 << 51) | 1, (1 << 52) - 2, (1 << 52) - 1] {
            let b = (exp << 52) | frac;
            if b != 0 {
                bits_list.push(b);
            }
        }
    }
    bits_list.sort_unstable();
    bits_list.dedup();

    let hex_list: Vec<String> = bits_list.iter().map(|b| format!("16#{b:016X}")).collect();
    let eval = format!(
        "lists:foreach(fun(B) -> <<F/float>> = <<B:64/unsigned>>, io:format(\"~16.16.0B ~s~n\", [B, float_to_list(F, [short])]) end, [{}]), halt().",
        hex_list.join(",")
    );
    let out = Command::new(erl)
        .args(["-noshell", "-eval", &eval])
        .output()
        .expect("run erl");
    assert!(out.status.success(), "erl failed: {}", String::from_utf8_lossy(&out.stderr));
    let stdout = String::from_utf8_lossy(&out.stdout);
    let mut checked = 0usize;
    for line in stdout.lines() {
        let Some((hex, otp_str)) = line.split_once(' ') else {
            continue;
        };
        if hex.len() != 16 || !hex.chars().all(|c| c.is_ascii_hexdigit()) {
            continue;
        }
        let b = u64::from_str_radix(hex, 16).unwrap();
        let f = f64::from_bits(b);
        let mut buffer = [0; float_fmt::FBUF];
        let ours = float_fmt::format(f, float_fmt::FloatFormat::Short, &mut buffer).unwrap();
        assert_eq!(
            core::str::from_utf8(ours).unwrap(),
            otp_str,
            "short float mismatch for bits=0x{b:016X} ({f:e})"
        );
        checked += 1;
    }
    assert_eq!(checked, bits_list.len(), "expected all {} floats checked", bits_list.len());
}

#[test]
fn make_fun_captures_in_register_order_across_banks() {
    use beamc_core::abi::{CTX_X_MAX_ARGS, CTX_X_REG_COUNT};

    let mut process = new_test_proc(137);
    for index in 0..CTX_X_MAX_ARGS {
        process.set_x(index, Eterm::small(index as i64 - 91));
    }
    for count in [0, 1, CTX_X_REG_COUNT, CTX_X_REG_COUNT + 1, CTX_X_MAX_ARGS] {
        let fun = Eterm(unsafe {
            beamrt::exports::beamrt_make_fun(
                process.ctx_ptr(),
                dummy_fun_entry as *const () as u64,
                0,
                count as u64,
            )
        });
        assert!(fun.is_fun());
        assert_eq!(fun.arity(), 1 + count);
        for index in 0..count {
            assert_eq!(fun.word_term(1 + index), Eterm::small(index as i64 - 91));
        }
    }
}
