//! Track 1 (opus-frontend) tests: OTP 29 `.beam` decoder/validator and BEAM -> CoreSSA lifter.
//!
//! Real OTP 29 fixtures live in `tests/fixtures/` (workspace root: `arith`, `data_ops`,
//! `proc_ring`, `native_rec`) and `crates/beamc-core/tests/fixtures/` (`features`, zlib /
//! legacy-atom variants, a two-module closed world and inflate vectors).
//!
//! Whole-OTP test: `otp_corpus_decode_and_lift` decodes every `.beam` of an OTP 29.1.2
//! installation (`BEAMC_OTP29`, or the shelf cache) and lifts all of them as one closed-world
//! program.

#[path = "../../beamc-driver/tests/common/otp29.rs"]
mod otp29;

use beamc_core::abi;
use beamc_core::beam::etf::{decode_etf, EtfNode};
use beamc_core::beam::inflate::zlib_decompress;
use beamc_core::encode::verify::inflate::inflate_zlib;
use beamc_core::beam::opcodes::{self, OPCODES};
use beamc_core::beam::{decode_module, BeamArg, BeamInstr, BeamModule, BeamProgram};
use beamc_core::ssa::{
    lift_program, verify_function, BlockId, CallConv, FuncId, LitNode, PrimOp, RecordName, RecordRef, SsaBlock,
    SsaFunction, SsaInstr, SsaProgram, SsaTerm, ValId, ValType, WELL_KNOWN_ATOM_NAMES,
};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

const FIXTURES: [&str; 4] = ["arith", "data_ops", "proc_ring", "native_rec"];

fn root_fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures")
        .join(format!("{name}.beam"))
}

fn local_fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures")
        .join(name)
}

fn load(path: &Path) -> BeamModule {
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    decode_module(&bytes).unwrap_or_else(|e| panic!("{}: {e:?}", path.display()))
}

fn lift(mods: Vec<BeamModule>) -> SsaProgram {
    lift_program(&BeamProgram { modules: mods }).unwrap_or_else(|e| panic!("lift failed: {e:?}"))
}

fn atom(p: &SsaProgram, name: &str) -> u32 {
    p.atom_table
        .iter()
        .position(|a| a == name)
        .unwrap_or_else(|| panic!("atom {name} missing")) as u32
}

fn func<'a>(p: &'a SsaProgram, module: &str, name: &str, arity: u16) -> &'a SsaFunction {
    let (m, f) = (atom(p, module), atom(p, name));
    p.functions
        .iter()
        .find(|x| x.mod_atom == m && x.fun_atom == f && x.arity == arity)
        .unwrap_or_else(|| panic!("{module}:{name}/{arity} missing"))
}

fn instrs(f: &SsaFunction) -> impl Iterator<Item = &SsaInstr> {
    f.blocks.iter().flat_map(|b| b.instrs.iter())
}

fn has_prim(f: &SsaFunction, pred: fn(&PrimOp) -> bool) -> bool {
    instrs(f).any(|i| matches!(i, SsaInstr::Prim { op, .. } if pred(op)))
}

fn exports_of(m: &BeamModule) -> BTreeSet<String> {
    m.exports
        .iter()
        .map(|e| format!("{}/{}", m.atoms[e.fun_atom as usize], e.arity))
        .collect()
}

fn instr_kind(i: &SsaInstr) -> String {
    match i {
        SsaInstr::Prim { op, .. } => format!(
            "Prim::{}",
            format!("{op:?}").split(['(', ' ', '{']).next().unwrap()
        ),
        _ => format!("{i:?}")
            .split(['(', ' ', '{'])
            .next()
            .unwrap()
            .to_string(),
    }
}

fn term_kind(t: &SsaTerm) -> String {
    format!("{t:?}")
        .split(['(', ' ', '{'])
        .next()
        .unwrap()
        .to_string()
}

#[test]
fn lift_guard_bif_failure_uses_proven_operand_types() {
    let mut module = load(&local_fixture("guard_types.beam"));
    let ssa = lift(vec![module.clone()]);
    for (name, bif) in [("guarded", "is_map_key"), ("guarded_size", "tuple_size")] {
        let function = func(&ssa, &module.name, name, 1);
        assert!(instrs(function).any(|ins| matches!(ins,
            SsaInstr::CallBif { fun_atom, exc: None, .. } if *fun_atom == atom(&ssa, bif)
        )));
    }

    // The failed type test reaches the same block without proving the map type.
    let mut joined = module.clone();
    let guard = joined
        .code
        .iter_mut()
        .find(|i| i.opcode == opcodes::OP_IS_MAP)
        .unwrap();
    guard.args[0] = BeamArg::Label(3);
    let err = lift_program(&BeamProgram { modules: vec![joined] }).unwrap_err();
    assert_eq!(err.stage, "ssa_lift");
    assert!(err.message.contains("register undefined on edge"));

    // An overwrite between the branch's type test and its BIF makes the
    // failure edge reachable. Its destination still reads undefined x1.
    let bif = module
        .code
        .iter()
        .position(|i| i.opcode == opcodes::OP_BIF2)
        .unwrap();
    module.code.insert(
        bif,
        BeamInstr {
            opcode: opcodes::OP_MOVE,
            args: vec![BeamArg::Nil, BeamArg::XReg(0)],
        },
    );
    let err = lift_program(&BeamProgram { modules: vec![module] }).unwrap_err();
    assert_eq!(err.stage, "ssa_lift");
    assert!(err.message.contains("register undefined on edge"));
}

// ---------------------------------------------------------------------------------- decoder

#[test]
fn decode_real_otp29_fixtures() {
    let expect: [(&str, &[&str]); 4] = [
        (
            "arith",
            &[
                "add/2",
                "fib/1",
                "sum_loop/2",
                "fact/1",
                "module_info/0",
                "module_info/1",
            ],
        ),
        (
            "data_ops",
            &[
                "tuple_ok/1",
                "list_sum/1",
                "map_inc/2",
                "bin_u32_sum/1",
                "try_div/2",
                "module_info/0",
                "module_info/1",
            ],
        ),
        (
            "proc_ring",
            &["ping_pong/1", "ring/2", "module_info/0", "module_info/1"],
        ),
        (
            "native_rec",
            &[
                "new_point/2",
                "move_x/2",
                "get_x/1",
                "module_info/0",
                "module_info/1",
            ],
        ),
    ];
    for (name, exps) in expect {
        let m = load(&root_fixture(name));
        assert_eq!(m.name, name);
        assert_eq!(m.atoms[0], name);
        assert_eq!(m.code_format, 0);
        assert_eq!(m.code.last().unwrap().opcode, opcodes::OP_INT_CODE_END);
        let fi = m
            .code
            .iter()
            .filter(|i| i.opcode == opcodes::OP_FUNC_INFO)
            .count() as u32;
        assert_eq!(fi, m.function_count);
        assert!(m.max_opcode <= opcodes::MAX_GENERIC_OPCODE);
        let want: BTreeSet<String> = exps.iter().map(|s| s.to_string()).collect();
        assert_eq!(exports_of(&m), want, "{name} exports");
        // Every literal is valid ETF; every line index resolves.
        for l in &m.literals {
            decode_etf(l).unwrap();
        }
        assert!(!m.lines.is_empty() && m.lines[0].line == 0);
        let mut hist: BTreeMap<&str, usize> = BTreeMap::new();
        for i in &m.code {
            *hist.entry(OPCODES[i.opcode as usize].name).or_default() += 1;
        }
        eprintln!(
            "[decode] {name}: {} instrs, {} distinct opcodes, {} labels, {} funcs, {} atoms, {} imports, {} exports, {} lambdas, {} literals, {} records, {} lines; opcodes={:?}",
            m.code.len(),
            hist.len(),
            m.label_count,
            m.function_count,
            m.atoms.len(),
            m.imports.len(),
            m.exports.len(),
            m.funs.len(),
            m.literals.len(),
            m.records.len(),
            m.lines.len() - 1,
            hist
        );
    }
}

#[test]
fn on_load_marker_registers_the_function_in_the_startup_table() {
    let module = load(&local_fixture("on_load_code.beam"));
    let (fun, arity) = module.on_load.expect("decode the Code on_load marker");
    assert_eq!((module.atoms[fun as usize].as_str(), arity), ("init", 0));

    let program = lift(vec![module]);
    assert_eq!(
        program.on_load,
        [func(&program, "on_load_code", "init", 0).id]
    );
}

#[test]
fn native_record_recs_chunk_eep79() {
    let m = load(&root_fixture("native_rec"));
    assert_eq!(m.records.len(), 1);
    let r = &m.records[0];
    assert_eq!(m.atoms[r.name_atom as usize], "point");
    assert!(!r.exported);
    let fields: Vec<&str> = r
        .field_atoms
        .iter()
        .map(|a| m.atoms[*a as usize].as_str())
        .collect();
    assert_eq!(fields, ["x", "y"]);
    assert_eq!(
        r.field_defaults,
        vec![Some(BeamArg::LiteralInt(0)), Some(BeamArg::LiteralInt(0))]
    );
    let ops: BTreeSet<u16> = m.code.iter().map(|i| i.opcode).collect();
    for op in [
        opcodes::OP_PUT_RECORD,
        opcodes::OP_GET_RECORD_ELEMENTS,
        opcodes::OP_IS_NATIVE_RECORD,
        opcodes::OP_IS_ANY_NATIVE_RECORD,
    ] {
        assert!(ops.contains(&op), "missing {}", OPCODES[op as usize].name);
    }
}

#[test]
fn data_ops_literal_table() {
    let m = load(&root_fixture("data_ops"));
    let found = m.literals.iter().any(|l| {
        let t = decode_etf(l).unwrap();
        match &t.nodes[t.root as usize] {
            EtfNode::Tuple(el) if el.len() == 2 => {
                t.nodes[el[0] as usize] == EtfNode::Atom("error".into())
                    && t.nodes[el[1] as usize] == EtfNode::Atom("div_by_zero".into())
            }
            _ => false,
        }
    });
    assert!(found, "{{error, div_by_zero}} literal not found");
}

#[test]
fn proc_ring_lambda_table() {
    let m = load(&root_fixture("proc_ring"));
    assert_eq!(m.funs.len(), 3);
    for f in &m.funs {
        assert!(m.atoms[f.fun_atom as usize].starts_with('-'));
        assert!(f.num_free <= f.arity);
    }
    assert!(m.code.iter().any(|i| i.opcode == opcodes::OP_MAKE_FUN3));
    assert!(m.code.iter().any(|i| i.opcode == opcodes::OP_LOOP_REC));
}

#[test]
fn zlib_literal_chunk_matches_uncompressed() {
    let plain = load(&local_fixture("features.beam"));
    let bytes = std::fs::read(local_fixture("features_zlib.beam")).unwrap();
    // The LitT chunk really is zlib-compressed (non-zero uncompressed-size word).
    let pos = bytes.windows(4).position(|w| w == b"LitT").unwrap();
    let usize_word = u32::from_be_bytes(bytes[pos + 8..pos + 12].try_into().unwrap());
    assert!(usize_word > 0);
    let z = decode_module(&bytes).unwrap();
    assert!(!z.literals.is_empty());
    assert_eq!(z.literals, plain.literals);
    assert_eq!(z.code, plain.code);
}

#[test]
fn legacy_atom_tables() {
    let plain = load(&local_fixture("features.beam"));
    // OTP <= 27 AtU8 (positive count, one length byte per atom).
    let mut bytes = std::fs::read(local_fixture("features_oldatoms.beam")).unwrap();
    let old = decode_module(&bytes).unwrap();
    assert_eq!(old.atoms, plain.atoms);
    // Pre-OTP 20 latin-1 `Atom` chunk: same layout, different chunk id.
    let pos = bytes.windows(4).position(|w| w == b"AtU8").unwrap();
    bytes[pos..pos + 4].copy_from_slice(b"Atom");
    let latin = decode_module(&bytes).unwrap();
    assert_eq!(latin.atoms, plain.atoms);
}

fn inflate_plain(n: usize) -> Vec<u8> {
    let text = b"beamc-inflate ";
    let mut out = Vec::with_capacity(n);
    let mut x: u64 = 12345;
    for i in 0..n {
        x = (x.wrapping_mul(1103515245) + 12345) & 0x7fff_ffff;
        out.push(if !(x >> 16).is_multiple_of(4) {
            text[i % 14]
        } else {
            ((x >> 8) & 0xff) as u8
        });
    }
    out
}

#[test]
fn inflate_stored_fixed_dynamic_blocks() {
    let plain = inflate_plain(5000);
    for (file, len) in [
        ("inflate_stored.zz", 300),
        ("inflate_fixed.zz", 300),
        ("inflate_dynamic.zz", 5000),
    ] {
        let z = std::fs::read(local_fixture(file)).unwrap();
        let out = zlib_decompress(&z, len).unwrap_or_else(|e| panic!("{file}: {e:?}"));
        assert_eq!(out, plain[..len], "{file}");
        // Verify-side bounded interface agrees on exact length and accepts larger max_out.
        assert_eq!(inflate_zlib(&z, len).as_deref(), Some(&plain[..len]), "{file}");
        assert_eq!(inflate_zlib(&z, len + 64).as_deref(), Some(&plain[..len]), "{file}");
        // BEAM LitT interface requires exact length: larger declared size is rejected.
        let bigger_err = zlib_decompress(&z, len + 1).unwrap_err();
        assert_eq!(bigger_err.stage, "beam_inflate", "{file}");
        // Wrong declared size, corrupted checksum, truncation, and trailing bytes are rejected.
        assert_eq!(zlib_decompress(&z, len - 1).unwrap_err().stage, "beam_inflate");
        assert_eq!(inflate_zlib(&z, len - 1), None);
        let mut bad = z.clone();
        let n = bad.len();
        bad[n - 1] ^= 1;
        assert_eq!(zlib_decompress(&bad, len).unwrap_err().stage, "beam_inflate");
        assert_eq!(inflate_zlib(&bad, len), None);
        assert_eq!(zlib_decompress(&z[..z.len() / 2], len).unwrap_err().stage, "beam_inflate");
        assert_eq!(inflate_zlib(&z[..z.len() / 2], len), None);
        // Trailing bytes after Adler-32: BEAM keeps accepting them; Verify rejects them.
        let mut trailing = z.clone();
        trailing.push(0);
        assert_eq!(zlib_decompress(&trailing, len).unwrap(), plain[..len], "{file}");
        assert_eq!(inflate_zlib(&trailing, len), None, "{file}");
    }
}

#[test]
fn inflate_protocol_contracts_and_real_litt_fixture() {
    // Empty zlib stream: fixed empty block + Adler-32(b"") = 1.
    let empty_z = [0x78u8, 0x9c, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01];
    assert_eq!(zlib_decompress(&empty_z, 0).unwrap(), b"");
    assert_eq!(inflate_zlib(&empty_z, 0).as_deref(), Some(&[][..]));
    assert_eq!(inflate_zlib(&empty_z, 16).as_deref(), Some(&[][..]));
    assert_eq!(zlib_decompress(&empty_z, 1).unwrap_err().stage, "beam_inflate");

    // RFC 1950 header rejections (short, bad CM, CINFO > 7, bad FCHECK, FDICT preset dict).
    let bad_headers: [&[u8]; 5] = [
        &[0x78, 0x9c, 0x03, 0x00, 0x00],
        &[0x79, 0x9b, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01],
        &[0x88, 0x9c, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01],
        &[0x78, 0x9d, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01],
        &[0x78, 0xbb, 0x00, 0x00, 0x00, 0x01, 0x03, 0x00, 0x00, 0x00, 0x00, 0x01],
    ];
    for bad in bad_headers {
        assert_eq!(inflate_zlib(bad, 64), None);
        assert_eq!(zlib_decompress(bad, 0).unwrap_err().stage, "beam_inflate");
    }

    // Real OTP compressed LitT chunk from features_zlib.beam.
    let beam = std::fs::read(local_fixture("features_zlib.beam")).unwrap();
    let pos = beam.windows(4).position(|w| w == b"LitT").unwrap();
    let chunk_len = u32::from_be_bytes(beam[pos + 4..pos + 8].try_into().unwrap()) as usize;
    let payload = &beam[pos + 8..pos + 8 + chunk_len];
    let expected_len = u32::from_be_bytes(payload[0..4].try_into().unwrap()) as usize;
    let stream = &payload[4..];
    assert!(expected_len > 0);
    let via_beam = zlib_decompress(stream, expected_len).unwrap();
    let via_verify = inflate_zlib(stream, expected_len).unwrap();
    assert_eq!(via_beam, via_verify);
    assert_eq!(inflate_zlib(stream, expected_len + 32).as_deref(), Some(via_beam.as_slice()));
    assert_eq!(zlib_decompress(stream, expected_len + 1).unwrap_err().stage, "beam_inflate");
    assert_eq!(zlib_decompress(stream, expected_len - 1).unwrap_err().stage, "beam_inflate");
    assert_eq!(inflate_zlib(stream, expected_len - 1), None);
    // Trailing byte after Adler-32 in LitT: BEAM remains compatible; Verify rejects it.
    let mut with_trailing = payload.to_vec();
    with_trailing.push(0);
    assert_eq!(zlib_decompress(&with_trailing[4..], expected_len).unwrap(), via_beam);
    assert_eq!(inflate_zlib(&with_trailing[4..], expected_len), None);
    let orig = decode_module(&beam).unwrap();
    let with_pad = decode_module(&replace_chunk(&beam, b"LitT", Some(&with_trailing))).unwrap();
    assert_eq!(with_pad.literals, orig.literals);
}

#[test]
fn rejects_malformed_modules() {
    let good = std::fs::read(root_fixture("arith")).unwrap();
    assert!(decode_module(b"").is_err());
    assert!(decode_module(b"FOR1\0\0\0\x04BEAX").is_err());
    let mut bad_size = good.clone();
    bad_size[4..8].copy_from_slice(&u32::MAX.to_be_bytes());
    assert!(decode_module(&bad_size).is_err());
    // Corrupt the first opcode after the Code header into an unknown opcode (250).
    let code = good.windows(4).position(|w| w == b"Code").unwrap();
    let mut bad_op = good.clone();
    bad_op[code + 8 + 20] = 250;
    let e = decode_module(&bad_op).unwrap_err();
    assert_eq!(e.stage, "beam_decode");
    // Remove the Code chunk id -> missing chunk.
    let mut no_code = good.clone();
    no_code[code..code + 4].copy_from_slice(b"Xode");
    assert!(decode_module(&no_code).is_err());
    // A label reference to an undefined label must be rejected by the validator.
    let m = decode_module(&good).unwrap();
    let mut m2 = m.clone();
    let j = m2
        .code
        .iter()
        .position(|i| i.opcode == opcodes::OP_CALL_ONLY || i.opcode == opcodes::OP_CALL_LAST)
        .unwrap();
    m2.code[j].args[1] = BeamArg::Label(m2.label_count + 5);
    assert!(lift_program(&BeamProgram { modules: vec![m2] }).is_err());
}

#[test]
fn malformed_inputs_never_panic() {
    let mut decoded_ok = 0usize;
    let mut rejected = 0usize;
    for name in FIXTURES {
        let good = std::fs::read(root_fixture(name)).unwrap();
        let mut cases: Vec<Vec<u8>> = Vec::new();
        for cut in (0..good.len()).step_by(7) {
            cases.push(good[..cut].to_vec());
        }
        for (k, pos) in (12..good.len()).step_by(3).enumerate() {
            let mut b = good.clone();
            b[pos] ^= [0x01, 0x80, 0xFF, 0x10][k % 4];
            cases.push(b);
        }
        for b in &cases {
            match decode_module(b) {
                Ok(m) => {
                    decoded_ok += 1;
                    // Whatever decodes must lift or fail cleanly, never panic.
                    if let Ok(p) = lift_program(&BeamProgram { modules: vec![m] }) {
                        for f in &p.functions {
                            verify_function(f).unwrap();
                        }
                    }
                }
                Err(_) => rejected += 1,
            }
        }
    }
    eprintln!("[fuzz] {decoded_ok} mutated modules decoded, {rejected} rejected cleanly");
    assert!(rejected > 0);
}

// ---------------------------------------------------------------------------------- lifter

fn program_stats(p: &SsaProgram, module: &str) -> (usize, usize, usize, usize) {
    let m = atom(p, module);
    let fs: Vec<&SsaFunction> = p.functions.iter().filter(|f| f.mod_atom == m).collect();
    let blocks = fs.iter().map(|f| f.blocks.len()).sum();
    let ins = fs
        .iter()
        .map(|f| f.blocks.iter().map(|b| b.instrs.len() + 1).sum::<usize>())
        .sum();
    let vals = fs.iter().map(|f| f.val_types.len()).sum();
    (fs.len(), blocks, ins, vals)
}

#[test]
fn lift_four_fixtures_closed_world() {
    let mods: Vec<BeamModule> = FIXTURES.iter().map(|n| load(&root_fixture(n))).collect();
    let p = lift(mods);
    // Frozen well-known atoms come first, with abi.rs ids.
    assert_eq!(
        &p.atom_table[..WELL_KNOWN_ATOM_NAMES.len()],
        &WELL_KNOWN_ATOM_NAMES[..]
    );
    assert_eq!(p.atom_table[abi::ATOM_OK as usize], "ok");
    assert_eq!(p.atom_table[abi::ATOM_BADARG as usize], "badarg");
    assert_eq!(
        p.atom_table.len(),
        p.atom_table.iter().collect::<BTreeSet<_>>().len(),
        "atoms unique"
    );
    for f in &p.functions {
        verify_function(f).unwrap();
        assert_eq!(f.conv, CallConv::Boxed);
        assert!(
            matches!(f.blocks[0].instrs.first(), Some(SsaInstr::RedsCheck { .. })),
            "entry RedsCheck"
        );
    }
    assert_eq!(p.exports.len(), 6 + 7 + 4 + 5);
    for (m, f, a, id) in &p.exports {
        let fun = &p.functions[id.0 as usize];
        assert_eq!((fun.mod_atom, fun.fun_atom, fun.arity as u32), (*m, *f, *a));
    }
    for name in FIXTURES {
        let (nf, nb, ni, nv) = program_stats(&p, name);
        let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
        let ma = atom(&p, name);
        for f in p.functions.iter().filter(|f| f.mod_atom == ma) {
            for b in &f.blocks {
                for i in &b.instrs {
                    *kinds.entry(instr_kind(i)).or_default() += 1;
                }
                *kinds
                    .entry(format!("term:{}", term_kind(&b.term)))
                    .or_default() += 1;
            }
        }
        eprintln!(
            "[ssa] {name}: {nf} functions, {nb} blocks, {ni} instrs+terms, {nv} values; {kinds:?}"
        );
    }
    eprintln!(
        "[ssa] program: {} atoms, {} literal nodes, {} exports",
        p.atom_table.len(),
        p.literals.len(),
        p.exports.len()
    );
}

#[test]
fn arith_semantics() {
    let p = lift(vec![load(&root_fixture("arith"))]);
    let fib = func(&p, "arith", "fib", 1);
    assert!(
        instrs(fib).any(|i| matches!(i, SsaInstr::CallDirect { callee, .. } if *callee == fib.id))
    );
    assert!(instrs(fib).any(|i| matches!(i, SsaInstr::Sub { overflow: None, .. })));
    assert!(instrs(fib).any(|i| matches!(i, SsaInstr::Add { overflow: None, .. })));
    let sum = func(&p, "arith", "sum_loop", 2);
    assert!(sum
        .blocks
        .iter()
        .any(|b| matches!(b.term, SsaTerm::TailCallDirect { callee, .. } if callee == sum.id)));
    let fact1 = func(&p, "arith", "fact", 1);
    let fact2 = func(&p, "arith", "fact", 2);
    assert!(fact1
        .blocks
        .iter()
        .any(|b| matches!(b.term, SsaTerm::TailCallDirect { callee, .. } if callee == fact2.id)));
    // module_info/0 tail-calls the erlang:get_module_info/1 BIF.
    let mi = func(&p, "arith", "module_info", 0);
    let gmi = atom(&p, "get_module_info");
    assert!(mi
        .blocks
        .iter()
        .any(|b| matches!(b.term, SsaTerm::TailCallBif { fun_atom, .. } if fun_atom == gmi)));
}

#[test]
fn data_ops_semantics() {
    let p = lift(vec![load(&root_fixture("data_ops"))]);
    let td = func(&p, "data_ops", "try_div", 2);
    let div = atom(&p, "div");
    assert!(instrs(td).any(
        |i| matches!(i, SsaInstr::CallBif { fun_atom, exc: Some(_), .. } if *fun_atom == div)
    ));
    assert!(has_prim(td, |o| matches!(o, PrimOp::GetException)));
    assert!(has_prim(td, |o| matches!(o, PrimOp::ReRaise)));
    let lit = instrs(td).find_map(|i| match i {
        SsaInstr::ConstLiteral { lit, .. } => Some(*lit),
        _ => None,
    });
    match &p.literals[lit.unwrap() as usize] {
        LitNode::Tuple(el) => {
            assert_eq!(p.literals[el[0] as usize], LitNode::Atom(abi::ATOM_ERROR));
            assert_eq!(
                p.literals[el[1] as usize],
                LitNode::Atom(atom(&p, "div_by_zero"))
            );
        }
        other => panic!("unexpected literal {other:?}"),
    }
    let mi = func(&p, "data_ops", "map_inc", 2);
    assert!(has_prim(mi, |o| matches!(o, PrimOp::MapPutAssoc)));
    let ls = func(&p, "data_ops", "list_sum", 2);
    assert!(instrs(ls).any(|i| matches!(i, SsaInstr::ConsHead { .. })));
    assert!(instrs(ls).any(|i| matches!(i, SsaInstr::ConsTail { .. })));
    let bs = func(&p, "data_ops", "bin_u32_sum", 2);
    assert!(has_prim(bs, |o| matches!(o, PrimOp::BsStartMatch)));
    assert!(has_prim(
        bs,
        |o| matches!(o, PrimOp::BsGet { flags, .. } if flags & beamc_core::ssa::BS_FLAG_LITTLE != 0)
    ));
    let tok = func(&p, "data_ops", "tuple_ok", 1);
    assert!(instrs(tok).any(|i| matches!(i, SsaInstr::MakeTuple { elems, .. } if elems.len() == 2)));
}

#[test]
fn proc_ring_semantics() {
    let p = lift(vec![load(&root_fixture("proc_ring"))]);
    let pong = func(&p, "proc_ring", "pong_loop", 1);
    assert!(instrs(pong).any(|i| matches!(i, SsaInstr::RecvPeek { .. })));
    assert!(instrs(pong).any(|i| matches!(i, SsaInstr::RecvWait { timeout: None, .. })));
    assert!(instrs(pong).any(|i| matches!(i, SsaInstr::RecvRemove)));
    assert!(instrs(pong).any(|i| matches!(i, SsaInstr::Send { .. })));
    assert!(has_prim(pong, |o| matches!(o, PrimOp::RecvNext)));
    // The receive loop header carries a RedsCheck (every cycle is preemptible).
    let loop_hdr = pong
        .blocks
        .iter()
        .find(|b| {
            b.instrs
                .iter()
                .any(|i| matches!(i, SsaInstr::RecvPeek { .. }))
        })
        .unwrap();
    assert!(matches!(loop_hdr.instrs[0], SsaInstr::RedsCheck { .. }));
    // Closures reference their lambda body FuncId directly.
    let pp = func(&p, "proc_ring", "ping_pong", 1);
    let callee = instrs(pp)
        .find_map(|i| match i {
            SsaInstr::MakeFun { callee, free, .. } => Some((*callee, free.len())),
            _ => None,
        })
        .unwrap();
    let lam = &p.functions[callee.0 .0 as usize];
    assert!(p.atom_table[lam.fun_atom as usize].starts_with("-ping_pong/1-fun-"));
    assert_eq!(callee.1, 1);
    // lists is not part of this closed world -> remote calls become runtime applies with
    // constant module/function atoms; erlang:spawn/1 is not a BIF (it lives in erlang.beam).
    let ring = func(&p, "proc_ring", "ring", 2);
    let consts: BTreeMap<ValId, u32> = instrs(ring)
        .filter_map(|i| match i {
            SsaInstr::ConstAtom { dst, atom_id } => Some((*dst, *atom_id)),
            _ => None,
        })
        .collect();
    let applied: BTreeSet<(u32, u32)> = instrs(ring)
        .filter_map(|i| match i {
            SsaInstr::CallApply {
                mod_val, fun_val, ..
            } => Some((consts[mod_val], consts[fun_val])),
            _ => None,
        })
        .collect();
    assert!(
        applied.contains(&(atom(&p, "lists"), atom(&p, "seq"))),
        "{applied:?}"
    );
    assert!(
        applied.contains(&(atom(&p, "lists"), atom(&p, "foldl"))),
        "{applied:?}"
    );
    let selfa = atom(&p, "self");
    assert!(instrs(pp).any(|i| matches!(i, SsaInstr::CallBif { fun_atom, args, .. } if *fun_atom == selfa && args.is_empty())));
}

#[test]
fn native_rec_semantics() {
    let p = lift(vec![load(&root_fixture("native_rec"))]);
    let (rec_mod, rec_name) = (atom(&p, "native_rec"), atom(&p, "point"));
    // `#point{}` in its own module is the local form: matched by name only.
    let rec = RecordRef::Local(RecordName {
        mod_atom: rec_mod,
        name_atom: rec_name,
    });
    let (x, y) = (atom(&p, "x"), atom(&p, "y"));
    let np = func(&p, "native_rec", "new_point", 2);
    assert!(instrs(np).any(|i| matches!(i,
        SsaInstr::Prim { op: PrimOp::PutRecord { record: r, create: true, keys }, args, .. }
            if *r == rec && keys == &vec![x, y] && args.len() == 2)));
    // Recs definitions survive lifting: #point{x = 0, y = 0}, not exported.
    assert_eq!(p.records.len(), 1);
    let rd = &p.records[0];
    assert_eq!(
        (rd.mod_atom, rd.name_atom, rd.exported),
        (rec_mod, rec_name, false)
    );
    assert_eq!(rd.field_atoms, vec![x, y]);
    assert_eq!(rd.field_defaults.len(), 2);
    for d in &rd.field_defaults {
        assert_eq!(
            p.literals[d.expect("default present") as usize],
            LitNode::Small(0)
        );
    }
    let mx = func(&p, "native_rec", "move_x", 2);
    assert!(has_prim(mx, |o| matches!(o, PrimOp::IsNativeRecord(_))));
    assert!(has_prim(mx, |o| matches!(
        o,
        PrimOp::TypeTest(beamc_core::ssa::TypeTest::AnyNativeRecord)
    )));
    assert!(instrs(mx).any(|i| matches!(i,
        SsaInstr::Prim { op: PrimOp::GetRecordElements { keys }, dsts, fail: Some(_), .. } if keys == &vec![x] && dsts.len() == 1)));
    assert!(instrs(mx).any(|i| matches!(i,
        SsaInstr::Prim { op: PrimOp::PutRecord { create: false, .. }, args, .. } if args.len() == 2)));
}

#[test]
fn features_cover_all_lifted_constructs() {
    let p = lift(vec![load(&local_fixture("features.beam"))]);
    let mut kinds: BTreeSet<String> = BTreeSet::new();
    for f in &p.functions {
        for b in &f.blocks {
            for i in &b.instrs {
                kinds.insert(instr_kind(i));
            }
            kinds.insert(format!("term:{}", term_kind(&b.term)));
        }
    }
    for k in [
        "Prim::CatchValue",
        "Prim::GetException",
        "Prim::BuildStacktrace",
        "Prim::BsCreateBin",
        "Prim::BsEnsureAtLeast",
        "Prim::BsGet",
        "Prim::MapGetElements",
        "Prim::MapPutExact",
        "Prim::FloatArith",
        "Prim::FloatFromTerm",
        "Prim::FloatBox",
        "Prim::UpdateRecord",
        "Prim::GetRecordField",
        "Prim::IsRecordAccessible",
        "Prim::PutRecord",
        "Prim::RecvTimeout",
        "Prim::IsTaggedTuple",
        "MakeFun",
        "CallFun",
        "RecvWait",
        "ConstLiteral",
        "ConstFloatBits",
        "term:Switch",
        "term:TailCallBif",
        "term:Raise",
    ] {
        assert!(
            kinds.contains(k),
            "construct {k} not lifted; have {kinds:?}"
        );
    }
    // A wait_timeout's timeout edge is a parameterless block.
    let recv = func(&p, "features", "recv", 1);
    assert!(instrs(recv).any(|i| matches!(
        i,
        SsaInstr::RecvWait {
            timeout: Some(_),
            timeout_bb: Some(_)
        }
    )));
    // Anonymous native-record update `R#_{a = 9}`.
    let anon = func(&p, "features", "anon", 1);
    assert!(has_prim(anon, |o| matches!(
        o,
        PrimOp::PutRecord {
            record: RecordRef::Any,
            create: false,
            ..
        }
    )));
    // Bignum literal folded by the compiler and carried as an inline `i` operand.
    let big = func(&p, "features", "big", 0);
    let lit = instrs(big)
        .find_map(|i| match i {
            SsaInstr::ConstLiteral { lit, .. } => Some(*lit),
            _ => None,
        })
        .unwrap();
    let want: u128 = 123456689030792422974944119507;
    let mut le = want.to_le_bytes().to_vec();
    while le.last() == Some(&0) {
        le.pop();
    }
    assert_eq!(
        p.literals[lit as usize],
        LitNode::BigInt {
            negative: false,
            magnitude_le: le
        }
    );
}

#[test]
fn closed_world_cross_module_resolution() {
    let xa = load(&local_fixture("xa.beam"));
    let xb = load(&local_fixture("xb.beam"));
    let p = lift(vec![xa.clone(), xb]);
    let double = func(&p, "xb", "double", 1).id;
    let run = func(&p, "xa", "run", 1);
    assert!(
        instrs(run).any(|i| matches!(i, SsaInstr::CallDirect { callee, .. } if *callee == double))
    );
    let missing = atom(&p, "missing");
    assert!(instrs(run).any(|i| matches!(i, SsaInstr::CallApply { .. })));
    assert!(instrs(run)
        .any(|i| matches!(i, SsaInstr::ConstAtom { atom_id, .. } if *atom_id == missing)));
    let tail = func(&p, "xa", "tail", 1);
    assert!(tail
        .blocks
        .iter()
        .any(|b| matches!(b.term, SsaTerm::TailCallDirect { callee, .. } if callee == double)));
    // Without xb in the closed world, the same call becomes a runtime apply.
    let p2 = lift(vec![xa]);
    let tail2 = func(&p2, "xa", "tail", 1);
    assert!(tail2
        .blocks
        .iter()
        .any(|b| matches!(b.term, SsaTerm::TailCallApply { .. })));
    // Duplicate modules are rejected.
    let dup = lift_program(&BeamProgram {
        modules: vec![
            load(&local_fixture("xb.beam")),
            load(&local_fixture("xb.beam")),
        ],
    });
    assert!(dup.is_err());
}

#[test]
fn wait_timeout_inside_try_reaches_local_handler() {
    let p = lift(vec![load(&local_fixture("features.beam"))]);
    let f = func(&p, "features", "tout", 1);
    let fail = instrs(f)
        .find_map(|i| match i {
            SsaInstr::Prim {
                op: PrimOp::CheckTimeout,
                args,
                fail,
                ..
            } if args.len() == 1 => Some(*fail),
            _ => None,
        })
        .expect("CheckTimeout emitted before RecvWait");
    let tramp = &f.blocks[fail.expect("wired to the local handler").0 as usize];
    let SsaTerm::Jump { target, .. } = &tramp.term else {
        panic!("trampoline must jump to the handler")
    };
    let handler = &f.blocks[target.0 as usize];
    assert!(matches!(
        handler.instrs.first(),
        Some(SsaInstr::Prim {
            op: PrimOp::GetException,
            ..
        })
    ));
    // CheckTimeout directly precedes the RecvWait it guards.
    let blk = f
        .blocks
        .iter()
        .find(|b| {
            b.instrs.iter().any(|i| {
                matches!(
                    i,
                    SsaInstr::RecvWait {
                        timeout: Some(_),
                        ..
                    }
                )
            })
        })
        .unwrap();
    let w = blk
        .instrs
        .iter()
        .position(|i| matches!(i, SsaInstr::RecvWait { .. }))
        .unwrap();
    assert!(matches!(
        blk.instrs[w - 1],
        SsaInstr::Prim {
            op: PrimOp::CheckTimeout,
            ..
        }
    ));
    // Outside a try region the check propagates to the caller.
    let r = func(&p, "features", "recv", 1);
    assert!(instrs(r).any(|i| matches!(
        i,
        SsaInstr::Prim {
            op: PrimOp::CheckTimeout,
            fail: None,
            ..
        }
    )));
}

/// A tail call leaves the frame, so an exception in the callee goes to the caller of this function,
/// while a handler still open on this frame would have to catch it. OTP's validator refuses it when the
/// callee may return (`beam_validator` `unfinished_catch_try`); the lifter refuses it for every callee.
/// See `docs/OTP29_CONFORMANCE.md`; no module of the OTP 29 library has one.
#[test]
fn tail_call_inside_a_handler_region_is_rejected() {
    let base = load(&local_fixture("features.beam"));
    // `tout/1`: `try` ... `wait_timeout` ... `try_end`, `deallocate`, `return`, with x0 defined.
    let tout = base.atoms.iter().position(|a| a == "tout").unwrap() as u32;
    let next = |from: usize, opcode: u16| {
        (from..base.code.len()).find(|&i| base.code[i].opcode == opcode).unwrap()
    };
    let info = (0..base.code.len())
        .find(|&i| {
            base.code[i].opcode == opcodes::OP_FUNC_INFO
                && base.code[i].args[1] == BeamArg::Atom(tout)
        })
        .unwrap();
    let end = next(next(info, opcodes::OP_TRY), opcodes::OP_TRY_END);
    assert!(end < next(info + 1, opcodes::OP_FUNC_INFO));
    assert_eq!(base.code[info + 1].opcode, opcodes::OP_LABEL);
    let BeamArg::Unsigned(entry) = base.code[info + 1].args[0] else {
        panic!("label number")
    };
    let import = base.imports.iter().position(|i| i.arity == 1).unwrap();
    let num = BeamArg::Unsigned;
    let this = BeamArg::Label(entry as u32);
    let tails = [
        (opcodes::OP_CALL_LAST, vec![num(1), this.clone(), num(2)]),
        (opcodes::OP_CALL_ONLY, vec![num(1), this]),
        (opcodes::OP_CALL_EXT_LAST, vec![num(1), num(import as u64), num(2)]),
        (opcodes::OP_CALL_EXT_ONLY, vec![num(1), num(import as u64)]),
        (opcodes::OP_APPLY_LAST, vec![num(0), num(2)]),
    ];
    for (opcode, args) in tails {
        let name = OPCODES[opcode as usize].name;
        let with_tail_at = |at: usize| {
            let mut m = base.clone();
            // `apply_last 0` reads the module in x0 and the function in x1.
            let set_x1 = BeamInstr {
                opcode: opcodes::OP_MOVE,
                args: vec![BeamArg::XReg(0), BeamArg::XReg(1)],
            };
            let tail = BeamInstr { opcode, args: args.clone() };
            m.code.splice(at..at, [set_x1, tail]);
            lift_program(&BeamProgram { modules: vec![m] })
        };
        let Err(e) = with_tail_at(end) else {
            panic!("{name} before `try_end` is rejected");
        };
        assert_eq!(e.stage, "ssa_lift");
        assert!(
            e.message.contains("tail call inside an exception handler region"),
            "{name}: {}",
            e.message
        );
        // The same call right after `try_end` leaves no handler open.
        let p = with_tail_at(end + 1).unwrap_or_else(|e| panic!("{name} after `try_end`: {e:?}"));
        let tail_calls = |p: &SsaProgram| {
            let f = func(p, "features", "tout", 1);
            f.blocks.iter().filter(|b| term_kind(&b.term).starts_with("TailCall")).count()
        };
        assert_eq!(tail_calls(&p), 1, "{name}");
    }
}

/// Replace or remove chunk `id` in a BEAM file, rebuilding the IFF sizes.
fn replace_chunk(beam: &[u8], id: &[u8; 4], data: Option<&[u8]>) -> Vec<u8> {
    let mut out = b"FOR1\0\0\0\0BEAM".to_vec();
    let mut pos = 12;
    while pos + 8 <= beam.len() {
        let len = u32::from_be_bytes(beam[pos + 4..pos + 8].try_into().unwrap()) as usize;
        let cid = &beam[pos..pos + 4];
        let payload = if cid == id {
            data
        } else {
            Some(&beam[pos + 8..pos + 8 + len])
        };
        if let Some(payload) = payload {
            out.extend_from_slice(cid);
            out.extend_from_slice(&(payload.len() as u32).to_be_bytes());
            out.extend_from_slice(payload);
            while !out.len().is_multiple_of(4) {
                out.push(0);
            }
        }
        pos += 8 + len.div_ceil(4) * 4;
    }
    let total = (out.len() - 8) as u32;
    out[4..8].copy_from_slice(&total.to_be_bytes());
    out
}

#[test]
fn stripped_beam_accepts_line_indices_without_a_line_chunk() {
    let bytes = std::fs::read(root_fixture("arith")).unwrap();
    let original = decode_module(&bytes).unwrap();
    assert!(original.lines.len() > 1);
    let stripped = decode_module(&replace_chunk(&bytes, b"Line", None)).unwrap();
    assert_eq!(stripped.lines.len(), 1);
    let program = lift(vec![stripped]);
    assert!(program
        .functions
        .iter()
        .all(|f| { instrs(f).all(|ins| !matches!(ins, SsaInstr::Line { .. })) }));
}

#[test]
fn litt_declared_size_bomb_is_rejected() {
    // A tiny valid zlib stream that claims to inflate to 512 MiB.
    let z = std::fs::read(local_fixture("inflate_fixed.zz")).unwrap();
    let claimed = 512usize << 20;
    assert!(zlib_decompress(&z, claimed).is_err());
    let mut litt = (claimed as u32).to_be_bytes().to_vec();
    litt.extend_from_slice(&z);
    let good = std::fs::read(local_fixture("features.beam")).unwrap();
    // Sanity: rebuilding with the original LitT payload is lossless.
    let pos = good.windows(4).position(|w| w == b"LitT").unwrap();
    let len = u32::from_be_bytes(good[pos + 4..pos + 8].try_into().unwrap()) as usize;
    assert!(decode_module(&replace_chunk(
        &good,
        b"LitT",
        Some(&good[pos + 8..pos + 8 + len])
    ))
    .is_ok());
    let e = decode_module(&replace_chunk(&good, b"LitT", Some(&litt))).unwrap_err();
    assert_eq!(e.stage, "beam_inflate");
}

// ---------------------------------------------------------------------------------- verifier

fn blk(id: u32, params: Vec<u32>, instrs: Vec<SsaInstr>, term: SsaTerm) -> SsaBlock {
    SsaBlock {
        id: BlockId(id),
        params: params.into_iter().map(ValId).collect(),
        instrs,
        term,
    }
}

fn mkfn(arity: u16, nvals: usize, blocks: Vec<SsaBlock>) -> SsaFunction {
    let mut val_types = vec![ValType::Term; nvals];
    for b in &blocks {
        for i in &b.instrs {
            if let SsaInstr::Prim {
                op: PrimOp::Cmp(_),
                dsts,
                ..
            } = i
            {
                val_types[dsts[0].0 as usize] = ValType::Bool;
            }
        }
    }
    SsaFunction {
        id: FuncId(0),
        mod_atom: 0,
        fun_atom: 0,
        arity,
        conv: CallConv::Boxed,
        param_types: vec![ValType::Term; arity as usize],
        ret_types: vec![ValType::Term],
        blocks,
        val_types,
    }
}

#[test]
fn verifier_accepts_and_rejects() {
    let v = ValId;
    let call = |dst: u32, exc: Option<u32>| SsaInstr::CallBif {
        dst: v(dst),
        mod_atom: 0,
        fun_atom: 0,
        args: vec![v(0)],
        exc: exc.map(BlockId),
    };
    // ok: call with exception edge to a parameterless handler that uses only the argument.
    let ok = mkfn(
        1,
        2,
        vec![
            blk(
                0,
                vec![0],
                vec![SsaInstr::RedsCheck { cost: 1 }, call(1, Some(1))],
                SsaTerm::Return(vec![v(1)]),
            ),
            blk(1, vec![], vec![], SsaTerm::Return(vec![v(0)])),
        ],
    );
    verify_function(&ok).unwrap();
    // The call's result does not exist on its exception edge.
    let bad_exc_use = mkfn(
        1,
        2,
        vec![
            blk(
                0,
                vec![0],
                vec![SsaInstr::RedsCheck { cost: 1 }, call(1, Some(1))],
                SsaTerm::Return(vec![v(1)]),
            ),
            blk(1, vec![], vec![], SsaTerm::Return(vec![v(1)])),
        ],
    );
    assert!(verify_function(&bad_exc_use).is_err());
    // Exception edges carry no block arguments.
    let bad_exc_params = mkfn(
        1,
        3,
        vec![
            blk(
                0,
                vec![0],
                vec![SsaInstr::RedsCheck { cost: 1 }, call(1, Some(1))],
                SsaTerm::Return(vec![v(1)]),
            ),
            blk(1, vec![2], vec![], SsaTerm::Return(vec![v(2)])),
        ],
    );
    assert!(verify_function(&bad_exc_params).is_err());
    // Use before definition in the same block.
    let bad_order = mkfn(
        1,
        2,
        vec![blk(
            0,
            vec![0],
            vec![
                SsaInstr::RedsCheck { cost: 1 },
                SsaInstr::MakeCons {
                    dst: v(1),
                    head: v(1),
                    tail: v(0),
                },
            ],
            SsaTerm::Return(vec![v(1)]),
        )],
    );
    assert!(verify_function(&bad_order).is_err());
    // Double definition.
    let bad_dup = mkfn(
        1,
        2,
        vec![blk(
            0,
            vec![0],
            vec![
                SsaInstr::RedsCheck { cost: 1 },
                SsaInstr::ConstNil { dst: v(1) },
                SsaInstr::ConstNil { dst: v(1) },
            ],
            SsaTerm::Return(vec![v(1)]),
        )],
    );
    assert!(verify_function(&bad_dup).is_err());
    // Jump argument count mismatch.
    let bad_args = mkfn(
        1,
        2,
        vec![
            blk(
                0,
                vec![0],
                vec![SsaInstr::RedsCheck { cost: 1 }],
                SsaTerm::Jump {
                    target: BlockId(1),
                    args: vec![],
                },
            ),
            blk(1, vec![1], vec![], SsaTerm::Return(vec![v(1)])),
        ],
    );
    assert!(verify_function(&bad_args).is_err());
    // Value defined on one branch, used after the merge: not dominated.
    let cmp = SsaInstr::Prim {
        dsts: vec![v(1)],
        op: PrimOp::Cmp(beamc_core::ssa::CmpOp::EqExact),
        args: vec![v(0), v(0)],
        fail: None,
    };
    let bad_dom = mkfn(
        1,
        3,
        vec![
            blk(
                0,
                vec![0],
                vec![SsaInstr::RedsCheck { cost: 1 }, cmp.clone()],
                SsaTerm::Branch {
                    cond: v(1),
                    then_bb: BlockId(1),
                    then_args: vec![],
                    else_bb: BlockId(2),
                    else_args: vec![],
                },
            ),
            blk(
                1,
                vec![],
                vec![SsaInstr::ConstNil { dst: v(2) }],
                SsaTerm::Jump {
                    target: BlockId(2),
                    args: vec![],
                },
            ),
            blk(2, vec![], vec![], SsaTerm::Return(vec![v(2)])),
        ],
    );
    assert!(verify_function(&bad_dom).is_err());
    // A loop without RedsCheck violates soft real-time preemption.
    let bad_loop = mkfn(
        1,
        2,
        vec![
            blk(
                0,
                vec![0],
                vec![SsaInstr::RedsCheck { cost: 1 }],
                SsaTerm::Jump {
                    target: BlockId(1),
                    args: vec![v(0)],
                },
            ),
            blk(
                1,
                vec![1],
                vec![],
                SsaTerm::Jump {
                    target: BlockId(1),
                    args: vec![v(1)],
                },
            ),
        ],
    );
    assert!(verify_function(&bad_loop).is_err());
    let mut good_loop = bad_loop.clone();
    good_loop.blocks[1]
        .instrs
        .push(SsaInstr::RedsCheck { cost: 1 });
    verify_function(&good_loop).unwrap();
    // Branch condition must be Bool.
    let mut bad_cond = mkfn(
        1,
        2,
        vec![
            blk(
                0,
                vec![0],
                vec![SsaInstr::RedsCheck { cost: 1 }, cmp],
                SsaTerm::Branch {
                    cond: v(1),
                    then_bb: BlockId(1),
                    then_args: vec![],
                    else_bb: BlockId(1),
                    else_args: vec![],
                },
            ),
            blk(1, vec![], vec![], SsaTerm::Return(vec![v(0)])),
        ],
    );
    verify_function(&bad_cond).unwrap();
    bad_cond.val_types[1] = ValType::Term;
    assert!(verify_function(&bad_cond).is_err());
}

// ---------------------------------------------------------------------------------- OTP corpus

fn collect(dir: &Path, out: &mut Vec<PathBuf>) {
    if let Ok(rd) = std::fs::read_dir(dir) {
        for e in rd.flatten() {
            let p = e.path();
            if p.is_dir() {
                collect(&p, out);
            } else if p.extension().is_some_and(|x| x == "beam") {
                out.push(p);
            }
        }
    }
}

#[test]
fn otp_corpus_decode_and_lift() {
    let Some(lib) = otp29::lib_dir() else { return };
    let mut files = Vec::new();
    collect(&lib, &mut files);
    files.sort();
    let t = std::time::Instant::now();
    let mut mods = Vec::new();
    let mut seen = BTreeSet::new();
    let mut instrs_total = 0usize;
    for f in &files {
        let m = decode_module(&std::fs::read(f).unwrap())
            .unwrap_or_else(|e| panic!("{}: {e:?}", f.display()));
        instrs_total += m.code.len();
        if seen.insert(m.name.clone()) {
            mods.push(m);
        }
    }
    let dt = t.elapsed();
    let n = mods.len();
    let t = std::time::Instant::now();
    let p = lift(mods);
    let blocks: usize = p.functions.iter().map(|f| f.blocks.len()).sum();
    eprintln!(
        "[otp] decoded+validated {} files ({instrs_total} instrs) in {dt:?}; lifted+verified {n} modules: {} functions, {blocks} blocks, {} atoms, {} literal nodes in {:?}",
        files.len(),
        p.functions.len(),
        p.atom_table.len(),
        p.literals.len(),
        t.elapsed()
    );
}

/// A local native record creation (`#pt{...}`) needs the module's own declaration: OTP 29.1.2
/// refuses to load the module otherwise (`generators.tab` `create_local_record`), so the lifter
/// rejects it instead of compiling a run-time `badrecord`.
#[test]
fn local_record_creation_needs_a_declaration() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../beamc-driver/tests/e2e_fixtures/e2e_nrec_a.beam");
    let declared = load(&path);
    assert!(declared.code.iter().any(|i| i.opcode == opcodes::OP_PUT_RECORD));
    lift_program(&BeamProgram { modules: vec![declared.clone()] }).expect("declared records lift");
    let mut undeclared = declared;
    undeclared.records.clear();
    let Err(e) = lift_program(&BeamProgram { modules: vec![undeclared] }) else {
        panic!("an undeclared local record is rejected");
    };
    assert_eq!(e.stage, "ssa_lift");
    assert!(e.message.contains("undeclared local record"), "{}", e.message);
}

/// A `put_record` whose record id is neither an atom nor a literal `{atom, atom}` pair: `erlc`
/// never emits one and OTP 29.1.2's validator rejects it (`beam_validator.erl:1458-1466`
/// `put_record_type`), so the lifter refuses it with a compile error, for creations and updates
/// alike (`docs/OTP29_CONFORMANCE.md`).
#[test]
fn record_id_neither_atom_nor_pair_is_rejected() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../beamc-driver/tests/e2e_fixtures/e2e_nrec_a.beam");
    let base = load(&path);
    let sites: Vec<usize> = (0..base.code.len())
        .filter(|&i| base.code[i].opcode == opcodes::OP_PUT_RECORD)
        .collect();
    // A creation (`Src` nil) and an update (`Src` a register) among them.
    assert!(sites.iter().any(|&i| base.code[i].args[2] == BeamArg::Nil));
    assert!(sites.iter().any(|&i| base.code[i].args[2] != BeamArg::Nil));
    // ETF of `{a, b, c}`, `{1, 2}`, `{a, 1}`, `7`, `[a]`.
    let literals: [&[u8]; 5] = [
        &[131, 104, 3, 119, 1, b'a', 119, 1, b'b', 119, 1, b'c'],
        &[131, 104, 2, 97, 1, 97, 2],
        &[131, 104, 2, 119, 1, b'a', 97, 1],
        &[131, 97, 7],
        &[131, 108, 0, 0, 0, 1, 119, 1, b'a', 106],
    ];
    for &site in &sites {
        let mut ids = vec![
            (BeamArg::LiteralInt(7), false),
            (BeamArg::XReg(0), false),
            (BeamArg::Nil, false),
        ];
        for k in 0..literals.len() {
            ids.push((BeamArg::LiteralRef((base.literals.len() + k) as u32), true));
        }
        for (id, literal) in ids {
            let mut m = base.clone();
            for l in literals {
                m.literals.push(l.to_vec());
            }
            m.code[site].args[1] = id.clone();
            let Err(e) = lift_program(&BeamProgram { modules: vec![m] }) else {
                panic!("put_record at {site} with id {id:?} is rejected");
            };
            assert_eq!(e.stage, "ssa_lift");
            assert!(
                e.message.contains("invalid native record id"),
                "{id:?}: {}",
                e.message
            );
            assert_eq!(
                e.message.contains("id literal"),
                literal,
                "{id:?}: {}",
                e.message
            );
        }
    }
}

/// `131, LARGE_BIG_EXT, n:u32, sign, digits` (digits little-endian).
fn large_big(n: usize, digits: &[u8]) -> Vec<u8> {
    let mut v = vec![131, 111];
    v.extend_from_slice(&(n as u32).to_be_bytes());
    v.push(0);
    v.extend_from_slice(digits);
    v
}

#[test]
fn bignum_literals_follow_otp_size_limit() {
    use beamc_core::beam::etf::MAX_BIG_BYTES;
    // The largest literal OTP loads: 65535 words, top byte non-zero.
    let mut digits = vec![0u8; MAX_BIG_BYTES];
    digits[MAX_BIG_BYTES - 1] = 1;
    let t = decode_etf(&large_big(MAX_BIG_BYTES, &digits)).unwrap();
    match &t.nodes[t.root as usize] {
        EtfNode::BigInt { magnitude_le, .. } => assert_eq!(magnitude_le.len(), MAX_BIG_BYTES),
        other => panic!("expected a bignum, got {other:?}"),
    }
    // One byte more is refused from the byte count alone, as OTP's `decoded_size` does, even
    // when the extra byte is a leading zero.
    digits.push(0);
    assert!(decode_etf(&large_big(MAX_BIG_BYTES + 1, &digits)).is_err());
    assert!(decode_etf(&large_big(MAX_BIG_BYTES + 1, &[])).is_err());
    assert!(decode_etf(&large_big(u32::MAX as usize, &[])).is_err());
}

#[test]
fn etf_rejects_non_finite_float_literals() {
    // 131 = version, 70 = NEW_FLOAT_EXT, then the IEEE-754 bits big-endian.
    let lit = |bits: u64| {
        let mut b = vec![131u8, 70];
        b.extend_from_slice(&bits.to_be_bytes());
        b
    };
    assert!(decode_etf(&lit(1.5f64.to_bits())).is_ok());
    assert!(decode_etf(&lit(0x7FF0_0000_0000_0000)).is_err()); // +Inf
    assert!(decode_etf(&lit(0xFFF0_0000_0000_0000)).is_err()); // -Inf
    assert!(decode_etf(&lit(0x7FF8_0000_0000_0000)).is_err()); // NaN
}

/// The module's index of atom `name`, added when the module has none.
fn atom_index(m: &mut BeamModule, name: &str) -> u32 {
    match m.atoms.iter().position(|a| a == name) {
        Some(i) => i as u32,
        None => {
            m.atoms.push(name.to_owned());
            (m.atoms.len() - 1) as u32
        }
    }
}

/// The operands of a bit-syntax instruction that hold segment sizes: the segment / command
/// list of `bs_create_bin` and `bs_match`, the instruction's own operands otherwise.
fn bs_operands(ins: &BeamInstr) -> &[BeamArg] {
    let listed = ins.opcode == opcodes::OP_BS_CREATE_BIN || ins.opcode == opcodes::OP_BS_MATCH;
    match ins.args.last() {
        Some(BeamArg::List(l)) if listed => l,
        _ => &ins.args,
    }
}

/// The first instruction `op` of `m` in whose operands `pick` finds one (its index).
fn bs_operand(
    m: &BeamModule,
    op: u16,
    pick: impl Fn(&BeamModule, &[BeamArg]) -> Option<usize>,
) -> (usize, usize) {
    for (i, ins) in m.code.iter().enumerate() {
        if ins.opcode != op {
            continue;
        }
        if let Some(k) = pick(m, bs_operands(ins)) {
            return (i, k);
        }
    }
    panic!("no {} with the wanted operand", OPCODES[op as usize].name);
}

fn set_bs_operand(m: &mut BeamModule, (i, k): (usize, usize), to: BeamArg) {
    let ins = &mut m.code[i];
    let listed = ins.opcode == opcodes::OP_BS_CREATE_BIN || ins.opcode == opcodes::OP_BS_MATCH;
    match ins.args.last_mut() {
        Some(BeamArg::List(l)) if listed => l[k] = to,
        _ => ins.args[k] = to,
    }
}

fn is_atom(m: &BeamModule, a: &BeamArg, name: &str) -> bool {
    matches!(a, BeamArg::Atom(i) if m.atoms[*i as usize] == name)
}

/// The size operand of the first `bs_create_bin` segment of type `ty`.
fn create_bin_size(ty: &'static str) -> impl Fn(&BeamModule, &[BeamArg]) -> Option<usize> {
    move |m, l| (0..l.len() / 6).map(|s| s * 6).find(|&k| is_atom(m, &l[k], ty)).map(|k| k + 5)
}

/// The size operand of the first `bs_match` command `cmd` (`integer`, `binary` or `skip`).
fn bs_match_size(cmd: &'static str) -> impl Fn(&BeamModule, &[BeamArg]) -> Option<usize> {
    move |m, l| {
        let mut k = 0;
        while k < l.len() {
            let BeamArg::Atom(a) = &l[k] else { return None };
            let name = m.atoms[*a as usize].as_str();
            if name == cmd {
                return Some(if cmd == "skip" { k + 1 } else { k + 3 });
            }
            k += match name {
                "ensure_exactly" | "skip" => 2,
                "ensure_at_least" => 3,
                "get_tail" | "=:=" => 4,
                _ => 6,
            };
        }
        None
    }
}

/// A literal default size is lifted only where OTP 29.1.2 has one: `all` for a binary and
/// `undefined` for a UTF segment in `bs_create_bin`, `all` in `bs_get_binary2` and
/// `bs_skip_bits2`. Every other literal `all` / `undefined` size is a form OTP's compiler does
/// not emit (and `bs_match` takes only word sizes): a compile error, not a run-time guess.
#[test]
fn literal_default_sizes_lift_only_where_otp_has_them() {
    let features = load(&local_fixture("features.beam"));
    let get_all = load(
        &Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../beamc-driver/tests/e2e_fixtures/e2e_bs_get_all.beam"),
    );
    let default_size = load(
        &Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../beamc-driver/tests/e2e_fixtures/e2e_bs_default_size.beam"),
    );
    let lifts = |m: &BeamModule| lift_program(&BeamProgram { modules: vec![m.clone()] });
    let with = |base: &BeamModule,
                op: u16,
                pick: &dyn Fn(&BeamModule, &[BeamArg]) -> Option<usize>,
                size: &str| {
        let mut m = base.clone();
        let at = bs_operand(&m, op, pick);
        let a = atom_index(&mut m, size);
        set_bs_operand(&mut m, at, BeamArg::Atom(a));
        m
    };
    let rejected = |m: BeamModule, what: &str| {
        let e = lifts(&m).err().unwrap_or_else(|| panic!("{what}: lifted"));
        assert_eq!(e.stage, "ssa_lift", "{what}");
        assert!(e.message.contains("literal default size"), "{what}: {}", e.message);
    };
    let create = opcodes::OP_BS_CREATE_BIN;
    let bs_match = opcodes::OP_BS_MATCH;

    // The forms OTP has lift.
    for (ty, size) in [("binary", "all"), ("utf8", "undefined")] {
        lifts(&with(&features, create, &create_bin_size(ty), size))
            .unwrap_or_else(|e| panic!("{ty} {size}: {e:?}"));
    }
    lifts(&get_all).expect("bs_get_binary2 / bs_skip_bits2 with all");

    // Every other pairing does not.
    for (op, ty, size) in [
        (create, "integer", "all"),
        (create, "integer", "undefined"),
        (create, "float", "undefined"),
        (create, "binary", "undefined"),
        (create, "utf8", "all"),
    ] {
        rejected(with(&features, op, &create_bin_size(ty), size), &format!("{ty} {size}"));
    }
    for size in ["all", "undefined"] {
        rejected(with(&features, bs_match, &bs_match_size("integer"), size), "bs_match integer");
        rejected(with(&default_size, bs_match, &bs_match_size("skip"), size), "bs_match skip");
    }
    // `bs_match` binary with `all`: OTP compiles that to `get_tail`.
    let mut binary_all = with(&features, bs_match, &bs_match_size("integer"), "all");
    let at = bs_operand(&binary_all, bs_match, bs_match_size("integer"));
    let binary = atom_index(&mut binary_all, "binary");
    set_bs_operand(&mut binary_all, (at.0, at.1 - 3), BeamArg::Atom(binary));
    rejected(binary_all, "bs_match binary all");

    // `bs_get_binary2 Fail Ctx Live Size Unit Flags Dst`, `bs_skip_bits2 Fail Ctx Size Unit Flags`.
    let get_binary = |m: &BeamModule, a: &[BeamArg]| is_atom(m, &a[3], "all").then_some(3);
    rejected(
        with(&get_all, opcodes::OP_BS_GET_BINARY2, &get_binary, "undefined"),
        "bs_get_binary2 undefined",
    );
    let mut integer_all = get_all.clone();
    let (i, _) = bs_operand(&integer_all, opcodes::OP_BS_GET_BINARY2, get_binary);
    integer_all.code[i].opcode = opcodes::OP_BS_GET_INTEGER2;
    rejected(integer_all, "bs_get_integer2 all");
    let skip_all = |m: &BeamModule, a: &[BeamArg]| is_atom(m, &a[2], "all").then_some(2);
    rejected(
        with(&get_all, opcodes::OP_BS_SKIP_BITS2, &skip_all, "undefined"),
        "bs_skip_bits2 undefined",
    );
}
