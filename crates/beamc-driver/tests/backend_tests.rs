//! Track 2 backend tests: V4 soft-RT lowering, V5/V6 selection + RegAlloc validation, V7 x86-64 /
//! AArch64 encoders, ELF64 / Mach-O writers, CAS cache, and native end-to-end execution.

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use beamc_core::abi::{self, GcRootKind};
use beamc_core::encode::aarch64 as a64;
use beamc_core::encode::x86_64::X86Emitter;
use beamc_core::encode::CompiledProgram;
use beamc_core::lower_rt::{self, LowProgram};
use beamc_core::mach::{self, AluOp, Cond, RegAllocSource, ShiftOp};
use beamc_core::ssa::{
    BlockId, BsKind, BsSegment, CallConv, FuncId, PrimOp, SsaFunction, SsaInstr, SsaProgram,
    SsaTerm, ValId, ValType,
};
use beamc_core::witness::{FuncRegAllocWitness, PhysLoc, ProgramWitness};
use beamc_core::Target;
use beamc_driver::cas::{module_key, program_key, Cas, Sha256};
use beamc_driver::{compile_ssa, obj_elf, obj_macho, write_object};

mod common;

const T: ValType = ValType::Term;
const I: ValType = ValType::I64;
const B: ValType = ValType::Bool;

#[test]
fn primitive_id_relocations_reuse_code_after_an_earlier_function_changes() {
    use beamc_driver::backend_cache::compile_ssa_cached;
    use beamc_driver::Timings;

    let function = |id, updates: &[u32]| {
        let (mut f, block, params) = Fb::new(id, id + 1, &[T, T], &[T], CallConv::Boxed);
        let mut tuple = params[0];
        for &idx in updates {
            let result = f.v(T);
            f.i(block, SsaInstr::Prim {
                dsts: vec![result],
                op: PrimOp::TupleSetElement { idx },
                args: vec![tuple, params[1]],
                fail: None,
            });
            tuple = result;
        }
        f.t(block, SsaTerm::Return(vec![tuple]));
        f.done()
    };
    let before = SsaProgram {
        atom_table: ["prim_test", "prefix", "suffix"].map(str::to_owned).to_vec(),
        functions: vec![function(0, &[0]), function(1, &[2])],
        ..Default::default()
    };
    let mut after = before.clone();
    after.functions[0] = function(0, &[0, 1]);
    let witness = ProgramWitness::default();
    for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
        let dir = work_dir(&format!("prim-relocation-{target:?}"));
        let _ = std::fs::remove_dir_all(&dir);
        let cache = Cas::open(&dir).expect("primitive relocation cache");
        let cached = |program| {
            compile_ssa_cached(program, target, &witness, &cache, &mut Timings::default())
                .expect("cached primitive fixture")
        };
        let (seed, seed_hits) = cached(&before);
        assert_eq!(seed_hits.code_hits, 0);
        let (rebuilt, stats) = cached(&after);
        assert_eq!(stats.code_hits, 1, "{target:?} {stats:?}");
        assert_eq!(stats.select_hits, 1, "{target:?} {stats:?}");
        let text = |program: &CompiledProgram| {
            let code = &program.funcs[1];
            let start = code.text_offset as usize;
            program.text[start..start + code.text_len as usize].to_vec()
        };
        assert_ne!(text(&seed), text(&rebuilt), "the suffix's global ID must change");
        let expected = compile_ssa(&after, target, &witness).expect("uncached primitive fixture");
        assert_eq!(write_object(&rebuilt).unwrap(), write_object(&expected).unwrap());
        let (_, all_hits) = cached(&after);
        assert_eq!(all_hits.code_hits, 2);
        let _ = std::fs::remove_dir_all(dir);
    }
}

// ---------------------------------------------------------------------------------------------
// SSA builder.
// ---------------------------------------------------------------------------------------------

struct Fb {
    f: SsaFunction,
}

impl Fb {
    fn new(
        id: u32,
        fun: u32,
        params: &[ValType],
        rets: &[ValType],
        conv: CallConv,
    ) -> (Self, BlockId, Vec<ValId>) {
        let mut fb = Fb {
            f: SsaFunction {
                id: FuncId(id),
                mod_atom: 0,
                fun_atom: fun,
                arity: params.len() as u16,
                conv,
                param_types: params.to_vec(),
                ret_types: rets.to_vec(),
                blocks: Vec::new(),
                val_types: Vec::new(),
            },
        };
        let (b0, ps) = fb.block(params);
        (fb, b0, ps)
    }
    fn v(&mut self, t: ValType) -> ValId {
        self.f.val_types.push(t);
        ValId(self.f.val_types.len() as u32 - 1)
    }
    fn block(&mut self, ps: &[ValType]) -> (BlockId, Vec<ValId>) {
        let params: Vec<ValId> = ps.iter().map(|t| self.v(*t)).collect();
        let id = BlockId(self.f.blocks.len() as u32);
        self.f.blocks.push(beamc_core::ssa::SsaBlock {
            id,
            params: params.clone(),
            instrs: Vec::new(),
            term: SsaTerm::Unreachable,
        });
        (id, params)
    }
    fn i(&mut self, b: BlockId, ins: SsaInstr) {
        self.f.blocks[b.0 as usize].instrs.push(ins);
    }
    fn t(&mut self, b: BlockId, t: SsaTerm) {
        self.f.blocks[b.0 as usize].term = t;
    }
    fn small(&mut self, b: BlockId, ty: ValType, val: i64) -> ValId {
        let d = self.v(ty);
        self.i(b, SsaInstr::ConstSmall { dst: d, val });
        d
    }
    fn atom(&mut self, b: BlockId, id: u32) -> ValId {
        let d = self.v(T);
        self.i(
            b,
            SsaInstr::ConstAtom {
                dst: d,
                atom_id: id,
            },
        );
        d
    }
    fn bin(
        &mut self,
        b: BlockId,
        ty: ValType,
        op: &str,
        lhs: ValId,
        rhs: ValId,
        ovf: Option<BlockId>,
    ) -> ValId {
        let dst = self.v(ty);
        let ins = match op {
            "add" => SsaInstr::Add {
                dst,
                lhs,
                rhs,
                overflow: ovf,
            },
            "sub" => SsaInstr::Sub {
                dst,
                lhs,
                rhs,
                overflow: ovf,
            },
            "mul" => SsaInstr::Mul {
                dst,
                lhs,
                rhs,
                overflow: ovf,
            },
            _ => unreachable!(),
        };
        self.i(b, ins);
        dst
    }
    fn raise(&mut self, b: BlockId, class: u64, atom: u32) {
        let r = self.atom(b, atom);
        self.t(b, SsaTerm::Raise { class, reason: r });
    }
    fn branch(
        &mut self,
        b: BlockId,
        cond: ValId,
        then_bb: BlockId,
        then_args: Vec<ValId>,
        else_bb: BlockId,
        else_args: Vec<ValId>,
    ) {
        self.t(
            b,
            SsaTerm::Branch {
                cond,
                then_bb,
                then_args,
                else_bb,
                else_args,
            },
        );
    }
    fn done(self) -> SsaFunction {
        self.f
    }
}

/// Shows in the log that this host leaves this file's AArch64 runs out (see
/// `common::Aarch64Runner`); with `--ignored` it fails unless they can run.
#[cfg(not(all(target_arch = "aarch64", target_os = "linux")))]
#[test]
#[ignore = "the AArch64 runs of this file need an AArch64 Linux host (CI: check-aarch64) or BEAMRT_LIB_AARCH64 + qemu-aarch64"]
fn aarch64_runs_need_an_aarch64_host() {
    assert!(
        common::Aarch64Runner::get().is_some(),
        "set BEAMRT_LIB_AARCH64 (an aarch64-unknown-linux-gnu libbeamrt.a) and install qemu-aarch64"
    );
}

#[test]
fn aarch64_long_branch_preserves_gc_roots_and_lines() {
    use beamc_core::encode::{encode_program, read_u32};
    use beamc_core::mach::MachOp;

    let mut atom_table: Vec<_> = beamc_core::ssa::WELL_KNOWN_ATOM_NAMES
        .iter().map(|name| (*name).to_owned()).collect();
    let [module, choose_atom, main_atom, erlang, gc, display] =
        ["long_branch", "choose", "main", "erlang", "garbage_collect", "display"].map(|name| {
            if let Some(index) = atom_table.iter().position(|atom| atom == name) {
                index as u32
            } else {
                let index = atom_table.len() as u32;
                atom_table.push(name.to_owned());
                index
            }
        });
    let (mut choose, entry, params) = Fb::new(0, choose_atom, &[T, T], &[T], CallConv::Boxed);
    choose.f.mod_atom = module;
    let zero = choose.small(entry, T, 0);
    let cond = choose.v(B);
    choose.i(entry, SsaInstr::CmpEq { dst: cond, lhs: params[0], rhs: zero });
    let (yes, _) = choose.block(&[]);
    let (no, _) = choose.block(&[]);
    choose.branch(entry, cond, yes, vec![], no, vec![]);
    for (block, marker) in [(yes, 1), (no, 2)] {
        let collected = choose.v(T);
        choose.i(block, SsaInstr::CallBif {
            dst: collected, mod_atom: erlang, fun_atom: gc, args: vec![], exc: None,
        });
        choose.i(block, SsaInstr::Line { line: 20 + marker });
        let tag = choose.small(block, T, i64::from(marker));
        let result = choose.v(T);
        // garbage_collect/0 lowers the heap limit. Allocating this tuple
        // immediately afterward forces collection with params[1] live.
        choose.i(block, SsaInstr::MakeTuple {
            dst: result, elems: vec![tag, params[1]], stack_alloc: false,
        });
        choose.t(block, SsaTerm::Return(vec![result]));
    }

    let (mut main, entry, _) = Fb::new(1, main_atom, &[], &[T], CallConv::Boxed);
    main.f.mod_atom = module;
    let a = main.small(entry, T, 123);
    let b = main.small(entry, T, -456);
    let root = main.v(T);
    main.i(entry, SsaInstr::MakeTuple { dst: root, elems: vec![a, b], stack_alloc: false });
    for flag in [0, 1] {
        let flag = main.small(entry, T, flag);
        let result = main.v(T);
        main.i(entry, SsaInstr::CallDirect {
            dsts: vec![result], callee: FuncId(0), args: vec![flag, root], exc: None,
        });
        let displayed = main.v(T);
        main.i(entry, SsaInstr::CallBif {
            dst: displayed, mod_atom: erlang, fun_atom: display, args: vec![result], exc: None,
        });
    }
    main.t(entry, SsaTerm::Return(vec![a]));
    let prog = SsaProgram {
        atom_table,
        functions: vec![choose.done(), main.done()],
        exports: vec![(module, main_atom, 0, FuncId(1))],
        ..Default::default()
    };
    let target = Target::LinuxAArch64;
    let low = beamc_driver::pipeline::lower_program_par(&prog).unwrap();
    let mut mach = beamc_driver::pipeline::select_program_par(&low, target, &[]).unwrap();
    let short = encode_program(&mach, target).unwrap();
    let choose = &mut mach.functions[0];
    let branch = choose.ops.iter().position(|op| matches!(
        op, MachOp::Jcc { label, .. } if *label == yes.0 || *label == no.0
    )).expect("conditional selection between the two GC paths");
    let resume = choose.num_labels;
    choose.num_labels += 1;
    // The opposite edge jumps over padding rather than executing it.
    let padding = [MachOp::Jmp { label: resume }].into_iter()
        .chain(std::iter::repeat_n(MachOp::Trap, 1 << 18))
        .chain([MachOp::Label(resume)]);
    choose.ops.splice(branch + 1..branch + 1, padding);

    let mut program = encode_program(&mach, target).expect("encode >1 MiB conditional branch");
    assert_eq!(program.stack_maps.len(), short.stack_maps.len());
    let f = &program.funcs[0];
    let begin = f.text_offset as usize;
    let end = begin + f.text_len as usize;
    let relaxed = (begin..end - 4).step_by(4).any(|pc| {
        let branch = read_u32(&program.text, pc);
        let jump = read_u32(&program.text, pc + 4);
        branch & 0xFFFF_FFF0 == 0x5400_0040
            && jump & 0xFC00_0000 == 0x1400_0000
            && jump & 0x03FF_FFFF >= 1 << 18
    });
    assert!(relaxed, "inverted conditional must guard an out-of-range jump");
    for line in [21, 22] {
        let row = program.pcln.iter().find(|pc| pc.fun_atom == choose_atom && pc.line == line)
            .expect("relocated allocation line");
        let map = program.stack_maps.iter().find(|map| map.pc_offset == row.pc_offset)
            .expect("relocated allocation stack map");
        assert!(map.roots.iter().any(|root| root.root_kind == GcRootKind::TaggedTerm));
        let call = read_u32(&program.text, map.pc_offset as usize - 4);
        assert_eq!(call & 0xFC00_0000, 0x9400_0000);
    }

    // Natively on an AArch64 host, else under qemu; see `aarch64_runs_need_an_aarch64_host`.
    let Some(a64) = common::Aarch64Runner::get() else {
        return;
    };
    let entry = beamc_driver::entry_xentry_symbol(&program, "long_branch", "main", 0).unwrap();
    beamc_driver::append_entry_glue(&mut program, &entry, 0).unwrap();
    let dir = common::TempDir::new("a64-long-branch");
    let object = dir.join("branch.o");
    let executable = dir.join("branch");
    std::fs::write(&object, write_object(&program).unwrap()).unwrap();
    beamc_driver::link::link_executable(
        target, object, a64.runtime.clone(), executable.clone(), Vec::new(),
    ).unwrap();
    let run = a64.command(&executable).env("BEAMRT_SCHEDULERS", "1").output().unwrap();
    assert!(run.status.success(), "{}", String::from_utf8_lossy(&run.stderr));
    let output = [run.stdout, run.stderr].concat();
    assert_eq!(String::from_utf8(output).unwrap(), "{1,{123,-456}}\n{2,{123,-456}}\n");
}

const ATOMS: &[&str] = &[
    "bt",
    "add",
    "fib",
    "sumloop",
    "sumloopterm",
    "makepair",
    "pairsum",
    "divmod",
    "divmodt",
    "raiser",
    "catcher",
    "sum8",
    "callsum8",
    "buildlist",
    "listsum",
    "safediv",
    "apply3",
    "drain",
    "mul",
    "bigbox",
    "error",
    "caught",
    "lt",
    "eq",
    "erlang",
    "plus3",
    "facttail",
    "spin",
    "sendrecv",
    "ok",
    "countlt",
    "eqloop",
];
const BADARG: u32 = abi::ATOM_BADARG;
const BADARITH: u32 = abi::ATOM_BADARITH;

/// The end-to-end test program (FuncId == index; fun atom per `ATOMS`).
fn test_program() -> SsaProgram {
    let mut fs: Vec<SsaFunction> = Vec::new();
    let boxed = CallConv::Boxed;
    // F0 add(a, b) = a + b
    {
        let (mut f, b0, p) = Fb::new(0, 1, &[T, T], &[T], boxed);
        let c = f.bin(b0, T, "add", p[0], p[1], None);
        f.t(b0, SsaTerm::Return(vec![c]));
        fs.push(f.done());
    }
    // F1 fib(n) = n < 2 ? n : fib(n-1) + fib(n-2)
    {
        let (mut f, b0, p) = Fb::new(1, 2, &[T], &[T], boxed);
        let n = p[0];
        let two = f.small(b0, T, 2);
        let c = f.v(B);
        f.i(
            b0,
            SsaInstr::CmpLt {
                dst: c,
                lhs: n,
                rhs: two,
            },
        );
        let (b1, _) = f.block(&[]);
        let (b2, _) = f.block(&[]);
        f.branch(b0, c, b1, vec![], b2, vec![]);
        f.t(b1, SsaTerm::Return(vec![n]));
        let one = f.small(b2, T, 1);
        let two2 = f.small(b2, T, 2);
        let n1 = f.bin(b2, T, "sub", n, one, None);
        let n2 = f.bin(b2, T, "sub", n, two2, None);
        let r1 = f.v(T);
        f.i(
            b2,
            SsaInstr::CallDirect {
                dsts: vec![r1],
                callee: FuncId(1),
                args: vec![n1],
                exc: None,
            },
        );
        let r2 = f.v(T);
        f.i(
            b2,
            SsaInstr::CallDirect {
                dsts: vec![r2],
                callee: FuncId(1),
                args: vec![n2],
                exc: None,
            },
        );
        let r = f.bin(b2, T, "add", r1, r2, None);
        f.t(b2, SsaTerm::Return(vec![r]));
        fs.push(f.done());
    }
    // F2 sumloop(n, acc): unboxed I64 loop
    {
        let (mut f, b0, p) = Fb::new(2, 3, &[T, T], &[T], boxed);
        let (b1, lp) = f.block(&[I, I]);
        let (bad, _) = f.block(&[]);
        let (b2, _) = f.block(&[]);
        let (b3, rp) = f.block(&[I]);
        let un = f.v(I);
        f.i(
            b0,
            SsaInstr::UnboxI64 {
                dst: un,
                src: p[0],
                fail: bad,
            },
        );
        let ua = f.v(I);
        f.i(
            b0,
            SsaInstr::UnboxI64 {
                dst: ua,
                src: p[1],
                fail: bad,
            },
        );
        f.t(
            b0,
            SsaTerm::Jump {
                target: b1,
                args: vec![un, ua],
            },
        );
        let (i, s) = (lp[0], lp[1]);
        let z = f.small(b1, I, 0);
        let c = f.v(B);
        f.i(
            b1,
            SsaInstr::CmpEq {
                dst: c,
                lhs: i,
                rhs: z,
            },
        );
        f.branch(b1, c, b3, vec![s], b2, vec![]);
        let s2 = f.bin(b2, I, "add", s, i, Some(bad));
        let one = f.small(b2, I, 1);
        let i2 = f.bin(b2, I, "sub", i, one, None);
        f.t(
            b2,
            SsaTerm::Jump {
                target: b1,
                args: vec![i2, s2],
            },
        );
        let t = f.v(T);
        f.i(b3, SsaInstr::BoxI64 { dst: t, src: rp[0] });
        f.t(b3, SsaTerm::Return(vec![t]));
        f.raise(bad, abi::EXC_ERROR, BADARG);
        fs.push(f.done());
    }
    // F3 sumloopterm(n, acc): generic tagged loop
    {
        let (mut f, b0, p) = Fb::new(3, 4, &[T, T], &[T], boxed);
        let (b1, lp) = f.block(&[T, T]);
        let (b2, _) = f.block(&[]);
        let (b3, rp) = f.block(&[T]);
        f.t(
            b0,
            SsaTerm::Jump {
                target: b1,
                args: vec![p[0], p[1]],
            },
        );
        let z = f.small(b1, T, 0);
        let c = f.v(B);
        f.i(
            b1,
            SsaInstr::CmpEq {
                dst: c,
                lhs: lp[0],
                rhs: z,
            },
        );
        f.branch(b1, c, b3, vec![lp[1]], b2, vec![]);
        let s2 = f.bin(b2, T, "add", lp[1], lp[0], None);
        let one = f.small(b2, T, 1);
        let i2 = f.bin(b2, T, "sub", lp[0], one, None);
        f.t(
            b2,
            SsaTerm::Jump {
                target: b1,
                args: vec![i2, s2],
            },
        );
        f.t(b3, SsaTerm::Return(vec![rp[0]]));
        fs.push(f.done());
    }
    // F4 makepair(a, b) = {a, b}
    {
        let (mut f, b0, p) = Fb::new(4, 5, &[T, T], &[T], boxed);
        let t = f.v(T);
        f.i(
            b0,
            SsaInstr::MakeTuple {
                dst: t,
                elems: vec![p[0], p[1]],
                stack_alloc: false,
            },
        );
        f.t(b0, SsaTerm::Return(vec![t]));
        fs.push(f.done());
    }
    // F5 pairsum(a, b) = element(1, T) + element(2, T) with a stack-allocated T
    {
        let (mut f, b0, p) = Fb::new(5, 6, &[T, T], &[T], boxed);
        let t = f.v(T);
        f.i(
            b0,
            SsaInstr::MakeTuple {
                dst: t,
                elems: vec![p[0], p[1]],
                stack_alloc: true,
            },
        );
        let x = f.v(T);
        f.i(
            b0,
            SsaInstr::TupleGet {
                dst: x,
                tuple: t,
                idx: 0,
            },
        );
        let y = f.v(T);
        f.i(
            b0,
            SsaInstr::TupleGet {
                dst: y,
                tuple: t,
                idx: 1,
            },
        );
        let s = f.bin(b0, T, "add", x, y, None);
        f.t(b0, SsaTerm::Return(vec![s]));
        fs.push(f.done());
    }
    // F6 divmod(a: i64, b: i64) -> (i64, i64)   [unboxed worker, multi-value return]
    {
        let (mut f, b0, p) = Fb::new(6, 7, &[I, I], &[I, I], CallConv::UnboxedWorker);
        let (bad, _) = f.block(&[]);
        let q = f.v(I);
        f.i(
            b0,
            SsaInstr::IntDiv {
                dst: q,
                lhs: p[0],
                rhs: p[1],
                fail: bad,
            },
        );
        let r = f.v(I);
        f.i(
            b0,
            SsaInstr::IntRem {
                dst: r,
                lhs: p[0],
                rhs: p[1],
                fail: bad,
            },
        );
        f.t(b0, SsaTerm::Return(vec![q, r]));
        f.raise(bad, abi::EXC_ERROR, BADARITH);
        fs.push(f.done());
    }
    // F7 divmodt(a, b) = {Q, R} via the unboxed worker
    {
        let (mut f, b0, p) = Fb::new(7, 8, &[T, T], &[T], boxed);
        let (bad, _) = f.block(&[]);
        let ua = f.v(I);
        f.i(
            b0,
            SsaInstr::UnboxI64 {
                dst: ua,
                src: p[0],
                fail: bad,
            },
        );
        let ub = f.v(I);
        f.i(
            b0,
            SsaInstr::UnboxI64 {
                dst: ub,
                src: p[1],
                fail: bad,
            },
        );
        let q = f.v(I);
        let r = f.v(I);
        f.i(
            b0,
            SsaInstr::CallDirect {
                dsts: vec![q, r],
                callee: FuncId(6),
                args: vec![ua, ub],
                exc: None,
            },
        );
        let tq = f.v(T);
        f.i(b0, SsaInstr::BoxI64 { dst: tq, src: q });
        let tr = f.v(T);
        f.i(b0, SsaInstr::BoxI64 { dst: tr, src: r });
        let t = f.v(T);
        f.i(
            b0,
            SsaInstr::MakeTuple {
                dst: t,
                elems: vec![tq, tr],
                stack_alloc: false,
            },
        );
        f.t(b0, SsaTerm::Return(vec![t]));
        f.raise(bad, abi::EXC_ERROR, BADARG);
        fs.push(f.done());
    }
    // F8 raiser(x) = throw(x)
    {
        let (mut f, b0, p) = Fb::new(8, 9, &[T], &[T], boxed);
        f.t(
            b0,
            SsaTerm::Raise {
                class: abi::EXC_THROW,
                reason: p[0],
            },
        );
        fs.push(f.done());
    }
    // F9 catcher(x) = try raiser(x) catch _ -> caught end
    {
        let (mut f, b0, p) = Fb::new(9, 10, &[T], &[T], boxed);
        let (h, _) = f.block(&[]);
        let r = f.v(T);
        f.i(
            b0,
            SsaInstr::CallDirect {
                dsts: vec![r],
                callee: FuncId(8),
                args: vec![p[0]],
                exc: Some(h),
            },
        );
        f.t(b0, SsaTerm::Return(vec![r]));
        let caught = f.v(T);
        f.i(
            h,
            SsaInstr::Prim {
                dsts: vec![caught],
                op: PrimOp::CatchValue,
                args: vec![],
                fail: None,
            },
        );
        f.t(h, SsaTerm::Return(vec![caught]));
        fs.push(f.done());
    }
    // F10 sum8(a1..a8)
    {
        let (mut f, b0, p) = Fb::new(10, 11, &[T; 8], &[T], boxed);
        let mut acc = p[0];
        for &x in &p[1..8] {
            acc = f.bin(b0, T, "add", acc, x, None);
        }
        f.t(b0, SsaTerm::Return(vec![acc]));
        fs.push(f.done());
    }
    // F11 callsum8(x) = sum8(x, 1, 2, ..., 7)
    {
        let (mut f, b0, p) = Fb::new(11, 12, &[T], &[T], boxed);
        let mut args = vec![p[0]];
        for k in 1..8 {
            args.push(f.small(b0, T, k));
        }
        let r = f.v(T);
        f.i(
            b0,
            SsaInstr::CallDirect {
                dsts: vec![r],
                callee: FuncId(10),
                args,
                exc: None,
            },
        );
        f.t(b0, SsaTerm::Return(vec![r]));
        fs.push(f.done());
    }
    // F12 buildlist(n) = [1, 2, ..., n]
    {
        let (mut f, b0, p) = Fb::new(12, 13, &[T], &[T], boxed);
        let (b1, lp) = f.block(&[I, T]);
        let (bad, _) = f.block(&[]);
        let (b2, rp) = f.block(&[T]);
        let (b4, _) = f.block(&[]);
        let un = f.v(I);
        f.i(
            b0,
            SsaInstr::UnboxI64 {
                dst: un,
                src: p[0],
                fail: bad,
            },
        );
        let nil = f.v(T);
        f.i(b0, SsaInstr::ConstNil { dst: nil });
        f.t(
            b0,
            SsaTerm::Jump {
                target: b1,
                args: vec![un, nil],
            },
        );
        let z = f.small(b1, I, 0);
        let c = f.v(B);
        f.i(
            b1,
            SsaInstr::CmpEq {
                dst: c,
                lhs: lp[0],
                rhs: z,
            },
        );
        f.branch(b1, c, b2, vec![lp[1]], b4, vec![]);
        let ti = f.v(T);
        f.i(
            b4,
            SsaInstr::BoxI64 {
                dst: ti,
                src: lp[0],
            },
        );
        let l2 = f.v(T);
        f.i(
            b4,
            SsaInstr::MakeCons {
                dst: l2,
                head: ti,
                tail: lp[1],
            },
        );
        let one = f.small(b4, I, 1);
        let i2 = f.bin(b4, I, "sub", lp[0], one, None);
        f.t(
            b4,
            SsaTerm::Jump {
                target: b1,
                args: vec![i2, l2],
            },
        );
        f.t(b2, SsaTerm::Return(vec![rp[0]]));
        f.raise(bad, abi::EXC_ERROR, BADARG);
        fs.push(f.done());
    }
    // F13 listsum(l)
    {
        let (mut f, b0, p) = Fb::new(13, 14, &[T], &[T], boxed);
        let (b1, lp) = f.block(&[T, I]);
        let (b2, rp) = f.block(&[I]);
        let (b3, _) = f.block(&[]);
        let (bad, _) = f.block(&[]);
        let z = f.small(b0, I, 0);
        f.t(
            b0,
            SsaTerm::Jump {
                target: b1,
                args: vec![p[0], z],
            },
        );
        let nil = f.v(T);
        f.i(b1, SsaInstr::ConstNil { dst: nil });
        let c = f.v(B);
        f.i(
            b1,
            SsaInstr::CmpEq {
                dst: c,
                lhs: lp[0],
                rhs: nil,
            },
        );
        f.branch(b1, c, b2, vec![lp[1]], b3, vec![]);
        let h = f.v(T);
        f.i(
            b3,
            SsaInstr::ConsHead {
                dst: h,
                list: lp[0],
            },
        );
        let uh = f.v(I);
        f.i(
            b3,
            SsaInstr::UnboxI64 {
                dst: uh,
                src: h,
                fail: bad,
            },
        );
        let s2 = f.bin(b3, I, "add", lp[1], uh, None);
        let tl = f.v(T);
        f.i(
            b3,
            SsaInstr::ConsTail {
                dst: tl,
                list: lp[0],
            },
        );
        f.t(
            b3,
            SsaTerm::Jump {
                target: b1,
                args: vec![tl, s2],
            },
        );
        let tr = f.v(T);
        f.i(
            b2,
            SsaInstr::BoxI64 {
                dst: tr,
                src: rp[0],
            },
        );
        f.t(b2, SsaTerm::Return(vec![tr]));
        f.raise(bad, abi::EXC_ERROR, BADARG);
        fs.push(f.done());
    }
    // F14 safediv(a, b) = try a div b catch _ -> error end
    {
        let (mut f, b0, p) = Fb::new(14, 15, &[T, T], &[T], boxed);
        let (b1, _) = f.block(&[]);
        let q = f.v(T);
        f.i(
            b0,
            SsaInstr::IntDiv {
                dst: q,
                lhs: p[0],
                rhs: p[1],
                fail: b1,
            },
        );
        f.t(b0, SsaTerm::Return(vec![q]));
        let cv = f.v(T);
        f.i(
            b1,
            SsaInstr::Prim {
                dsts: vec![cv],
                op: PrimOp::CatchValue,
                args: vec![],
                fail: None,
            },
        );
        let e = f.atom(b1, 20);
        f.t(b1, SsaTerm::Return(vec![e]));
        fs.push(f.done());
    }
    // F15 apply3(x) = erlang:plus3(x, x, x)
    {
        let (mut f, b0, p) = Fb::new(15, 16, &[T], &[T], boxed);
        let r = f.v(T);
        f.i(
            b0,
            SsaInstr::CallBif {
                dst: r,
                mod_atom: 24,
                fun_atom: 25,
                args: vec![p[0], p[0], p[0]],
                exc: None,
            },
        );
        f.t(b0, SsaTerm::Return(vec![r]));
        fs.push(f.done());
    }
    // F16 drain(acc): receive loop summing every queued message
    {
        let (mut f, b0, p) = Fb::new(16, 17, &[T], &[T], boxed);
        let (b1, lp) = f.block(&[T]);
        let (b2, _) = f.block(&[]);
        let (b3, rp) = f.block(&[T]);
        f.t(
            b0,
            SsaTerm::Jump {
                target: b1,
                args: vec![p[0]],
            },
        );
        let m = f.v(T);
        let has = f.v(B);
        f.i(
            b1,
            SsaInstr::RecvPeek {
                dst: m,
                has_msg: has,
            },
        );
        f.branch(b1, has, b2, vec![], b3, vec![lp[0]]);
        f.i(b2, SsaInstr::RecvRemove);
        let s2 = f.bin(b2, T, "add", lp[0], m, None);
        f.t(
            b2,
            SsaTerm::Jump {
                target: b1,
                args: vec![s2],
            },
        );
        f.t(b3, SsaTerm::Return(vec![rp[0]]));
        fs.push(f.done());
    }
    // F17 mul(a, b)
    {
        let (mut f, b0, p) = Fb::new(17, 18, &[T, T], &[T], boxed);
        let c = f.bin(b0, T, "mul", p[0], p[1], None);
        f.t(b0, SsaTerm::Return(vec![c]));
        fs.push(f.done());
    }
    // F18 bigbox(a: i64) -> term (fixnum or single-limb bignum)
    {
        let (mut f, b0, p) = Fb::new(18, 19, &[I], &[T], CallConv::UnboxedWorker);
        let t = f.v(T);
        f.i(b0, SsaInstr::BoxI64 { dst: t, src: p[0] });
        f.t(b0, SsaTerm::Return(vec![t]));
        fs.push(f.done());
    }
    // F19 lt(a, b) / F20 eq(a, b) -> boolean atoms
    for (id, fun, lt) in [(19u32, 22u32, true), (20, 23, false)] {
        let (mut f, b0, p) = Fb::new(id, fun, &[T, T], &[T], boxed);
        let c = f.v(T);
        if lt {
            f.i(
                b0,
                SsaInstr::CmpLt {
                    dst: c,
                    lhs: p[0],
                    rhs: p[1],
                },
            );
        } else {
            f.i(
                b0,
                SsaInstr::CmpEq {
                    dst: c,
                    lhs: p[0],
                    rhs: p[1],
                },
            );
        }
        f.t(b0, SsaTerm::Return(vec![c]));
        fs.push(f.done());
    }
    // F21 facttail(n, acc): tail-recursive factorial (TailCallDirect)
    {
        let (mut f, b0, p) = Fb::new(21, 26, &[T, T], &[T], boxed);
        let z = f.small(b0, T, 0);
        let c = f.v(B);
        f.i(
            b0,
            SsaInstr::CmpEq {
                dst: c,
                lhs: p[0],
                rhs: z,
            },
        );
        let (b1, _) = f.block(&[]);
        let (b2, _) = f.block(&[]);
        f.branch(b0, c, b1, vec![], b2, vec![]);
        f.t(b1, SsaTerm::Return(vec![p[1]]));
        let one = f.small(b2, T, 1);
        let n1 = f.bin(b2, T, "sub", p[0], one, None);
        let a2 = f.bin(b2, T, "mul", p[1], p[0], None);
        f.t(
            b2,
            SsaTerm::TailCallDirect {
                callee: FuncId(21),
                args: vec![n1, a2],
            },
        );
        fs.push(f.done());
    }
    // F22 spin(n): tail-recursive countdown with no CFG loop (call-graph cycle only)
    {
        let (mut f, b0, p) = Fb::new(22, 27, &[T], &[T], boxed);
        let z = f.small(b0, T, 0);
        let c = f.v(B);
        f.i(
            b0,
            SsaInstr::CmpEq {
                dst: c,
                lhs: p[0],
                rhs: z,
            },
        );
        let (b1, _) = f.block(&[]);
        let (b2, _) = f.block(&[]);
        f.branch(b0, c, b1, vec![], b2, vec![]);
        let ok = f.atom(b1, 29);
        f.t(b1, SsaTerm::Return(vec![ok]));
        let one = f.small(b2, T, 1);
        let n1 = f.bin(b2, T, "sub", p[0], one, None);
        f.t(
            b2,
            SsaTerm::TailCallDirect {
                callee: FuncId(22),
                args: vec![n1],
            },
        );
        fs.push(f.done());
    }
    // F23 sendrecv(x): self ! x, receive M -> M end
    {
        let (mut f, b0, p) = Fb::new(23, 28, &[T], &[T], boxed);
        let d = f.v(T);
        f.i(
            b0,
            SsaInstr::Send {
                dst: d,
                pid: p[0],
                msg: p[0],
                move_unique: false,
            },
        );
        let m = f.v(T);
        let has = f.v(B);
        f.i(
            b0,
            SsaInstr::RecvPeek {
                dst: m,
                has_msg: has,
            },
        );
        f.i(b0, SsaInstr::RecvRemove);
        f.t(b0, SsaTerm::Return(vec![m]));
        fs.push(f.done());
    }
    // F24 countlt(n, a, b): counts how often a < b over n iterations (Term `<` slow path inside a
    // loop with live registers; fused compare+branch). F25 eqloop(n, x, y): same with `=:=`.
    for (id, fun, lt) in [(24u32, 30u32, true), (25, 31, false)] {
        let (mut f, b0, p) = Fb::new(id, fun, &[T, T, T], &[T], boxed);
        let (b1, lp) = f.block(&[I, I]);
        let (bad, _) = f.block(&[]);
        let (bdone, rp) = f.block(&[I]);
        let (b2, _) = f.block(&[]);
        let (b3, _) = f.block(&[]);
        let (b4, _) = f.block(&[]);
        let un = f.v(I);
        f.i(
            b0,
            SsaInstr::UnboxI64 {
                dst: un,
                src: p[0],
                fail: bad,
            },
        );
        let z = f.small(b0, I, 0);
        f.t(
            b0,
            SsaTerm::Jump {
                target: b1,
                args: vec![un, z],
            },
        );
        let z1 = f.small(b1, I, 0);
        let c0 = f.v(B);
        f.i(
            b1,
            SsaInstr::CmpEq {
                dst: c0,
                lhs: lp[0],
                rhs: z1,
            },
        );
        f.branch(b1, c0, bdone, vec![lp[1]], b2, vec![]);
        let c = f.v(B);
        if lt {
            f.i(
                b2,
                SsaInstr::CmpLt {
                    dst: c,
                    lhs: p[1],
                    rhs: p[2],
                },
            );
        } else {
            f.i(
                b2,
                SsaInstr::CmpEq {
                    dst: c,
                    lhs: p[1],
                    rhs: p[2],
                },
            );
        }
        f.branch(b2, c, b3, vec![], b4, vec![]);
        let one = f.small(b3, I, 1);
        let i2 = f.bin(b3, I, "sub", lp[0], one, None);
        let acc2 = f.bin(b3, I, "add", lp[1], one, None);
        f.t(
            b3,
            SsaTerm::Jump {
                target: b1,
                args: vec![i2, acc2],
            },
        );
        let one4 = f.small(b4, I, 1);
        let i3 = f.bin(b4, I, "sub", lp[0], one4, None);
        f.t(
            b4,
            SsaTerm::Jump {
                target: b1,
                args: vec![i3, lp[1]],
            },
        );
        let t = f.v(T);
        f.i(bdone, SsaInstr::BoxI64 { dst: t, src: rp[0] });
        f.t(bdone, SsaTerm::Return(vec![t]));
        f.raise(bad, abi::EXC_ERROR, BADARG);
        fs.push(f.done());
    }
    let exports = fs
        .iter()
        .map(|f| (0, f.fun_atom, f.arity as u32, f.id))
        .collect();
    SsaProgram {
        atom_table: ATOMS.iter().map(|s| s.to_string()).collect(),
        functions: fs,
        exports,
        ..Default::default()
    }
}

// ---------------------------------------------------------------------------------------------
// Helpers.
// ---------------------------------------------------------------------------------------------

fn work_dir(name: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("beamc-backend-tests")
        .join(name);
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn have(tool: &str) -> bool {
    Command::new(tool)
        .arg("--version")
        .output()
        .map(|o| o.status.success())
        .unwrap_or(false)
}

fn run(cmd: &mut Command) -> String {
    let out = cmd
        .output()
        .unwrap_or_else(|e| panic!("spawn {cmd:?}: {e}"));
    assert!(
        out.status.success(),
        "{cmd:?} failed: {}\n{}\n{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8_lossy(&out.stdout).to_string()
}

fn compile(target: Target) -> CompiledProgram {
    compile_ssa(&test_program(), target, &ProgramWitness::default()).expect("compile test program")
}

#[test]
fn aarch64_long_calls_and_tail_branches_use_branch_islands() {
    use beamc_core::encode::{assemble_program, encode_context, encode_function_code, FuncFixup};
    use beamc_core::mach::{MachOp, PhysMachFunction, PhysMachProgram};

    let target = if cfg!(target_os = "macos") {
        Target::MacOSAArch64
    } else {
        Target::LinuxAArch64
    };
    let prog = PhysMachProgram {
        atom_table: ["long_layout", "entry", "padding", "answer", "tail"]
            .map(str::to_owned)
            .to_vec(),
        functions: (0..4)
            .map(|id| PhysMachFunction {
                id: FuncId(id),
                mod_atom: 0,
                fun_atom: id + 1,
                arity: 0,
                nparams: 0,
                nrets: 1,
                frame_size: 0,
            saved_csr_mask: 0,
                num_labels: 0,
                ops: vec![MachOp::Ret],
                jump_tables: Vec::new(),
                safepoints: Vec::new(),
                regalloc: FuncRegAllocWitness {
                    func: FuncId(id),
                    frame_size: 0,
                    assignments: Vec::new(),
                },
                regalloc_source: RegAllocSource::Baseline,
                prims: Vec::new(),
            })
            .collect(),
        exports: vec![(0, 1, 0, FuncId(0)), (0, 4, 0, FuncId(3))],
        literals: Vec::new(),
        on_load: Vec::new(),
        records: Vec::new(),
    };
    let ctx = encode_context(&prog).unwrap();
    let mut codes: Vec<_> = (0..4)
        .map(|i| encode_function_code(&prog, &ctx, i, target).unwrap())
        .collect();
    let entry = [
        a64::stp_pre(a64::FP, a64::LR, a64::SP, -16),
        a64::bl(0),
        a64::bl(0),
        a64::addsub_imm(false, false, 0, 0, 1, false),
        a64::ldp_post(a64::FP, a64::LR, a64::SP, 16),
        a64::RET,
    ];
    codes[0].text = entry.into_iter().flat_map(u32::to_le_bytes).collect();
    codes[0].layout.len = codes[0].text.len() as u32;
    codes[0].func_fixups = vec![
        FuncFixup { pos: 4, func: 2 },
        FuncFixup { pos: 8, func: 2 },
    ];
    codes[1].text.resize(128 * 1024 * 1024, 0);
    codes[1].layout.len = codes[1].text.len() as u32;
    codes[2].text = [a64::movz(0, 41, 0), a64::RET]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    codes[2].layout.len = codes[2].text.len() as u32;
    codes[3].text = a64::b(0).to_le_bytes().to_vec();
    codes[3].layout.len = 4;
    codes[3].func_fixups = vec![FuncFixup { pos: 0, func: 0 }];

    let object = assemble_program(&prog, ctx, target, codes).unwrap();
    let word = |pos: u32| {
        u32::from_le_bytes(object.text[pos as usize..pos as usize + 4].try_into().unwrap())
    };
    let branch_to = |pos: u32| {
        let delta_words = ((word(pos) as i32) << 6) >> 6;
        (i64::from(pos) + 4 * i64::from(delta_words)) as u32
    };
    let veneer_target = |pos: u32| {
        let veneer = branch_to(pos);
        assert_eq!(word(veneer), a64::adr(a64::IP0, 0));
        assert_eq!(word(veneer + 12), a64::br(a64::IP0));
        (i64::from(veneer) + i64::from(word(veneer + 16) as i32)) as u32
    };
    let entry = object.funcs[0].text_offset;
    let tail = object.funcs[3].text_offset;
    assert_eq!(branch_to(entry + 4), branch_to(entry + 8));
    assert_eq!(veneer_target(entry + 4), object.funcs[2].text_offset);
    assert_eq!(veneer_target(tail), entry);
    assert_eq!(word(entry + 4) & 0xFC00_0000, a64::bl(0));
    assert_eq!(word(tail) & 0xFC00_0000, a64::b(0));

    if cfg!(target_arch = "aarch64") {
        let dir = work_dir("aarch64-branch-islands");
        let obj = dir.join("long-layout.o");
        let source = dir.join("driver.c");
        let exe = dir.join("driver");
        let entry_sym = &object.funcs[0].symbol;
        let tail_sym = &object.funcs[3].symbol;
        std::fs::write(
            &source,
            format!(
                "extern long {entry_sym}(void), {tail_sym}(void);\n\
                 int main(void) {{\n\
                     long (*volatile entry)(void) = {entry_sym};\n\
                     long (*volatile tail)(void) = {tail_sym};\n\
                     return entry() != 42 || tail() != 42;\n\
                 }}\n"
            ),
        )
        .unwrap();
        std::fs::write(&obj, write_object(&object).unwrap()).unwrap();
        run(Command::new("cc").arg(&source).arg(&obj).arg("-o").arg(&exe));
        run(&mut Command::new(&exe));
        std::fs::remove_file(&obj).unwrap();
        std::fs::remove_file(&exe).unwrap();
    }
}

fn harness_path() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/harness/e2e_harness.c")
}

fn parse_kv(s: &str) -> HashMap<String, String> {
    s.lines()
        .filter_map(|l| l.split_once('='))
        .map(|(k, v)| (k.to_string(), v.to_string()))
        .collect()
}

/// Assert the harness output (shared by the native x86-64 run and the macOS arm64 run).
pub fn check_e2e_output(kv: &HashMap<String, String>) {
    let g = |k: &str| -> i64 {
        let v = kv
            .get(k)
            .unwrap_or_else(|| panic!("missing {k} in harness output"));
        if let Some(h) = v.strip_prefix("0x") {
            u64::from_str_radix(h, 16).unwrap() as i64
        } else {
            v.parse().unwrap()
        }
    };
    let atom = |i: i64| (i << 6) | 0xB;
    assert_eq!(g("add"), 42);
    assert_eq!(
        g("add_bifs"),
        0,
        "small+small must stay on the inline fast path"
    );
    assert_eq!(g("add_overflow_is_nonvalue"), 1);
    assert_eq!(g("add_overflow_exc"), 2);
    assert_eq!(g("add_overflow_bifs"), 1);
    assert_eq!(g("fib30"), 832040);
    assert!(
        g("fib30_yields") > 0,
        "fib(30) makes 1.6M calls, must yield"
    );
    assert_eq!(g("sumloop"), 500000500000);
    assert!(
        g("sumloop_yields") >= 249,
        "1M-iteration loop must hit reduction checks"
    );
    assert_eq!(g("sumloopterm"), 500000500000);
    assert!(g("sumloopterm_yields") >= 249);
    assert_eq!(g("sumloopterm_bifs"), 0);
    assert_eq!(g("pair_tag"), 2);
    assert_eq!(g("pair_header"), 0x80);
    assert_eq!(g("pair_e0"), 1);
    assert_eq!(g("pair_e1"), 2);
    assert_eq!(g("pair_heap_words"), 3);
    assert_eq!(g("pairsum"), 42);
    assert_eq!(g("divmod_q"), 3);
    assert_eq!(g("divmod_r"), 2);
    assert_eq!(g("divmod_neg_q"), -3);
    assert_eq!(g("divmod_neg_r"), -2);
    assert_eq!(g("divmod_zero_exc"), 2);
    assert_eq!(g("divmodt_q"), 14);
    assert_eq!(g("divmodt_r"), 2);
    assert_eq!(g("divmodt_zero_nonvalue"), 1);
    assert_eq!(g("divmodt_zero_exc"), 2);
    assert_eq!(g("divmodt_zero_reason"), atom(BADARITH as i64));
    assert_eq!(g("raiser_nonvalue"), 1);
    assert_eq!(g("raiser_class"), 1);
    assert_eq!(g("raiser_reason"), 9);
    assert_eq!(g("catcher"), (9 << 4) | 0xF, "CatchValue of throw(9) is 9");
    assert_eq!(g("catcher_exc_cleared"), 1);
    assert_eq!(g("callsum8"), 128);
    assert_eq!(g("buildlist_tag"), 1);
    assert!(g("buildlist_gcs") > 0, "64-word heap must trigger gc_alloc");
    assert_eq!(
        g("buildlist_sm_found"),
        g("buildlist_gcs"),
        "every GC safepoint pc has a StackMap entry"
    );
    assert_eq!(g("buildlist_sm_missing"), 0);
    assert_eq!(
        g("buildlist_roots_ok"),
        g("buildlist_gcs"),
        "exactly the live list is a root at each GC"
    );
    assert_eq!(g("buildlist_roots_bad"), 0);
    assert_eq!(g("listsum"), 500500);
    assert_eq!(g("safediv"), 3);
    assert_eq!(g("safediv_zero"), atom(20));
    assert_eq!(g("safediv_zero_exc_cleared"), 1);
    assert_eq!(g("apply3"), 15);
    assert_eq!(g("apply3_applies"), 1);
    assert_eq!(g("drain"), 6);
    assert_eq!(g("drain_left"), 0);
    assert_eq!(g("sendrecv"), 77);
    assert_eq!(g("sendrecv_sends"), 1);
    assert_eq!(g("mul"), 42);
    assert_eq!(g("mul_bifs"), 0);
    assert_eq!(g("mul_overflow_exc"), 2);
    assert_eq!(g("mul_overflow_bifs"), 1);
    assert_eq!(g("bigbox_small"), -5);
    assert_eq!(g("bigbox_tag"), 2);
    assert_eq!(
        g("bigbox_header"),
        abi::make_header(abi::HDR_BIGNUM_POS, 1) as i64
    );
    assert_eq!(g("bigbox_mag"), 1i64 << 62);
    assert_eq!(
        g("bigbox_min_header"),
        abi::make_header(abi::HDR_BIGNUM_NEG, 1) as i64
    );
    assert_eq!(g("bigbox_min_mag") as u64, 1u64 << 63);
    assert_eq!(g("lt_small"), atom(0));
    assert_eq!(g("lt_small_bifs"), 0);
    assert_eq!(g("lt_atoms"), atom(1));
    assert_eq!(g("lt_atoms_bifs"), 1);
    assert_eq!(g("eq_same"), atom(1));
    assert_eq!(g("eq_diff"), atom(0));
    assert_eq!(g("facttail"), 1307674368000);
    assert_eq!(g("spin"), atom(29));
    assert!(
        g("spin_yields") >= 249,
        "tail-call cycles are charged at function entry"
    );
    assert_eq!(g("growstack_fib"), 8);
    assert_eq!(g("growstack_grows"), 1);
    assert_eq!(g("countlt_true"), 10000);
    assert_eq!(g("countlt_true_bifs"), 10000);
    assert_eq!(g("countlt_false"), 0);
    assert_eq!(g("countlt_small"), 10000);
    assert_eq!(g("countlt_small_bifs"), 0);
    assert_eq!(g("eqloop_same"), 10000);
    assert_eq!(g("eqloop_same_bifs"), 0);
    assert_eq!(g("eqloop_diff"), 0);
    assert_eq!(g("eqloop_diff_bifs"), 10000);
    assert_eq!(g("export_count"), 26);
    assert!(g("stackmap_count") > 0);
    assert!(g("pcln_count") >= 26);
    assert_eq!(g("perf_sumloop_1e8_value_ok"), 1);
    assert_eq!(g("done"), 1);
}

// ---------------------------------------------------------------------------------------------
// End-to-end native execution (Linux x86-64 host).
// ---------------------------------------------------------------------------------------------

#[test]
fn elf_x86_64_end_to_end_native_execution() {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        eprintln!("skipping: not an x86-64 Linux host");
        return;
    }
    let dir = work_dir("x86_64");
    let prog = compile(Target::LinuxX86_64);
    let obj = write_object(&prog).unwrap();
    let obj_path = dir.join("beamc_e2e.o");
    std::fs::write(&obj_path, &obj).unwrap();
    let exe = dir.join("e2e");
    beamc_driver::link::link(&beamc_driver::link::LinkOptions {
        target: Target::LinuxX86_64,
        inputs: vec![obj_path.clone(), harness_path()],
        runtime_libs: vec![],
        output: exe.clone(),
        extra_args: vec!["-O2".into(), "-no-pie".into()],
    })
    .expect("link with system cc");
    let out = run(&mut Command::new(&exe));
    std::fs::write(dir.join("e2e.out"), &out).unwrap();
    eprintln!("{out}");
    check_e2e_output(&parse_kv(&out));
    // Also link as PIE (default) to prove relocations are position independent.
    let exe_pie = dir.join("e2e_pie");
    beamc_driver::link::link(&beamc_driver::link::LinkOptions {
        target: Target::LinuxX86_64,
        inputs: vec![obj_path, harness_path()],
        runtime_libs: vec![],
        output: exe_pie.clone(),
        extra_args: vec!["-O2".into(), "-pie".into()],
    })
    .expect("PIE link");
    check_e2e_output(&parse_kv(&run(&mut Command::new(&exe_pie))));
}

fn arith_fixture() -> Vec<u8> {
    let p = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/arith.beam");
    std::fs::read(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// Assertions on `arith_harness.c` output (real OTP 29 `arith.beam`, compiled V1 -> V7).
pub fn check_arith_output(kv: &HashMap<String, String>) {
    let g = |k: &str| -> i64 {
        let v = kv
            .get(k)
            .unwrap_or_else(|| panic!("missing {k} in arith output"));
        match v.strip_prefix("0x") {
            Some(h) => u64::from_str_radix(h, 16).unwrap() as i64,
            None => v.parse().unwrap(),
        }
    };
    let atom = |i: i64| (i << 6) | 0xB;
    assert_eq!(g("add"), 42);
    assert_eq!(g("add_neg"), -4);
    assert_eq!(g("add_badarith_nonvalue"), 1);
    assert_eq!(g("add_badarith_class"), abi::EXC_ERROR as i64);
    assert_eq!(g("add_badarith_reason"), atom(abi::ATOM_BADARITH as i64));
    assert_eq!(g("fib0"), 0);
    assert_eq!(g("fib1"), 1);
    assert_eq!(g("fib10"), 55);
    assert_eq!(g("fib30"), 832040);
    assert!(g("fib30_yields") > 0);
    assert_eq!(g("fib30_bifs"), 0, "small arithmetic and `>=` stay inline");
    assert_eq!(g("fib_neg_nonvalue"), 1);
    assert_eq!(g("fib_neg_class"), abi::EXC_ERROR as i64);
    assert_eq!(g("fib_neg_reason"), atom(abi::ATOM_FUNCTION_CLAUSE as i64));
    assert_eq!(g("fib_atom_class"), abi::EXC_ERROR as i64);
    assert_eq!(g("fib_atom_reason"), atom(abi::ATOM_FUNCTION_CLAUSE as i64));
    assert_eq!(g("sum_loop"), 500000500000);
    assert!(
        g("sum_loop_yields") >= 249,
        "self tail calls are charged at function entry"
    );
    assert_eq!(g("sum_loop_bifs"), 0);
    assert_eq!(g("fact0"), 1);
    assert_eq!(g("fact15"), 1307674368000);
    assert_eq!(g("fact19"), 121645100408832000);
    assert_eq!(g("fact_bifs"), 0);
    assert_eq!(g("fact20_bifs"), 0, "20! fits in i64 and boxes inline as a 1-limb bignum");
    assert_eq!(g("fact20_is_boxed"), 1);
    assert_eq!(
        g("fact20_hdr"),
        abi::make_header(abi::HDR_BIGNUM_POS, 1) as i64
    );
    assert_eq!(g("fact20_limb"), 2_432_902_008_176_640_000i64);
    assert_eq!(
        g("fact21_bifs"),
        1,
        "64-bit overflow deopts to the generic multiply BIF"
    );
    assert_eq!(g("fact21_nonvalue_without_bignum_rt"), 1);
    assert_eq!(g("perf_sum_loop_1e8_ok"), 1);
    assert_eq!(g("done"), 1);
}

#[test]
fn real_arith_beam_end_to_end_native_execution() {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        eprintln!("skipping: not an x86-64 Linux host");
        return;
    }
    let beam = arith_fixture();
    // Full V1 -> V7 pipeline straight from `.beam` bytes.
    let compiled = beamc_core::compile_program(
        &[beam.as_slice()],
        Target::LinuxX86_64,
        &ProgramWitness::default(),
    )
    .unwrap_or_else(|e| panic!("compile arith.beam: [{}] {}", e.stage, e.message));
    assert!(compiled
        .funcs
        .iter()
        .any(|f| f.cabi_symbol.as_deref() == Some("beamc_cabi__arith__fib__1")));
    let dir = work_dir("arith_x86_64");
    let obj = dir.join("arith.o");
    std::fs::write(&obj, write_object(&compiled).unwrap()).unwrap();
    let exe = dir.join("arith");
    beamc_driver::link::link(&beamc_driver::link::LinkOptions {
        target: Target::LinuxX86_64,
        inputs: vec![
            obj,
            Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/harness/arith_harness.c"),
        ],
        runtime_libs: vec![],
        output: exe.clone(),
        extra_args: vec!["-O2".into()],
    })
    .expect("link arith");
    let out = run(&mut Command::new(&exe));
    std::fs::write(dir.join("arith.out"), &out).unwrap();
    eprintln!("{out}");
    check_arith_output(&parse_kv(&out));
}

#[test]
fn real_fixtures_compile_for_all_targets() {
    // Every OTP 29 fixture of PR #1 lowers, allocates, encodes and serializes on all targets.
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    let mut mods = Vec::new();
    for name in ["arith", "data_ops", "proc_ring", "native_rec"] {
        mods.push(std::fs::read(root.join(format!("{name}.beam"))).unwrap());
    }
    let slices: Vec<&[u8]> = mods.iter().map(|m| m.as_slice()).collect();
    for target in [
        Target::LinuxX86_64,
        Target::LinuxAArch64,
        Target::MacOSAArch64,
    ] {
        let p = beamc_core::compile_program(&slices, target, &ProgramWitness::default())
            .unwrap_or_else(|e| panic!("{target:?}: [{}] {}", e.stage, e.message));
        let obj = write_object(&p).unwrap();
        assert!(obj.len() > p.text.len());
        assert!(p.symbols.iter().any(|s| s.name == "beamc_record_table"));
        assert!(p.symbols.iter().any(|s| s.name == "beamc_xret"));
        if target == Target::MacOSAArch64 {
            obj_macho::parse_macho(&obj).unwrap();
        }
        if target == Target::LinuxAArch64 && have("clang") && have("ld.lld") {
            let dir = work_dir("fixtures_aarch64");
            let o = dir.join("fixtures.o");
            std::fs::write(&o, &obj).unwrap();
            let stubs = dir.join("stubs.c");
            std::fs::write(&stubs, AARCH64_STUBS).unwrap();
            let so = dir.join("stubs.o");
            run(Command::new("clang")
                .args([
                    "--target=aarch64-linux-gnu",
                    "-ffreestanding",
                    "-fPIC",
                    "-O1",
                    "-c",
                    "-o",
                ])
                .arg(&so)
                .arg(&stubs));
            run(Command::new("ld.lld")
                .args(["-m", "aarch64linux", "-shared", "--no-undefined", "-o"])
                .arg(dir.join("libfixtures.so"))
                .arg(&o)
                .arg(&so));
        }
    }
    // Objects of `arith.beam` alone for the arm64 native runs (macOS Mach-O / Linux ELF).
    for (target, name) in [
        (Target::MacOSAArch64, "arith_macos.o"),
        (Target::LinuxAArch64, "arith_linux_arm64.o"),
    ] {
        let p =
            beamc_core::compile_program(&[slices[0]], target, &ProgramWitness::default()).unwrap();
        std::fs::write(
            work_dir("arm64_objects").join(name),
            write_object(&p).unwrap(),
        )
        .unwrap();
    }
}

#[test]
fn elf_text_padding_preserves_encoded_bytes() {
    for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
        let prog = compile(target);
        let obj = write_object(&prog).unwrap();
        let text = obj_elf::read_section(&obj, ".text").unwrap();
        let read_u64 = |at| u64::from_le_bytes(obj[at..at + 8].try_into().unwrap());
        let text_header = read_u64(40) as usize + 64;
        assert_eq!(read_u64(text_header + 48), 64);
        assert_eq!(read_u64(text_header + 24) % 64, 0);
        assert_eq!(text.len(), prog.text.len().next_multiple_of(64));
        assert_eq!(&text[..prog.text.len()], &prog.text);
        let tail = &text[prog.text.len()..];
        if target == Target::LinuxX86_64 {
            assert!(tail.iter().all(|&byte| byte == 0x90));
        } else {
            assert_eq!(tail.len() % 4, 0);
            assert!(tail.as_chunks::<4>().0.iter().all(|&word| word == a64::NOP.to_le_bytes()));
        }
    }
}

/// A binutils `tool` that reads x86-64 objects: the cross `x86_64-linux-gnu-<tool>` first (on an
/// AArch64 host the native `objdump` cannot disassemble x86-64), then the native one when it lists
/// the `elf64-x86-64` target. `readelf` reads every ELF machine.
fn x86_64_binutil(tool: &str) -> Option<String> {
    let reads_x86_64 = |t: &str| {
        let help = Command::new(t).arg("--help").output();
        help.is_ok_and(|o| String::from_utf8_lossy(&o.stdout).contains("elf64-x86-64"))
    };
    let candidates = [format!("x86_64-linux-gnu-{tool}"), tool.to_string()];
    candidates
        .into_iter()
        .find(|t| have(t) && (tool == "readelf" || reads_x86_64(t)))
}

#[test]
fn elf_x86_64_readelf_and_objdump() {
    let (Some(readelf), Some(objdump)) = (x86_64_binutil("readelf"), x86_64_binutil("objdump"))
    else {
        eprintln!(
            "skipping elf_x86_64_readelf_and_objdump: no readelf/objdump that reads x86-64 \
             (install binutils, or binutils-x86-64-linux-gnu on a non-x86-64 host)"
        );
        return;
    };
    let dir = work_dir("x86_64_tools");
    let obj = write_object(&compile(Target::LinuxX86_64)).unwrap();
    let p = dir.join("t.o");
    std::fs::write(&p, &obj).unwrap();
    let re = run(Command::new(&readelf).args(["-a", "-W"]).arg(&p));
    std::fs::write(dir.join("readelf.txt"), &re).unwrap();
    assert!(re.contains("REL (Relocatable file)"));
    assert!(re.contains("Advanced Micro Devices X86-64"));
    assert!(re.contains("R_X86_64_PLT32") && re.contains("beamrt_yield_thunk"));
    assert!(re.contains("R_X86_64_64") && re.contains(".rela.data.rel.ro"));
    assert!(re.contains("beamc_cabi__bt__fib__1") && re.contains("beam__bt__fib__1"));
    assert!(
        re.contains("beamc_stackmap_table")
            && re.contains("beamc_pcln_table")
            && re.contains("beamc_export_table")
    );
    let od = run(Command::new(&objdump)
        .args(["-d", "-r", "--no-show-raw-insn", "-M", "intel"])
        .arg(&p));
    std::fs::write(dir.join("objdump.txt"), &od).unwrap();
    assert!(!od.contains("(bad)"), "objdump found undecodable bytes");
    // Soft-RT reduction check: `sub r14, 1` followed by `jle` to the yield stub.
    assert!(od.contains("sub    r14,0x1"), "reds decrement missing");
    assert!(od.contains("R_X86_64_PLT32\tbeamrt_yield_thunk"));
    assert!(
        od.contains("cmp    r10,r11") || od.contains("cmp    r10,QWORD PTR [r15+"),
        "stack/heap limit compare missing"
    );
    assert!(od.contains("jo "), "overflow check missing");
}

// ---------------------------------------------------------------------------------------------
// Encoders vs. the LLVM integrated assembler.
// ---------------------------------------------------------------------------------------------

fn assemble(triple: &str, asm: &str, name: &str) -> Vec<u8> {
    let dir = work_dir("asm");
    let s = dir.join(format!("{name}.s"));
    let o = dir.join(format!("{name}.o"));
    std::fs::write(&s, asm).unwrap();
    run(Command::new("clang")
        .arg(format!("--target={triple}"))
        .args(["-c", "-o"])
        .arg(&o)
        .arg(&s));
    obj_elf::read_section(&std::fs::read(&o).unwrap(), ".text").expect(".text")
}

#[test]
fn aarch64_encodings_match_llvm_assembler() {
    if !have("clang") {
        eprintln!("skipping: clang missing");
        return;
    }
    use a64::*;
    let bm = |v: u64| encode_bitmask(v).unwrap_or_else(|| panic!("{v:#x} should be a bitmask imm"));
    let cases: Vec<(&str, u32)> = vec![
        ("movz x3, #0x1234, lsl #16", movz(3, 0x1234, 1)),
        ("movn x5, #0x10", movn(5, 0x10, 0)),
        ("movk x7, #0xbeef, lsl #48", movk(7, 0xbeef, 3)),
        (
            "add x1, x2, #4095",
            addsub_imm(false, false, 1, 2, 4095, false),
        ),
        (
            "adds x1, x2, #1, lsl #12",
            addsub_imm(false, true, 1, 2, 1, true),
        ),
        (
            "sub sp, sp, #32",
            addsub_imm(true, false, SP, SP, 32, false),
        ),
        (
            "subs x27, x27, #1",
            addsub_imm(true, true, 27, 27, 1, false),
        ),
        ("cmp x3, #15", addsub_imm(true, true, XZR, 3, 15, false)),
        ("cmn x3, #1", addsub_imm(false, true, XZR, 3, 1, false)),
        (
            "add x16, sp, #0",
            addsub_imm(false, false, 16, SP, 0, false),
        ),
        (
            "add sp, x16, #0",
            addsub_imm(false, false, SP, 16, 0, false),
        ),
        (
            "sub x17, sp, #48",
            addsub_imm(true, false, 17, SP, 48, false),
        ),
        ("adds x1, x2, x3", addsub_reg(false, true, 1, 2, 3, 0, 0)),
        ("subs x1, x1, x16", addsub_reg(true, true, 1, 1, 16, 0, 0)),
        ("cmp x17, x15", addsub_reg(true, true, XZR, 17, 15, 0, 0)),
        (
            "cmp x16, x3, asr #63",
            addsub_reg(true, true, XZR, 16, 3, 2, 63),
        ),
        ("add x0, sp, x16, uxtx", add_ext(0, SP, 16)),
        ("and x1, x2, x3", logic_reg(0, 1, 2, 3)),
        ("mov x1, x3", mov_reg(1, 3)),
        ("eor x4, x5, x6", logic_reg(2, 4, 5, 6)),
        ("and x17, x17, #0xf", logic_imm_enc(0, 17, 17, bm(0xf))),
        ("orr x15, x15, #0xf", logic_imm_enc(1, 15, 15, bm(0xf))),
        ("and x2, x2, #0x3", logic_imm_enc(0, 2, 2, bm(3))),
        (
            "and x2, x2, #0xfffffffffffffff0",
            logic_imm_enc(0, 2, 2, bm(0xffff_ffff_ffff_fff0)),
        ),
        (
            "eor x3, x3, #0x5555555555555555",
            logic_imm_enc(2, 3, 3, bm(0x5555_5555_5555_5555)),
        ),
        (
            "orr x0, xzr, #0xff00ff00ff00ff00",
            logic_imm_enc(1, 0, XZR, bm(0xff00_ff00_ff00_ff00)),
        ),
        (
            "and x9, x9, #0x7fffffffffffffff",
            logic_imm_enc(0, 9, 9, bm(0x7fff_ffff_ffff_ffff)),
        ),
        (
            "orr x9, x9, #0x0000000300000003",
            logic_imm_enc(1, 9, 9, bm(0x0000_0003_0000_0003)),
        ),
        ("mul x1, x2, x3", madd(1, 2, 3, XZR)),
        ("msub x17, x16, x15, x17", msub(17, 16, 15, 17)),
        ("smulh x16, x17, x15", smulh(16, 17, 15)),
        ("sdiv x16, x17, x15", sdiv(16, 17, 15)),
        ("lsl x1, x1, #4", ubfm(1, 1, 60, 59)),
        ("lsl x17, x17, #6", ubfm(17, 17, 58, 57)),
        ("asr x1, x1, #4", sbfm(1, 1, 4, 63)),
        ("lsr x1, x1, #4", ubfm(1, 1, 4, 63)),
        ("cset x3, lt", cset(3, Cond::Lt)),
        ("cset x17, eq", cset(17, Cond::Eq)),
        ("cset x17, ne", cset(17, Cond::Ne)),
        ("ldr x1, [sp, #16]", ldr_uimm(1, SP, 16)),
        ("ldr x26, [x28]", ldr_uimm(26, 28, 0)),
        ("str x30, [sp, #24]", str_uimm(30, SP, 24)),
        ("str x27, [x28, #32]", str_uimm(27, 28, 32)),
        ("ldur x1, [x2, #-1]", ldur(1, 2, -1)),
        ("stur x1, [x2, #7]", stur(1, 2, 7)),
        ("ldr x1, [x2, x16]", ldr_reg(1, 2, 16)),
        ("str x1, [sp, x16]", str_reg(1, SP, 16)),
        ("stp x29, x30, [sp, #-96]!", stp_pre(29, 30, SP, -96)),
        ("stp x19, x20, [sp, #16]", stp_off(19, 20, SP, 16)),
        ("ldp x29, x30, [sp], #96", ldp_post(29, 30, SP, 96)),
        ("ldp x2, x3, [sp, #16]", ldp_off(2, 3, SP, 16)),
        ("ret", RET),
        ("brk #0", BRK0),
        ("nop", NOP),
        ("b .+8", b(2)),
        ("b .-4", b(-1)),
        ("bl .+16", bl(4)),
        ("b.vs .+12", b_cond(Cond::Ovf, 3)),
        ("b.ne .-8", b_cond(Cond::Ne, -2)),
        ("b.le .+4", b_cond(Cond::Le, 1)),
        ("b.hi .+4", b_cond(Cond::Ugt, 1)),
        ("b.lo .+4", b_cond(Cond::Ult, 1)),
        ("b.lt .+4", b_cond(Cond::Lt, 1)),
        ("adr x16, .+20", adr(16, 20)),
        ("adr x16, .-3", adr(16, -3)),
    ];
    let asm: String = cases.iter().map(|(s, _)| format!("    {s}\n")).collect();
    let bytes = assemble("aarch64-linux-gnu", &asm, "a64_cases");
    assert_eq!(bytes.len(), cases.len() * 4);
    for (k, (txt, word)) in cases.iter().enumerate() {
        let got = u32::from_le_bytes(bytes[4 * k..4 * k + 4].try_into().unwrap());
        assert_eq!(
            *word, got,
            "`{txt}`: beamc {word:#010x} vs llvm-mc {got:#010x}"
        );
    }
    // Logical immediates: every encodable pattern agrees with LLVM; unencodable ones are rejected.
    let mut vals = vec![];
    for size in [2u32, 4, 8, 16, 32, 64] {
        for ones in 1..size {
            for rot in [0, 1, size / 2, size - 1] {
                let elt: u64 = if ones == 64 {
                    u64::MAX
                } else {
                    (1u64 << ones) - 1
                };
                let mask = if size == 64 {
                    u64::MAX
                } else {
                    (1u64 << size) - 1
                };
                let rotated =
                    ((elt >> (rot % size)) | (elt << ((size - rot % size) % size))) & mask;
                let mut v = 0u64;
                let mut s = 0;
                while s < 64 {
                    v |= rotated << s;
                    s += size;
                }
                if !vals.contains(&v) {
                    vals.push(v);
                }
            }
        }
    }
    let asm: String = vals
        .iter()
        .map(|v| format!("    and x1, x2, #{v:#x}\n"))
        .collect();
    let bytes = assemble("aarch64-linux-gnu", &asm, "a64_bitmask");
    for (k, v) in vals.iter().enumerate() {
        let got = u32::from_le_bytes(bytes[4 * k..4 * k + 4].try_into().unwrap());
        assert_eq!(logic_imm_enc(0, 1, 2, bm(*v)), got, "bitmask {v:#x}");
    }
    for bad in [0u64, u64::MAX, 0x1234, 0x5, 0xF0F0_0000_0000_0001] {
        assert!(encode_bitmask(bad).is_none(), "{bad:#x} must not encode");
    }
}

/// Interpret movz/movn/movk/orr-imm sequences produced by `mov_imm` and check the value.
#[test]
fn aarch64_mov_imm_sequences_materialize_exact_values() {
    let decode_bitmask = |n: u32, immr: u32, imms: u32| -> u64 {
        let combined = (n << 6) | (!imms & 0x3F);
        let len = 31 - combined.leading_zeros();
        let size = 1u32 << len;
        let s = imms & (size - 1);
        let r = immr & (size - 1);
        let elt: u64 = if s + 1 == 64 {
            u64::MAX
        } else {
            (1u64 << (s + 1)) - 1
        };
        let mask = if size == 64 {
            u64::MAX
        } else {
            (1u64 << size) - 1
        };
        let rot = if r == 0 {
            elt
        } else {
            ((elt >> r) | (elt << (size - r))) & mask
        };
        let mut v = 0;
        let mut k = 0;
        while k < 64 {
            v |= rot << k;
            k += size;
        }
        v
    };
    let mut rng: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut samples = vec![
        0u64,
        1,
        0xFFFF,
        0x10000,
        u64::MAX,
        u64::MAX - 1,
        0x13,
        0x4B,
        1 << 63,
        (1 << 63) - 1,
        0xFFFF_FFFF_0000_0000,
        0x0000_FFFF_FFFF_0000,
        0x1234_5678_9ABC_DEF0,
    ];
    for _ in 0..2000 {
        rng ^= rng << 13;
        rng ^= rng >> 7;
        rng ^= rng << 17;
        samples.push(rng);
        samples.push(rng & 0xFFFF_0000_FFFF);
        samples.push(!(rng & 0xFFFF));
    }
    for v in samples {
        let mut e = a64::A64Emitter::new();
        e.mov_imm(5, v);
        assert!(e.buf.len() <= 16);
        let mut x: u64 = 0;
        for w in e.buf.chunks(4) {
            let w = u32::from_le_bytes(w.try_into().unwrap());
            assert_eq!(w & 31, 5);
            let imm16 = ((w >> 5) & 0xFFFF) as u64;
            let hw = (w >> 21) & 3;
            match w & 0xFF80_0000 {
                0xD280_0000 => x = imm16 << (16 * hw),
                0x9280_0000 => x = !(imm16 << (16 * hw)),
                0xF280_0000 => x = (x & !(0xFFFFu64 << (16 * hw))) | (imm16 << (16 * hw)),
                _ => {
                    assert_eq!(w & 0xFF80_03E0, 0xB200_03E0, "unexpected word {w:#x}");
                    x = decode_bitmask((w >> 22) & 1, (w >> 16) & 63, (w >> 10) & 63);
                }
            }
        }
        assert_eq!(x, v, "mov_imm({v:#x})");
    }
}

#[test]
fn x86_64_encodings_match_llvm_assembler() {
    if !have("clang") {
        eprintln!("skipping: clang missing");
        return;
    }
    type Case = (&'static str, Box<dyn Fn(&mut X86Emitter)>);
    let cases: Vec<Case> = vec![
        ("mov rax, rbx", Box::new(|e| e.mov_rr(0, 3))),
        ("mov r10, rdi", Box::new(|e| e.mov_rr(10, 7))),
        ("mov rsp, r11", Box::new(|e| e.mov_rr(4, 11))),
        ("mov r10d, 0x13", Box::new(|e| e.mov_ri(10, 0x13))),
        ("mov rax, -5", Box::new(|e| e.mov_ri(0, (-5i64) as u64))),
        (
            "movabs r11, 0x123456789abcdef0",
            Box::new(|e| e.mov_ri(11, 0x1234_5678_9abc_def0)),
        ),
        (
            "mov rax, qword ptr [rsp + 8]",
            Box::new(|e| e.load(0, 4, 8)),
        ),
        (
            "mov r14, qword ptr [r15 + 0x20]",
            Box::new(|e| e.load(14, 15, 0x20)),
        ),
        ("mov rcx, qword ptr [r13]", Box::new(|e| e.load(1, 13, 0))),
        (
            "mov rdx, qword ptr [r12 + 0x100]",
            Box::new(|e| e.load(2, 12, 0x100)),
        ),
        (
            "mov rsi, qword ptr [rbp - 8]",
            Box::new(|e| e.load(6, 5, -8)),
        ),
        (
            "mov r10, qword ptr [rcx - 1]",
            Box::new(|e| e.load(10, 1, -1)),
        ),
        (
            "mov qword ptr [r15 + 0x58], rsp",
            Box::new(|e| e.store(4, 15, 0x58)),
        ),
        (
            "mov qword ptr [r13 + 8], r10",
            Box::new(|e| e.store(10, 13, 8)),
        ),
        ("mov qword ptr [rsp], rdi", Box::new(|e| e.store(7, 4, 0))),
        ("lea r10, [rsp - 24]", Box::new(|e| e.lea(10, 4, -24))),
        ("lea r10, [r13 + 0x10]", Box::new(|e| e.lea(10, 13, 0x10))),
        ("lea rax, [r13 + 2]", Box::new(|e| e.lea(0, 13, 2))),
        ("add r10, r11", Box::new(|e| e.alu_rr(AluOp::Add, 10, 11))),
        ("sub r11, r10", Box::new(|e| e.alu_rr(AluOp::Sub, 11, 10))),
        ("and r10, r11", Box::new(|e| e.alu_rr(AluOp::And, 10, 11))),
        ("or rbx, r12", Box::new(|e| e.alu_rr(AluOp::Or, 3, 12))),
        ("xor r10, r11", Box::new(|e| e.alu_rr(AluOp::Xor, 10, 11))),
        ("imul r11, r10", Box::new(|e| e.alu_rr(AluOp::Mul, 11, 10))),
        ("sub r14, 1", Box::new(|e| e.alu_ri(AluOp::Sub, 14, 1))),
        ("and r10, 15", Box::new(|e| e.alu_ri(AluOp::And, 10, 15))),
        ("or r11, 15", Box::new(|e| e.alu_ri(AluOp::Or, 11, 15))),
        ("add r13, 16", Box::new(|e| e.alu_ri(AluOp::Add, 13, 16))),
        ("sub rsp, 4104", Box::new(|e| e.alu_ri(AluOp::Sub, 4, 4104))),
        ("add rsp, 24", Box::new(|e| e.alu_ri(AluOp::Add, 4, 24))),
        ("cmp r10, 0x13", Box::new(|e| e.cmp_ri(10, 0x13))),
        ("cmp rax, 0x4b", Box::new(|e| e.cmp_ri(0, 0x4b))),
        ("cmp r11, -1", Box::new(|e| e.cmp_ri(11, -1))),
        ("cmp r10, r11", Box::new(|e| e.cmp_rr(10, 11))),
        ("shl r10, 4", Box::new(|e| e.shift(ShiftOp::Shl, 10, 4))),
        ("sar r11, 4", Box::new(|e| e.shift(ShiftOp::Sar, 11, 4))),
        ("shr rax, 6", Box::new(|e| e.shift(ShiftOp::Shr, 0, 6))),
        (
            "setl r10b\n movzx r10, r10b",
            Box::new(|e| e.setcc(Cond::Lt, 10)),
        ),
        (
            "sete sil\n movzx rsi, sil",
            Box::new(|e| e.setcc(Cond::Eq, 6)),
        ),
        (
            "seto al\n movzx rax, al",
            Box::new(|e| e.setcc(Cond::Ovf, 0)),
        ),
        ("push r12", Box::new(|e| e.push_reg(12))),
        ("push rbx", Box::new(|e| e.push_reg(3))),
        ("pop r15", Box::new(|e| e.pop_reg(15))),
        ("cqo", Box::new(|e| e.cqo())),
        ("idiv r11", Box::new(|e| e.idiv(11))),
        ("ret", Box::new(|e| e.ret())),
        ("ud2", Box::new(|e| e.ud2())),
    ];
    let mut mine = Vec::new();
    let mut asm = String::from(".intel_syntax noprefix\n");
    for (txt, f) in &cases {
        let mut e = X86Emitter::new();
        f(&mut e);
        mine.push(e.buf);
        asm.push_str(&format!("    {txt}\n"));
    }
    let bytes = assemble("x86_64-linux-gnu", &asm, "x86_cases");
    let mut off = 0;
    for (k, (txt, _)) in cases.iter().enumerate() {
        let n = mine[k].len();
        assert_eq!(&bytes[off..off + n], &mine[k][..], "`{txt}`");
        off += n;
    }
    assert_eq!(off, bytes.len());
    // Branch encodings are rel32 by construction.
    let mut e = X86Emitter::new();
    let p = e.jcc32(Cond::Ovf);
    assert_eq!(&e.buf[..p], &[0x0F, 0x80]);
    let mut e = X86Emitter::new();
    e.jmp32();
    e.call32();
    assert_eq!(e.buf[0], 0xE9);
    assert_eq!(e.buf[5], 0xE8);
}

// ---------------------------------------------------------------------------------------------
// AArch64 objects: ELF via ld.lld, Mach-O structure + ld64.lld.
// ---------------------------------------------------------------------------------------------

const AARCH64_STUBS: &str = r#"
typedef unsigned long u64;
void beamrt_yield_thunk(void *c) {}
void beamrt_gc_alloc_thunk(void *c, u64 w) {}
void beamrt_grow_stack_thunk(void *c, u64 b) {}
void beamrt_raise_thunk(void *c, u64 k, u64 r) {}
u64 beamrt_bif_add_thunk(void *c, u64 a, u64 b) { return 0x13; }
u64 beamrt_bif_sub_thunk(void *c, u64 a, u64 b) { return 0x13; }
u64 beamrt_bif_mul_thunk(void *c, u64 a, u64 b) { return 0x13; }
u64 beamrt_bif_int_div_thunk(void *c, u64 a, u64 b) { return 0x13; }
u64 beamrt_bif_rem_thunk(void *c, u64 a, u64 b) { return 0x13; }
long beamrt_bif_cmp_thunk(void *c, u64 a, u64 b, u64 exact) { return 0; }
u64 beamrt_apply_mfa_thunk(void *c, u64 m, u64 f, u64 n) { return 0; }
u64 beamrt_apply_mfa_packed_thunk(void *c, u64 packed) { return 0; }
u64 beamrt_call_bif_direct(void *c, unsigned key, u64 a, u64 b, u64 d) { return 0; }
u64 beamrt_apply_fun_thunk(void *c, u64 fun, u64 n) { return 0; }
u64 beamrt_make_fun_thunk(void *c, u64 xentry, u64 arity, u64 nfree) { return 0x13; }
u64 beamrt_prim_thunk(void *c, u64 desc, u64 nargs) { return 0; }
u64 beamrt_send_thunk(void *c, u64 p, u64 m, u64 u) { return m; }
u64 beamrt_recv_peek_thunk(void *c) { return 0x13; }
u64 beamrt_recv_next_thunk(void *c) { return 0; }
u64 beamrt_recv_wait_thunk(void *c, u64 t, u64 ig) { return 1; }
void beamrt_recv_remove_thunk(void *c) {}
u64 beamrt_bs_start_match_thunk(void *c, void *ms, u64 bin) { return 0x0B; }
u64 beamrt_bs_match_thunk(void *c, void *ms, unsigned op, u64 size, unsigned flags) { return 0x13; }
u64 beamrt_flatmap_put1_thunk(void *c, u64 m, u64 k, u64 v) { return 0; }
u64 beamrt_flatmap_get1_thunk(void *c, u64 m, u64 k) { return 0; }
"#;

#[test]
fn elf_aarch64_object_links_with_lld() {
    if !have("clang") || !have("ld.lld") {
        eprintln!("skipping: clang/ld.lld missing");
        return;
    }
    let dir = work_dir("aarch64_elf");
    let prog = compile(Target::LinuxAArch64);
    assert!(prog
        .relocs
        .iter()
        .all(|r| r.kind == beamc_core::encode::RelocKind::AArch64Call26));
    let obj = write_object(&prog).unwrap();
    let p = dir.join("beamc_e2e.o");
    std::fs::write(&p, &obj).unwrap();
    let re = run(Command::new("readelf").args(["-a", "-W"]).arg(&p));
    std::fs::write(dir.join("readelf.txt"), &re).unwrap();
    assert!(re.contains("AArch64"));
    assert!(re.contains("R_AARCH64_CALL26") && re.contains("R_AARCH64_ABS64"));
    let stubs = dir.join("stubs.c");
    std::fs::write(&stubs, AARCH64_STUBS).unwrap();
    let stubs_o = dir.join("stubs.o");
    run(Command::new("clang")
        .args([
            "--target=aarch64-linux-gnu",
            "-ffreestanding",
            "-fPIC",
            "-O1",
            "-c",
            "-o",
        ])
        .arg(&stubs_o)
        .arg(&stubs));
    let so = dir.join("libbeamc_e2e.so");
    run(Command::new("ld.lld")
        .args(["-m", "aarch64linux", "-shared", "--no-undefined", "-o"])
        .arg(&so)
        .arg(&p)
        .arg(&stubs_o));
    let syms = run(Command::new("readelf").args(["--dyn-syms", "-W"]).arg(&so));
    assert!(syms.contains("beamc_cabi__bt__fib__1"));
    // Every BL to a runtime helper was resolved by the linker: no remaining zero imm26.
    let text = obj_elf::read_section(&std::fs::read(&so).unwrap(), ".text").unwrap();
    let bls = text
        .chunks(4)
        .filter(|w| (u32::from_le_bytes((*w).try_into().unwrap()) & 0xFC00_0000) == 0x9400_0000);
    assert!(bls.clone().count() > 10);
    assert!(bls
        .into_iter()
        .all(|w| u32::from_le_bytes(w.try_into().unwrap()) != 0x9400_0000));
}

#[test]
fn macho_arm64_object_structure() {
    let prog = compile(Target::MacOSAArch64);
    let obj = write_object(&prog).unwrap();
    let dir = work_dir("macho");
    std::fs::write(dir.join("beamc_e2e.o"), &obj).unwrap();
    let m = obj_macho::parse_macho(&obj).unwrap();
    assert_eq!(m.cputype, obj_macho::CPU_TYPE_ARM64);
    assert_eq!(m.filetype, obj_macho::MH_OBJECT);
    assert_eq!(
        m.load_commands,
        vec![
            obj_macho::LC_SEGMENT_64,
            obj_macho::LC_BUILD_VERSION,
            obj_macho::LC_SYMTAB,
            obj_macho::LC_DYSYMTAB
        ]
    );
    let names: Vec<_> = m
        .sections
        .iter()
        .map(|s| format!("{},{}", s.0, s.1))
        .collect();
    assert_eq!(
        names,
        vec!["__TEXT,__text", "__TEXT,__const", "__DATA,__const"]
    );
    let (_, _, addr, size, offset, align) = m.sections[0];
    assert_eq!(size as usize, prog.text.len().next_multiple_of(64));
    assert_eq!(align, 6);
    assert_eq!(addr % 64, 0);
    assert_eq!(offset % 64, 0);
    let text = &obj[offset as usize..offset as usize + size as usize];
    assert_eq!(&text[..prog.text.len()], &prog.text);
    let tail = &text[prog.text.len()..];
    assert_eq!(tail.len() % 4, 0);
    assert!(tail.as_chunks::<4>().0.iter().all(|&word| word == a64::NOP.to_le_bytes()));
    assert!(
        m.symbols.iter().all(|s| s.0.starts_with('_')),
        "Darwin symbols need a leading underscore"
    );
    let sym = |n: &str| {
        m.symbols
            .iter()
            .position(|s| s.0 == n)
            .unwrap_or_else(|| panic!("{n} missing")) as u32
    };
    let yield_idx = sym("_beamrt_yield_thunk");
    assert!(
        m.symbols[yield_idx as usize].1 == 0x01,
        "runtime helper is N_UNDF|N_EXT"
    );
    assert_eq!(m.symbols[sym("_beamc_cabi__bt__fib__1") as usize].1, 0x0F);
    // BRANCH26 (type 2, pcrel, 4 bytes, extern) against helpers; UNSIGNED pointers in __DATA,__const.
    let raise_idx = sym("_beamrt_raise_thunk");
    assert_eq!(m.symbols[raise_idx as usize].1, 0x01);
    let br: Vec<_> = m.relocs.iter().filter(|r| r.0 == 1).collect();
    assert!(br
        .iter()
        .all(|r| r.6 == obj_macho::ARM64_RELOC_BRANCH26 && r.3 && r.4 == 2 && r.5));
    assert!(br.iter().any(|r| r.2 == yield_idx));
    assert!(br.iter().any(|r| r.2 == raise_idx));
    let ptrs: Vec<_> = m.relocs.iter().filter(|r| r.0 == 3).collect();
    assert_eq!(ptrs.len(), prog.relro_relocs.len());
    assert!(ptrs
        .iter()
        .all(|r| r.6 == obj_macho::ARM64_RELOC_UNSIGNED && !r.3 && r.4 == 3));
    // Page/pageoff relocations map to ARM64_RELOC_PAGE21 / PAGEOFF12.
    let mut p2 = prog.clone();
    p2.relocs.push(beamc_core::encode::Relocation {
        offset: 0,
        symbol: "beamc_atom_table".into(),
        kind: beamc_core::encode::RelocKind::AArch64AdrpPage21,
        addend: 0,
    });
    p2.relocs.push(beamc_core::encode::Relocation {
        offset: 4,
        symbol: "beamc_atom_table".into(),
        kind: beamc_core::encode::RelocKind::AArch64AddLo12,
        addend: 0,
    });
    let m2 = obj_macho::parse_macho(&write_object(&p2).unwrap()).unwrap();
    assert!(m2
        .relocs
        .iter()
        .any(|r| r.6 == obj_macho::ARM64_RELOC_PAGE21 && r.3));
    assert!(m2
        .relocs
        .iter()
        .any(|r| r.6 == obj_macho::ARM64_RELOC_PAGEOFF12 && !r.3));
    // x18 is never written: no instruction has Rd = x18 (bits 0..4) in a data-processing form.
    let text = &prog.text;
    for w in text.chunks(4) {
        let w = u32::from_le_bytes(w.try_into().unwrap());
        let is_branch = (w & 0x7C00_0000) == 0x1400_0000 || (w & 0xFF00_0010) == 0x5400_0000;
        if !is_branch && w != a64::RET && w != a64::BRK0 {
            assert_ne!(w & 31, 18, "instruction {w:#010x} targets x18");
        }
    }
    if have("ld64.lld") {
        let out = dir.join("libbeamc_e2e.dylib");
        let o = Command::new("ld64.lld")
            .args([
                "-arch",
                "arm64",
                "-platform_version",
                "macos",
                "11.0",
                "11.0",
                "-dylib",
                "-undefined",
                "dynamic_lookup",
                "-o",
            ])
            .arg(&out)
            .arg(dir.join("beamc_e2e.o"))
            .output()
            .unwrap();
        assert!(
            o.status.success(),
            "ld64.lld: {}",
            String::from_utf8_lossy(&o.stderr)
        );
    }
}

// ---------------------------------------------------------------------------------------------
// V4 soft-RT lowering.
// ---------------------------------------------------------------------------------------------

fn tiny_loop(with_check: bool) -> SsaFunction {
    let (mut f, b0, p) = Fb::new(0, 0, &[I], &[I], CallConv::UnboxedWorker);
    let (b1, lp) = f.block(&[I]);
    let (b2, _) = f.block(&[]);
    f.t(
        b0,
        SsaTerm::Jump {
            target: b1,
            args: vec![p[0]],
        },
    );
    if with_check {
        f.i(b1, SsaInstr::RedsCheck { cost: 1 });
    }
    let z = f.small(b1, I, 0);
    let c = f.v(B);
    f.i(
        b1,
        SsaInstr::CmpEq {
            dst: c,
            lhs: lp[0],
            rhs: z,
        },
    );
    let (b3, _) = f.block(&[]);
    f.branch(b1, c, b2, vec![], b3, vec![]);
    let one = f.small(b3, I, 1);
    let n = f.bin(b3, I, "sub", lp[0], one, None);
    f.t(
        b3,
        SsaTerm::Jump {
            target: b1,
            args: vec![n],
        },
    );
    f.t(b2, SsaTerm::Return(vec![lp[0]]));
    f.done()
}

#[test]
fn cycle_reduction_checker_rejects_unchecked_loops_and_inserter_fixes_them() {
    let raw = tiny_loop(false);
    assert!(
        lower_rt::verify_cycle_reductions(&raw).is_err(),
        "loop without RedsCheck must be rejected"
    );
    let fixed = lower_rt::insert_cycle_reductions(&raw);
    lower_rt::verify_cycle_reductions(&fixed).unwrap();
    assert!(
        matches!(fixed.blocks[1].instrs[0], SsaInstr::RedsCheck { cost: 1 }),
        "loop header gets the check"
    );
    assert!(
        matches!(fixed.blocks[0].instrs[0], SsaInstr::RedsCheck { cost: 1 }),
        "entry charges one reduction"
    );
    // A check placed *after* a side exit does not cover a cycle through that exit.
    let (mut f, b0, p) = Fb::new(0, 0, &[T], &[T], CallConv::Boxed);
    let (b1, lp) = f.block(&[T]);
    f.t(
        b0,
        SsaTerm::Jump {
            target: b1,
            args: vec![p[0]],
        },
    );
    let u = f.v(I);
    f.i(
        b1,
        SsaInstr::UnboxI64 {
            dst: u,
            src: lp[0],
            fail: b1,
        },
    );
    let _ = u;
    f.i(b1, SsaInstr::RedsCheck { cost: 1 });
    f.t(b1, SsaTerm::Return(vec![lp[0]]));
    // b1 has params, so the self side-exit is structurally invalid; build the zero-param variant.
    let mut g = f.done();
    g.blocks[1].params.clear();
    g.blocks[0].term = SsaTerm::Jump {
        target: BlockId(1),
        args: vec![],
    };
    g.blocks[1].instrs[0] = SsaInstr::UnboxI64 {
        dst: u,
        src: p[0],
        fail: BlockId(1),
    };
    g.blocks[1].term = SsaTerm::Return(vec![p[0]]);
    assert!(
        lower_rt::verify_cycle_reductions(&g).is_err(),
        "check after the side exit must not count"
    );
    let g2 = lower_rt::insert_cycle_reductions(&g);
    lower_rt::verify_cycle_reductions(&g2).unwrap();
    // Already-checked loop is accepted as-is.
    lower_rt::verify_cycle_reductions(&lower_rt::insert_cycle_reductions(&tiny_loop(true)))
        .unwrap();
}

#[test]
fn heap_checks_cover_allocation_runs_and_stackmaps_omit_scalars() {
    let prog = test_program();
    let low: LowProgram = lower_rt::lower_program(&prog, Target::LinuxX86_64).unwrap();
    // buildlist loop body: HeapCheck(4) = BoxI64 (2, bignum worst case) + cons (2) before the run.
    let bl = &low.functions[12].ssa;
    let body = &bl.blocks[4].instrs;
    assert!(
        matches!(body[0], SsaInstr::HeapCheck { words: 4 }),
        "got {:?}",
        body[0]
    );
    lower_rt::verify_heap_checks(bl).unwrap();
    let mut broken = bl.clone();
    broken.blocks[4].instrs[0] = SsaInstr::HeapCheck { words: 3 };
    assert!(lower_rt::verify_heap_checks(&broken).is_err());
    // Its HeapCheck safepoint keeps the list (Term) as a root but omits the unboxed counter.
    let sp = low.functions[12]
        .safepoints
        .iter()
        .find(|s| s.block == 4 && s.instr == 0)
        .expect("heap safepoint");
    assert_eq!(sp.roots.len(), 1);
    assert_eq!(sp.roots[0].1, GcRootKind::TaggedTerm);
    assert_eq!(bl.val_types[sp.roots[0].0 .0 as usize], ValType::Term);
    // fib: n is live across the first recursive call (root), r1 across the second.
    let fib = &low.functions[1];
    let calls: Vec<_> = fib.safepoints.iter().filter(|s| s.block == 2).collect();
    assert!(calls
        .iter()
        .all(|s| s.roots.iter().all(|r| r.1 == GcRootKind::TaggedTerm)));
    assert!(calls.iter().any(|s| s.roots.len() == 1));
    // Use-before-def and non-SSA inputs are rejected.
    let mut bad = prog.functions[0].clone();
    bad.blocks[0].instrs.insert(
        0,
        SsaInstr::Add {
            dst: ValId(2),
            lhs: ValId(0),
            rhs: ValId(1),
            overflow: None,
        },
    );
    assert!(lower_rt::lower_function(&bad).is_err());
    let mut undef = prog.functions[0].clone();
    undef.val_types.push(T);
    undef.blocks[0].term = SsaTerm::Return(vec![ValId(3)]);
    assert!(lower_rt::lower_function(&undef).is_err());
}

// ---------------------------------------------------------------------------------------------
// V6 RegAlloc validator.
// ---------------------------------------------------------------------------------------------

#[test]
fn regalloc_validator_accepts_valid_and_rejects_invalid_witnesses() {
    let prog = test_program();
    let low = lower_rt::lower_program(&prog, Target::LinuxX86_64).unwrap();
    for target in [Target::LinuxX86_64, Target::LinuxAArch64] {
        let base = mach::select_and_validate(&low, target, &[]).unwrap();
        assert!(base
            .functions
            .iter()
            .all(|f| f.regalloc_source == RegAllocSource::Baseline));
        // Feeding the baseline allocation back as an oracle witness is accepted.
        let ws: Vec<FuncRegAllocWitness> =
            base.functions.iter().map(|f| f.regalloc.clone()).collect();
        let with = mach::select_and_validate(&low, target, &ws).unwrap();
        assert!(with
            .functions
            .iter()
            .all(|f| f.regalloc_source == RegAllocSource::Witness));
        assert_eq!(with.functions[1].ops, base.functions[1].ops);
        let fib = &low.functions[1].ssa;
        let lv = lower_rt::compute_liveness(fib);
        let good = &ws[1];
        mach::validate_regalloc(fib, &lv, target, good).unwrap();
        let ri = mach::reg_info(target);
        // 1. Pinned register (ctx / reds / heap) is rejected.
        for pinned in [ri.ctx, ri.reds, ri.heap, ri.s0, ri.s1] {
            let mut w = good.clone();
            let k = w
                .assignments
                .iter()
                .position(|a| matches!(a.1, PhysLoc::Reg(_)))
                .unwrap();
            w.assignments[k].1 = PhysLoc::Reg(pinned);
            assert!(
                mach::validate_regalloc(fib, &lv, target, &w).is_err(),
                "pinned/scratch r{pinned} accepted"
            );
        }
        if target != Target::LinuxX86_64 {
            let mut w = good.clone();
            let k = w
                .assignments
                .iter()
                .position(|a| matches!(a.1, PhysLoc::Reg(_)))
                .unwrap();
            w.assignments[k].1 = PhysLoc::Reg(18);
            assert!(
                mach::validate_regalloc(fib, &lv, target, &w).is_err(),
                "x18 accepted"
            );
        }
        // 2. Two simultaneously-live values in one register.
        let mut w = good.clone();
        let live_pair = {
            // n (param) and `two` are both live at the CmpLt.
            let n = fib.blocks[0].params[0];
            let two = match fib.blocks[0]
                .instrs
                .iter()
                .find(|i| matches!(i, SsaInstr::ConstSmall { .. }))
                .unwrap()
            {
                SsaInstr::ConstSmall { dst, .. } => *dst,
                _ => unreachable!(),
            };
            (n, two)
        };
        let loc_n = w.assignments.iter().find(|a| a.0 == live_pair.0).unwrap().1;
        let k = w
            .assignments
            .iter()
            .position(|a| a.0 == live_pair.1)
            .unwrap();
        w.assignments[k].1 = loc_n;
        assert!(
            mach::validate_regalloc(fib, &lv, target, &w).is_err(),
            "interference accepted"
        );
        // 3. Value live across a call kept in a (caller-saved) register: r1 = fib(n-1) is live
        //    across the second recursive call.
        let r1 = fib.blocks[2]
            .instrs
            .iter()
            .find_map(|i| match i {
                SsaInstr::CallDirect { dsts, .. } => Some(dsts[0]),
                _ => None,
            })
            .unwrap();
        let mut w = good.clone();
        let k = w.assignments.iter().position(|a| a.0 == r1).unwrap();
        let caller_saved_reg = ri
            .alloc
            .iter()
            .copied()
            .find(|&r| !mach::is_csr(target, r))
            .unwrap();
        w.assignments[k].1 = PhysLoc::Reg(caller_saved_reg);
        assert!(
            mach::validate_regalloc(fib, &lv, target, &w).is_err(),
            "value across safepoint in caller-saved register accepted"
        );
        // 4. Spill slot outside the frame / misaligned; unsorted; missing value.
        let mut w = good.clone();
        w.assignments[0].1 = PhysLoc::SpillSlot(w.frame_size as i32);
        assert!(mach::validate_regalloc(fib, &lv, target, &w).is_err());
        let mut w = good.clone();
        w.assignments[0].1 = PhysLoc::SpillSlot(4);
        assert!(mach::validate_regalloc(fib, &lv, target, &w).is_err());
        let mut w = good.clone();
        w.assignments.swap(0, 1);
        assert!(mach::validate_regalloc(fib, &lv, target, &w).is_err());
        let mut w = good.clone();
        w.assignments.remove(2);
        assert!(mach::validate_regalloc(fib, &lv, target, &w).is_err());
        // 5. FPR locations (canonical `Reg(32..64)`) and out-of-range numbers are rejected.
        for fr in [
            mach::FPR_BASE,
            mach::FPR_BASE + 15,
            mach::REG_LIMIT - 1,
            mach::REG_LIMIT,
            255,
        ] {
            let mut w = good.clone();
            let k = w
                .assignments
                .iter()
                .position(|a| matches!(a.1, PhysLoc::Reg(_)))
                .unwrap();
            w.assignments[k].1 = PhysLoc::Reg(fr);
            assert!(
                mach::validate_regalloc(fib, &lv, target, &w).is_err(),
                "Reg({fr}) accepted"
            );
            let mut ws3 = ws.clone();
            ws3[1] = w;
            let fb = mach::select_and_validate(&low, target, &ws3).unwrap();
            assert_eq!(
                fb.functions[1].regalloc_source,
                RegAllocSource::BaselineAfterRejectedWitness
            );
        }
        // A rejected witness falls back to the baseline allocator instead of failing.
        let mut ws2 = ws.clone();
        ws2[1].assignments[0].1 = PhysLoc::Reg(ri.ctx);
        let fb = mach::select_and_validate(&low, target, &ws2).unwrap();
        assert_eq!(
            fb.functions[1].regalloc_source,
            RegAllocSource::BaselineAfterRejectedWitness
        );
        assert_eq!(fb.functions[1].ops, base.functions[1].ops);
    }
}

#[test]
fn stackmaps_and_pcln_are_emitted_per_safepoint() {
    for target in [
        Target::LinuxX86_64,
        Target::LinuxAArch64,
        Target::MacOSAArch64,
    ] {
        let p = compile(target);
        let mut pcs: Vec<u32> = p.stack_maps.iter().map(|s| s.pc_offset).collect();
        let n = pcs.len();
        assert!(n > 40, "{target:?}: {n} stack maps");
        pcs.dedup();
        assert_eq!(pcs.len(), n, "pc offsets unique");
        for sm in &p.stack_maps {
            assert!((sm.pc_offset as usize) <= p.text.len());
            for r in &sm.roots {
                match r.loc_kind {
                    abi::GcLocKind::StackSlot => {
                        assert!(r.reg_or_slot >= 0 && (r.reg_or_slot as u16) < sm.frame_size);
                    }
                    abi::GcLocKind::PhysReg => {
                        assert!(
                            r.reg_or_slot >= 0
                                && (r.reg_or_slot as usize) < mach::csr_regs(target).len()
                        );
                    }
                    abi::GcLocKind::SavedCsrMask => {
                        assert!(
                            r.reg_or_slot > 0
                                && (r.reg_or_slot as u32) < (1u32 << mach::csr_regs(target).len())
                        );
                    }
                }
            }
        }
        // Every pcln entry after a function start maps a safepoint pc.
        for pc in p
            .pcln
            .iter()
            .filter(|e| !p.funcs.iter().any(|f| f.text_offset == e.pc_offset))
        {
            assert!(p.stack_maps.iter().any(|s| s.pc_offset == pc.pc_offset));
            assert_eq!(pc.inline_parent, -1);
        }
        assert!(p.funcs.iter().all(|f| f.text_len > 0));
        assert_eq!(
            p.funcs.iter().filter(|f| f.cabi_symbol.is_some()).count(),
            25,
            "sum8 (8 args) has no C wrapper"
        );
    }
}

#[test]
fn symbol_mangling_is_injective() {
    let mut s = String::new();
    beamc_core::encode::mangle_into(&mut s, "Elixir.Foo_bar+");
    assert_eq!(s, "Elixir_2eFoo_5fbar_2b");
    assert!(!s.contains("__"));
}

// ---------------------------------------------------------------------------------------------
// CAS.
// ---------------------------------------------------------------------------------------------

#[test]
fn cas_sha256_vectors_and_roundtrip() {
    assert_eq!(
        beamc_driver::cas::hex(&Sha256::digest(b"")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        beamc_driver::cas::hex(&Sha256::digest(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    let long = vec![b'a'; 1_000_000];
    assert_eq!(
        beamc_driver::cas::hex(&Sha256::digest(&long)),
        "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0"
    );
    let dir = work_dir("cas");
    let _ = std::fs::remove_dir_all(&dir);
    let cas = Cas::open(&dir).unwrap();
    let k1 = module_key(Target::LinuxX86_64, b"FOR1....BEAM-a", b"spec0");
    let k2 = module_key(Target::LinuxX86_64, b"FOR1....BEAM-a", b"spec1");
    let k3 = module_key(Target::LinuxAArch64, b"FOR1....BEAM-a", b"spec0");
    assert_ne!(k1, k2);
    assert_ne!(k1, k3);
    assert_eq!(
        program_key(Target::LinuxX86_64, &[k1, k2], b""),
        program_key(Target::LinuxX86_64, &[k2, k1], b"")
    );
    let obj = write_object(&compile(Target::LinuxX86_64)).unwrap();
    let (b, hit) = cas
        .get_or_build(&k1, || Ok::<_, std::io::Error>(obj.clone()))
        .unwrap();
    assert!(!hit);
    assert_eq!(b, obj);
    let (b2, hit2) = cas
        .get_or_build(&k1, || -> Result<Vec<u8>, std::io::Error> {
            panic!("must hit")
        })
        .unwrap();
    assert!(hit2);
    assert_eq!(b2, obj);
    assert!(cas.path_of(&k1).starts_with(&dir));
    // Deterministic codegen: same input, byte-identical object.
    assert_eq!(write_object(&compile(Target::LinuxX86_64)).unwrap(), obj);
}

#[test]
fn compiles_with_aarch64_targets_and_x86_identically_shaped_tables() {
    let x = compile(Target::LinuxX86_64);
    let a = compile(Target::LinuxAArch64);
    let m = compile(Target::MacOSAArch64);
    assert_eq!(
        a.text, m.text,
        "Linux and macOS AArch64 share code; only object format differs"
    );
    assert_eq!(x.funcs.len(), a.funcs.len());
    assert_eq!(x.stack_maps.len(), a.stack_maps.len());
    assert_eq!(a.text.len() % 4, 0);
    let _ = Cond::Eq;
}

// ---------------------------------------------------------------------------------------------
// Aeneas structural gate for Track 2 core files: no `?` / `return` inside nested loops.
// ---------------------------------------------------------------------------------------------

fn strip_code(line: &str) -> String {
    let b = line.as_bytes();
    let mut out = String::new();
    let mut in_str = false;
    let mut i = 0;
    while i < b.len() {
        if !in_str && b[i] == b'/' && i + 1 < b.len() && b[i + 1] == b'/' {
            break;
        }
        if b[i] == b'"' && (i == 0 || b[i - 1] != b'\\') {
            in_str = !in_str;
            out.push(' ');
        } else if in_str {
            out.push(' ');
        } else if b[i] == b'\'' && i + 2 < b.len() && b[i + 2] == b'\'' {
            out.push_str("   ");
            i += 2;
        } else {
            out.push(b[i] as char);
        }
        i += 1;
    }
    out
}

/// Returns `file:line` of every `?` / `return` at loop depth >= 2 within a function.
fn nested_loop_exits(path: &Path) -> Vec<String> {
    let src = std::fs::read_to_string(path).unwrap();
    let mut stack: Vec<&str> = Vec::new();
    let mut pending: Option<&str> = None;
    let mut found = Vec::new();
    for (no, raw) in src.lines().enumerate() {
        let line = strip_code(raw);
        let bytes = line.as_bytes();
        let mut i = 0;
        while i < bytes.len() {
            let rest = &line[i..];
            let word_start =
                i == 0 || !(bytes[i - 1].is_ascii_alphanumeric() || bytes[i - 1] == b'_');
            let kw = |k: &str| {
                word_start
                    && rest.starts_with(k)
                    && rest[k.len()..]
                        .chars()
                        .next()
                        .is_none_or(|c| !(c.is_ascii_alphanumeric() || c == '_'))
            };
            if kw("fn") {
                pending = Some("fn");
                i += 2;
                continue;
            }
            if kw("while") || kw("loop") || kw("for") {
                if pending != Some("fn") {
                    pending = Some("loop");
                }
                i += 1;
                continue;
            }
            let exit = (bytes[i] == b'?'
                && i > 0
                && (bytes[i - 1] == b')'
                    || bytes[i - 1] == b']'
                    || bytes[i - 1].is_ascii_alphanumeric()))
                || kw("return");
            match bytes[i] {
                b'{' => {
                    stack.push(pending.take().unwrap_or("blk"));
                }
                b'}' => {
                    stack.pop();
                }
                _ => {}
            }
            if exit {
                let depth = stack
                    .iter()
                    .rev()
                    .take_while(|k| **k != "fn")
                    .filter(|k| **k == "loop")
                    .count();
                if depth >= 2 {
                    found.push(format!("{}:{}: {}", path.display(), no + 1, raw.trim()));
                }
            }
            i += 1;
        }
    }
    found
}

fn count_prim(f: &SsaFunction, want: &PrimOp) -> usize {
    let mut n = 0;
    for blk in &f.blocks {
        for ins in &blk.instrs {
            if let SsaInstr::Prim { op, .. } = ins {
                if std::mem::discriminant(op) == std::mem::discriminant(want) {
                    n += 1;
                }
            }
        }
    }
    n
}

fn largest_prim_args(f: &SsaFunction, want: &PrimOp) -> usize {
    let mut max = 0;
    for blk in &f.blocks {
        for ins in &blk.instrs {
            if let SsaInstr::Prim { op, args, .. } = ins {
                if std::mem::discriminant(op) == std::mem::discriminant(want) && args.len() > max {
                    max = args.len();
                }
            }
        }
    }
    max
}

#[test]
fn split_wide_map_put_assoc_produces_chained_chunks_under_x_reg_limit() {
    // One MapPutAssoc with 10 (k,v) pairs → args.len() = 21 > CTX_X_REG_COUNT.
    let (mut f, b0, p) = Fb::new(0, 1, &[T], &[T], CallConv::Boxed);
    let mut args: Vec<ValId> = vec![p[0]];
    for i in 0..10 {
        let k = f.small(b0, T, 100 + i);
        let v = f.small(b0, T, 200 + i);
        args.push(k);
        args.push(v);
    }
    let dst = f.v(T);
    f.i(
        b0,
        SsaInstr::Prim {
            dsts: vec![dst],
            op: PrimOp::MapPutAssoc,
            args,
            fail: None,
        },
    );
    f.t(b0, SsaTerm::Return(vec![dst]));
    let orig = f.done();
    assert_eq!(count_prim(&orig, &PrimOp::MapPutAssoc), 1);
    assert_eq!(largest_prim_args(&orig, &PrimOp::MapPutAssoc), 21);
    let split = lower_rt::split_wide_ops(&orig, 0);
    assert!(count_prim(&split, &PrimOp::MapPutAssoc) >= 2);
    assert!(largest_prim_args(&split, &PrimOp::MapPutAssoc) <= abi::CTX_X_REG_COUNT);
    beamc_core::ssa::verify_function(&split).unwrap();
}

#[test]
fn split_wide_update_record_produces_chained_chunks_under_x_reg_limit() {
    // UpdateRecord with 20 field updates → args.len() = 21 > CTX_X_REG_COUNT.
    let (mut f, b0, p) = Fb::new(0, 1, &[T], &[T], CallConv::Boxed);
    let mut args: Vec<ValId> = vec![p[0]];
    let mut idxs: Vec<u32> = Vec::new();
    for i in 0..20u32 {
        let v = f.small(b0, T, 1000 + i as i64);
        args.push(v);
        idxs.push(i);
    }
    let dst = f.v(T);
    f.i(
        b0,
        SsaInstr::Prim {
            dsts: vec![dst],
            op: PrimOp::UpdateRecord {
                size: 24,
                idxs,
                inplace: false,
            },
            args,
            fail: None,
        },
    );
    f.t(b0, SsaTerm::Return(vec![dst]));
    let orig = f.done();
    let probe = PrimOp::UpdateRecord {
        size: 0,
        idxs: Vec::new(),
        inplace: false,
    };
    assert_eq!(count_prim(&orig, &probe), 1);
    assert_eq!(largest_prim_args(&orig, &probe), 21);
    let split = lower_rt::split_wide_ops(&orig, 0);
    assert!(count_prim(&split, &probe) >= 2);
    assert!(largest_prim_args(&split, &probe) <= abi::CTX_X_REG_COUNT);
    beamc_core::ssa::verify_function(&split).unwrap();
}

#[test]
fn split_wide_map_get_elements_writes_no_destination_before_its_last_failure_point() {
    // One MapGetElements with 20 keys and a failure edge → args.len() = 21 > CTX_X_REG_COUNT.
    let (mut f, b0, p) = Fb::new(0, 1, &[T], &[T], CallConv::Boxed);
    let (b_fail, _) = f.block(&[]);
    let mut args: Vec<ValId> = vec![p[0]];
    let mut dsts: Vec<ValId> = Vec::new();
    for i in 0..20 {
        args.push(f.small(b0, T, 100 + i));
        dsts.push(f.v(T));
    }
    f.i(
        b0,
        SsaInstr::Prim {
            dsts: dsts.clone(),
            op: PrimOp::MapGetElements,
            args: args.clone(),
            fail: Some(b_fail),
        },
    );
    f.t(b0, SsaTerm::Return(vec![dsts[19]]));
    let nil = f.v(T);
    f.i(b_fail, SsaInstr::ConstNil { dst: nil });
    f.t(b_fail, SsaTerm::Return(vec![nil]));
    let orig = f.done();
    let split = lower_rt::split_wide_ops(&orig, 0);
    // Two chunks (15 + 5 keys): validate chunk 0 into temporaries, chunk 1 into its
    // destinations, chunk 0 again into its destinations.
    let chunks: Vec<&SsaInstr> = split.blocks[0]
        .instrs
        .iter()
        .filter(|i| matches!(i, SsaInstr::Prim { op: PrimOp::MapGetElements, .. }))
        .collect();
    assert_eq!(chunks.len(), 3);
    let chunk = |i: &SsaInstr| match i {
        SsaInstr::Prim { dsts, args, fail, .. } => {
            assert!(args.len() <= abi::CTX_X_REG_COUNT && dsts.len() <= abi::CTX_X_REG_COUNT);
            assert_eq!(*fail, Some(b_fail));
            (dsts.clone(), args.clone())
        }
        _ => unreachable!(),
    };
    let (d0, a0) = chunk(chunks[0]);
    let (d1, a1) = chunk(chunks[1]);
    let (d2, a2) = chunk(chunks[2]);
    // Every instruction that can still fail before the last chunk succeeds writes only fresh
    // values, never one of the original destinations.
    assert!(d0.iter().all(|d| !dsts.contains(d)));
    // Each chunk reads the map and exactly the keys whose results it writes.
    let keys = |range: std::ops::Range<usize>| {
        let mut chunk_args = vec![args[0]];
        chunk_args.extend_from_slice(&args[1 + range.start..1 + range.end]);
        chunk_args
    };
    assert_eq!(a0, keys(0..15));
    assert_eq!((d1, a1), (dsts[15..].to_vec(), keys(15..20)));
    assert_eq!((d2, a2), (dsts[..15].to_vec(), keys(0..15)));
    beamc_core::ssa::verify_function(&split).unwrap();
    lower_rt::lower_function(&orig).unwrap();
}

/// A wide `MapGetElements` whose destination aliases one of its own keys: `lower_function`
/// refuses to split it (here `ssa::verify` already rejects the use before its definition).
#[test]
fn split_wide_map_get_elements_rejects_a_destination_aliasing_an_operand() {
    let (mut f, b0, p) = Fb::new(0, 1, &[T], &[T], CallConv::Boxed);
    let (b_fail, _) = f.block(&[]);
    let mut args: Vec<ValId> = vec![p[0]];
    let mut dsts: Vec<ValId> = Vec::new();
    for i in 0..20 {
        args.push(f.small(b0, T, 100 + i));
        dsts.push(f.v(T));
    }
    // Key 5 is the instruction's own destination 3.
    args[5] = dsts[3];
    f.i(
        b0,
        SsaInstr::Prim {
            dsts: dsts.clone(),
            op: PrimOp::MapGetElements,
            args,
            fail: Some(b_fail),
        },
    );
    f.t(b0, SsaTerm::Return(vec![dsts[19]]));
    f.t(b_fail, SsaTerm::Return(vec![p[0]]));
    let e = lower_rt::lower_function(&f.done()).unwrap_err();
    assert!(e.message.contains("fails ssa::verify"), "{}", e.message);
}

#[test]
fn split_wide_bs_create_bin_chains_with_append() {
    // BsCreateBin with 10 integer segments of (value, size) each → 20 args > CTX_X_REG_COUNT.
    let (mut f, b0, _p) = Fb::new(0, 1, &[], &[T], CallConv::Boxed);
    let mut segments: Vec<BsSegment> = Vec::new();
    let mut args: Vec<ValId> = Vec::new();
    for i in 0..10 {
        segments.push(BsSegment {
            kind: BsKind::Integer,
            unit: 1,
            flags: 0,
            bytes: Vec::new(),
        });
        let val = f.small(b0, T, i);
        let sz = f.small(b0, T, 8);
        args.push(val);
        args.push(sz);
    }
    let dst = f.v(T);
    f.i(
        b0,
        SsaInstr::Prim {
            dsts: vec![dst],
            op: PrimOp::BsCreateBin {
                unit: 1,
                segments,
            },
            args,
            fail: None,
        },
    );
    f.t(b0, SsaTerm::Return(vec![dst]));
    let orig = f.done();
    let probe = PrimOp::BsCreateBin {
        unit: 1,
        segments: Vec::new(),
    };
    assert_eq!(count_prim(&orig, &probe), 1);
    // ATOM_OK id 2 is a safe stand-in (every atom id > 0 just has to exist); split pass only
    // reads the id as a ConstAtom destination, so any valid id works for a unit test.
    let split = lower_rt::split_wide_ops(&orig, abi::ATOM_OK);
    assert!(count_prim(&split, &probe) >= 2);
    assert!(largest_prim_args(&split, &probe) <= abi::CTX_X_REG_COUNT);
    // Every chunk after the first starts with an Append segment.
    let mut append_count = 0;
    for blk in &split.blocks {
        for ins in &blk.instrs {
            if let SsaInstr::Prim {
                op: PrimOp::BsCreateBin { segments, .. },
                ..
            } = ins
            {
                if let Some(seg0) = segments.first() {
                    if seg0.kind == BsKind::Append {
                        append_count += 1;
                    }
                }
            }
        }
    }
    assert!(append_count >= 1, "later chunks must be Append-rooted");
    beamc_core::ssa::verify_function(&split).unwrap();
}

#[test]
fn aeneas_no_exits_inside_nested_loops() {
    let core = Path::new(env!("CARGO_MANIFEST_DIR")).join("../beamc-core/src");
    let mut all = Vec::new();
    for f in [
        "lower_rt.rs",
        "mach.rs",
        "encode/mod.rs",
        "encode/x86_64.rs",
        "encode/aarch64.rs",
    ] {
        all.extend(nested_loop_exits(&core.join(f)));
    }
    assert!(
        all.is_empty(),
        "`?`/`return` inside nested loops (Charon/Aeneas):\n{}",
        all.join("\n")
    );
    // The checker itself flags the pattern.
    let dir = work_dir("aeneas_gate");
    let probe = dir.join("probe.rs");
    std::fs::write(&probe, "fn f() -> Result<(), ()> {\n    while a {\n        while b {\n            g()?;\n        }\n    }\n    Ok(())\n}\n").unwrap();
    assert_eq!(nested_loop_exits(&probe).len(), 1);
}

// ---------------------------------------------------------------------------------------------
// Track 10A: function-size scaling, spill-slot reuse, IRC witnesses for split wide ops.
// ---------------------------------------------------------------------------------------------

fn t10a_fixture(name: &str) -> Vec<u8> {
    std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/t10a_fixtures").join(name)).unwrap()
}

/// Oracle result (optimized SSA + witness) for one `.beam`, as the driver builds it.
fn t10a_oracle(beam: &[u8], target: Target) -> beamc_oracle::OracleResult {
    let m = beamc_core::beam::decode_module(beam).unwrap();
    let bp = beamc_core::beam::BeamProgram { modules: vec![m] };
    let ssa = beamc_core::ssa::lift_program(&bp).unwrap();
    beamc_oracle::analyze_and_optimize_for(&bp, &ssa, target)
}

/// `t10a_oracle`'s optimized program alone: the same plan and optimizer run (with its
/// empty-witness fallback), without the register allocation that only feeds the witness.
fn t10a_optimized(beam: &[u8]) -> SsaProgram {
    let m = beamc_core::beam::decode_module(beam).unwrap();
    let bp = beamc_core::beam::BeamProgram { modules: vec![m] };
    let ssa = beamc_core::ssa::lift_program(&bp).unwrap();
    let w = beamc_oracle::plan_program(&bp, &ssa);
    beamc_core::opt::optimize_program(&ssa, &w)
        .or_else(|_| beamc_core::opt::optimize_program(&ssa, &ProgramWitness::default()))
        .unwrap_or(ssa)
}

/// `t10a_oracle` for each target, optimizing once: `analyze_and_optimize_for` reads the target
/// only to allocate registers on the optimized program.
fn t10a_oracles(beam: &[u8], targets: [Target; 3]) -> Vec<beamc_oracle::OracleResult> {
    let first = t10a_oracle(beam, targets[0]);
    let mut out: Vec<beamc_oracle::OracleResult> = targets[1..]
        .iter()
        .map(|&t| {
            let mut witness = first.witness.clone();
            witness.regalloc = beamc_oracle::parallel::allocate_all(&first.optimized_ssa, t);
            beamc_oracle::OracleResult { witness, optimized_ssa: first.optimized_ssa.clone() }
        })
        .collect();
    out.insert(0, first);
    out
}

fn t10a_fn<'a>(p: &'a LowProgram, fun: &str) -> (usize, &'a SsaFunction) {
    let i = p
        .functions
        .iter()
        .position(|lf| p.atom_table[lf.ssa.fun_atom as usize] == fun)
        .unwrap();
    (i, &p.functions[i].ssa)
}

/// Bytes and calls the current thread asked the allocator for. The compile-cost test compares these
/// instead of times: they are the same in every run, however busy the machine is.
struct CountingAlloc;

thread_local! {
    static ALLOCATED: std::cell::Cell<(u64, u64)> = const { std::cell::Cell::new((0, 0)) };
}

fn count_alloc(bytes: usize) {
    // `try_with`: the allocator also runs while a thread is torn down.
    let _ = ALLOCATED.try_with(|c| {
        let (b, n) = c.get();
        c.set((b + bytes as u64, n + 1));
    });
}

// SAFETY: forwards to the system allocator; only counts.
unsafe impl std::alloc::GlobalAlloc for CountingAlloc {
    unsafe fn alloc(&self, l: std::alloc::Layout) -> *mut u8 {
        count_alloc(l.size());
        unsafe { std::alloc::System.alloc(l) }
    }
    unsafe fn alloc_zeroed(&self, l: std::alloc::Layout) -> *mut u8 {
        count_alloc(l.size());
        unsafe { std::alloc::System.alloc_zeroed(l) }
    }
    unsafe fn realloc(&self, p: *mut u8, l: std::alloc::Layout, new_size: usize) -> *mut u8 {
        count_alloc(new_size);
        unsafe { std::alloc::System.realloc(p, l, new_size) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: std::alloc::Layout) {
        unsafe { std::alloc::System.dealloc(p, l) }
    }
}

#[global_allocator]
static COUNTING_ALLOC: CountingAlloc = CountingAlloc;

/// What V4 + V5 (lowering, liveness, baseline and IRC-witness selection) of the big `select_val`
/// function allocate, as (bytes, calls), and the selected program.
fn t10a_v4_v5(beam: &[u8], target: Target) -> ((u64, u64), mach::PhysMachProgram) {
    let o = t10a_oracle(beam, target);
    let (b0, n0) = ALLOCATED.get();
    let low = lower_rt::lower_program(&o.optimized_ssa, target).unwrap();
    let base = mach::select_and_validate(&low, target, &[]).unwrap();
    let with = mach::select_and_validate(&low, target, &o.witness.regalloc).unwrap();
    let (b1, n1) = ALLOCATED.get();
    assert_eq!(base.functions.len(), with.functions.len());
    ((b1 - b0, n1 - n0), with)
}

/// P2-3: one function with hundreds of binary `select_val` clauses (`cow_mimetypes:all_ext/1`
/// shape) compiles in work linear in its size. Before Track 10A every binary-match
/// instruction recomputed the whole-function liveness (`bs_webs` inside `instr_forces_spill` /
/// `is_call_like`): 2,000 clauses took ~21 s in V5 alone and doubling the size cost ~8x.
/// Each such recomputation builds tables as large as the function, so the memory V4 + V5 allocate
/// grows with the square of the size when it comes back. V4 + V5 run on this thread alone.
#[test]
fn t10a_select_val_compile_time_is_linear() {
    let (small, large) = (t10a_fixture("select300.beam"), t10a_fixture("select600.beam"));
    for target in [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64] {
        let ((b300, n300), _) = t10a_v4_v5(&small, target);
        let ((b600, n600), m) = t10a_v4_v5(&large, target);
        eprintln!("{target:?}: V4+V5 300 clauses {b300} bytes in {n300} allocations, 600 clauses {b600} in {n600}");
        // Every function took the oracle's IRC witness.
        assert!(m.functions.iter().all(|f| f.regalloc_source == RegAllocSource::Witness));
        // Linear: doubling the clauses doubles both; quadratic work would be 4x.
        assert!(b600 * 2 < b300 * 5, "{target:?}: {b300} -> {b600} bytes");
        assert!(n600 * 2 < n300 * 5, "{target:?}: {n300} -> {n600} allocations");
    }
}

/// The sparse liveness (path exploration) is exactly the dense least-fixpoint reference on
/// every function of the real fixtures, the CLBG closed world and the Track 10A fixtures.
#[test]
fn t10a_sparse_liveness_equals_reference() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files: Vec<PathBuf> = Vec::new();
    for dir in ["../../tests/fixtures", "tests/clbg_fixtures", "tests/clbg_fixtures/otp29", "tests/t10a_fixtures"] {
        for e in std::fs::read_dir(root.join(dir)).unwrap().flatten() {
            if e.path().extension().is_some_and(|x| x == "beam") {
                files.push(e.path());
            }
        }
    }
    files.sort();
    let mut n = 0;
    for p in &files {
        let low = lower_rt::lower_program(&t10a_optimized(&std::fs::read(p).unwrap()), Target::LinuxX86_64).unwrap();
        for lf in &low.functions {
            let f = &lf.ssa;
            assert_eq!(lower_rt::compute_liveness(f), lower_rt::compute_liveness_reference(f), "{}", p.display());
            n += 1;
        }
    }
    assert!(n > 1000, "{n} functions");
}

/// P1-5: an EEx/HEEx-template-shaped function (`Plug.Debugger.template_html/1`): 2,600 call
/// results, each live only briefly, but kept apart in linear order by the `badmatch` blocks
/// laid out at the end. The baseline linear scan's hull intervals needed >13,000 slots
/// (`invalid spill frame size` past `MAX_SPILL_BYTES`); colouring spilled values by exact
/// interference reuses dead slots, on all three targets, with and without the oracle.
#[test]
fn t10a_eex_template_reuses_spill_slots() {
    let beam = t10a_fixture("eex_like.beam");
    let targets = [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64];
    for (target, o) in targets.into_iter().zip(t10a_oracles(&beam, targets)) {
        let low = lower_rt::lower_program(&o.optimized_ssa, target).unwrap();
        let (fi, f) = t10a_fn(&low, "render");
        let lv = lower_rt::compute_liveness(f);
        let base = mach::baseline_regalloc(f, &lv, target);
        let slots = base.assignments.iter().filter(|a| matches!(a.1, PhysLoc::SpillSlot(_))).count();
        assert!(slots > 2_500, "{slots} spilled values");
        assert!(base.frame_size <= 1024, "baseline spill frame {} B", base.frame_size);
        mach::validate_regalloc(f, &lv, target, &base).unwrap();
        let without = mach::select_and_validate(&low, target, &[]).unwrap();
        assert!(without.functions[fi].frame_size <= 2048, "{}", without.functions[fi].frame_size);
        let with = mach::select_and_validate(&low, target, &o.witness.regalloc).unwrap();
        assert_eq!(with.functions[fi].regalloc_source, RegAllocSource::Witness);
        assert!(with.functions[fi].frame_size <= 2048, "{}", with.functions[fi].frame_size);
    }
    // `MAX_SPILL_BYTES` keeps the whole frame (spills + save area + stack tuples + match
    // states) below the prologue / `i16` StackMap slot bound.
    assert!(mach::MAX_SPILL_BYTES < mach::MAX_FRAME_BYTES && mach::MAX_FRAME_BYTES < i16::MAX as u32);
}

/// "defined value without location": V4 `split_wide_ops` rewrites a >16-operand `Prim` into
/// chunks with fresh intermediate values; the oracle used to allocate the unsplit function,
/// so the core rejected the whole witness and fell back to linear scan (68 Elixir stdlib + 8
/// cowlib functions). The IRC witness now covers them and is accepted.
#[test]
fn t10a_irc_witness_covers_split_wide_ops() {
    let beam = t10a_fixture("wide_ops.beam");
    let targets = [Target::LinuxX86_64, Target::LinuxAArch64, Target::MacOSAArch64];
    for (target, o) in targets.into_iter().zip(t10a_oracles(&beam, targets)) {
        let low = lower_rt::lower_program(&o.optimized_ssa, target).unwrap();
        let (fi, f) = t10a_fn(&low, "w");
        assert!(f.val_types.len() > o.optimized_ssa.functions[fi].val_types.len(), "no split values");
        let lv = lower_rt::compute_liveness(f);
        let w = o.witness.regalloc.iter().find(|w| w.func == f.id).unwrap();
        mach::validate_regalloc(f, &lv, target, w).unwrap();
        let m = mach::select_and_validate(&low, target, &o.witness.regalloc).unwrap();
        assert!(m.functions.iter().all(|f| f.regalloc_source == RegAllocSource::Witness));
    }
}

/// Native machine-code execution test for Wave 3D-33B2 (`SwitchTableKind::Value` Mode A/B
/// and `SwitchTableKind::BSearch`, signed and unsigned, wide 64-bit values, duplicate-key
/// first-match semantics, live-register preservation across helpers, and 64-bit upper-bits
/// rejection). Runs natively on both x86-64 and AArch64 hosts in CI.
#[test]
fn compact_switch_tables_native_execution() {
    use beamc_core::abi::{CTX_OFF_REDS_LEFT, SMALL_SHIFT, TAG_ATOM, TAG_SMALL, TERM_NIL};
    use beamc_core::mach::{SwitchTableKind, SwitchValKind};
    use beamc_core::ssa::{SsaBlock, SwitchCase, SwitchKey, SwitchKind};

    let host_target = match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => Target::LinuxX86_64,
        ("linux", "aarch64") => Target::LinuxAArch64,
        ("macos", "aarch64") => Target::MacOSAArch64,
        _ => return,
    };

    let tag_small = |v: i64| -> u64 { ((v << SMALL_SHIFT) as u64) | TAG_SMALL };
    let tag_atom = |id: u32| -> u64 { ((id as u64) << 6) | TAG_ATOM };

    // F0: val_u32(k) -> Value { signed: false, U32 } (Mode A, duplicate Atom(50) keeps first).
    let f0 = {
        let mut val_types = vec![T];
        let mut blocks = vec![SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0)],
            instrs: vec![],
            term: SsaTerm::Return(vec![ValId(0)]),
        }];
        let mut cases = Vec::new();
        for (aid, ret_val) in [(10u32, 111i64), (50, 222), (300, 333), (900, 444), (4000, 555), (50, 999)] {
            let v = ValId(val_types.len() as u32);
            val_types.push(T);
            let bid = BlockId(blocks.len() as u32);
            blocks.push(SsaBlock {
                id: bid,
                params: vec![],
                instrs: vec![SsaInstr::ConstSmall { dst: v, val: ret_val }],
                term: SsaTerm::Return(vec![v]),
            });
            cases.push(SwitchCase { key: SwitchKey::Atom(aid), target: bid, args: vec![] });
        }
        let def_v = ValId(val_types.len() as u32);
        val_types.push(T);
        let def_bid = BlockId(blocks.len() as u32);
        blocks.push(SsaBlock {
            id: def_bid,
            params: vec![],
            instrs: vec![SsaInstr::ConstNil { dst: def_v }],
            term: SsaTerm::Return(vec![def_v]),
        });
        blocks[0].term = SsaTerm::Switch {
            val: ValId(0),
            kind: SwitchKind::Exact,
            cases,
            default: def_bid,
            default_args: vec![],
        };
        SsaFunction {
            id: FuncId(0),
            mod_atom: 0,
            fun_atom: 1,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![T],
            ret_types: vec![T],
            val_types,
            blocks,
        }
    };

    // F1: val_i32_wide(k) -> Value { signed: true, U64 } (Mode A, wide 64-bit returns, dup -10).
    let f1 = {
        let mut val_types = vec![T];
        let mut blocks = vec![SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0)],
            instrs: vec![],
            term: SsaTerm::Return(vec![ValId(0)]),
        }];
        let mut cases = Vec::new();
        let wide_base: i64 = 1i64 << 42;
        for (k, ret_val) in [
            (-5000i64, wide_base + 1),
            (-10, wide_base + 2),
            (0, wide_base + 3),
            (77, wide_base + 4),
            (9999, wide_base + 5),
            (-10, wide_base + 99),
        ] {
            let v = ValId(val_types.len() as u32);
            val_types.push(T);
            let bid = BlockId(blocks.len() as u32);
            blocks.push(SsaBlock {
                id: bid,
                params: vec![],
                instrs: vec![SsaInstr::ConstSmall { dst: v, val: ret_val }],
                term: SsaTerm::Return(vec![v]),
            });
            cases.push(SwitchCase { key: SwitchKey::Small(k), target: bid, args: vec![] });
        }
        let def_v = ValId(val_types.len() as u32);
        val_types.push(T);
        let def_bid = BlockId(blocks.len() as u32);
        blocks.push(SsaBlock {
            id: def_bid,
            params: vec![],
            instrs: vec![SsaInstr::ConstNil { dst: def_v }],
            term: SsaTerm::Return(vec![def_v]),
        });
        blocks[0].term = SsaTerm::Switch {
            val: ValId(0),
            kind: SwitchKind::Exact,
            cases,
            default: def_bid,
            default_args: vec![],
        };
        SsaFunction {
            id: FuncId(1),
            mod_atom: 0,
            fun_atom: 2,
            arity: 1,
            conv: CallConv::Boxed,
            param_types: vec![T],
            ret_types: vec![T],
            val_types,
            blocks,
        }
    };

    // F2: val_join(k: Term, a: I64, b: I64, c: I64) -> I64 (Mode B Value table; 3 live
    //     regs survive across the switch helper and are summed with the looked-up constant).
    let f2 = {
        let mut val_types = vec![T, I, I, I]; // v0=k, v1=a, v2=b, v3=c
        let join_p = ValId(4);
        val_types.push(T);
        let delta_i = ValId(5);
        val_types.push(I);
        let s1 = ValId(6);
        val_types.push(I);
        let s2 = ValId(7);
        val_types.push(I);
        let s3 = ValId(8);
        val_types.push(I);
        let def_arg = ValId(9);
        val_types.push(T);
        let mut entry_instrs = vec![SsaInstr::ConstSmall { dst: def_arg, val: 1000 }];
        let mut cases = Vec::new();
        for (aid, delta) in [(11u32, 10i64), (22, 20), (33, 30), (44, 40), (55, 50), (22, 999)] {
            let c = ValId(val_types.len() as u32);
            val_types.push(T);
            entry_instrs.push(SsaInstr::ConstSmall { dst: c, val: delta });
            cases.push(SwitchCase {
                key: SwitchKey::Atom(aid),
                target: BlockId(1),
                args: vec![c],
            });
        }
        SsaFunction {
            id: FuncId(2),
            mod_atom: 0,
            fun_atom: 3,
            arity: 4,
            conv: CallConv::Boxed,
            param_types: vec![T, I, I, I],
            ret_types: vec![I],
            val_types,
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0), ValId(1), ValId(2), ValId(3)],
                    instrs: entry_instrs,
                    term: SsaTerm::Switch {
                        val: ValId(0),
                        kind: SwitchKind::Exact,
                        cases,
                        default: BlockId(1),
                        default_args: vec![def_arg],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![join_p],
                    instrs: vec![
                        SsaInstr::UnboxI64 { dst: delta_i, src: join_p, fail: BlockId(2) },
                        SsaInstr::Add { dst: s1, lhs: ValId(1), rhs: ValId(2), overflow: None },
                        SsaInstr::Add { dst: s2, lhs: s1, rhs: ValId(3), overflow: None },
                        SsaInstr::Add { dst: s3, lhs: s2, rhs: delta_i, overflow: None },
                    ],
                    term: SsaTerm::Return(vec![s3]),
                },
                SsaBlock {
                    id: BlockId(2),
                    params: vec![],
                    instrs: vec![],
                    term: SsaTerm::Return(vec![ValId(1)]),
                },
            ],
        }
    };

    // Helper to build a 14-unique-case + 1-duplicate BSearch function (signed or unsigned).
    let make_bsearch = |fid: u32, fun_atom: u32, signed: bool| -> SsaFunction {
        let mut val_types = vec![T, I]; // v0=k, v1=x
        let mut blocks = vec![SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0), ValId(1)],
            instrs: vec![],
            term: SsaTerm::Return(vec![ValId(1)]),
        }];
        let mut cases = Vec::new();
        let entries: [(SwitchKey, i64); 15] = if signed {
            [
                (SwitchKey::Small(-50000), 1),
                (SwitchKey::Small(-10000), 2),
                (SwitchKey::Small(-5000), 3),
                (SwitchKey::Small(-1000), 4),
                (SwitchKey::Small(-100), 5),
                (SwitchKey::Small(-10), 6),
                (SwitchKey::Small(-1), 7),
                (SwitchKey::Small(50), 8),
                (SwitchKey::Small(500), 9),
                (SwitchKey::Small(2000), 10),
                (SwitchKey::Small(5000), 11),
                (SwitchKey::Small(20000), 12),
                (SwitchKey::Small(50000), 13),
                (SwitchKey::Small(99999), 14),
                (SwitchKey::Small(-100), 999), // duplicate: must keep 5
            ]
        } else {
            [
                (SwitchKey::Atom(10), 1),
                (SwitchKey::Atom(25), 2),
                (SwitchKey::Atom(50), 3),
                (SwitchKey::Atom(75), 4),
                (SwitchKey::Atom(100), 5),
                (SwitchKey::Atom(250), 6),
                (SwitchKey::Atom(500), 7),
                (SwitchKey::Atom(750), 8),
                (SwitchKey::Atom(1000), 9),
                (SwitchKey::Atom(2500), 10),
                (SwitchKey::Atom(5000), 11),
                (SwitchKey::Atom(7500), 12),
                (SwitchKey::Atom(10000), 13),
                (SwitchKey::Atom(50000), 14),
                (SwitchKey::Atom(500), 999), // duplicate: must keep 7
            ]
        };
        let def_bid = BlockId(1 + entries.len() as u32);
        for (key, delta) in entries {
            let c = ValId(val_types.len() as u32);
            val_types.push(T);
            let ci = ValId(val_types.len() as u32);
            val_types.push(I);
            let r = ValId(val_types.len() as u32);
            val_types.push(I);
            let bid = BlockId(blocks.len() as u32);
            blocks.push(SsaBlock {
                id: bid,
                params: vec![],
                instrs: vec![
                    SsaInstr::ConstSmall { dst: c, val: delta },
                    SsaInstr::UnboxI64 { dst: ci, src: c, fail: def_bid },
                    SsaInstr::Add { dst: r, lhs: ValId(1), rhs: ci, overflow: None },
                ],
                term: SsaTerm::Return(vec![r]),
            });
            cases.push(SwitchCase { key, target: bid, args: vec![] });
        }
        blocks.push(SsaBlock {
            id: def_bid,
            params: vec![],
            instrs: vec![],
            term: SsaTerm::Return(vec![ValId(1)]),
        });
        blocks[0].term = SsaTerm::Switch {
            val: ValId(0),
            kind: SwitchKind::Exact,
            cases,
            default: def_bid,
            default_args: vec![],
        };
        SsaFunction {
            id: FuncId(fid),
            mod_atom: 0,
            fun_atom,
            arity: 2,
            conv: CallConv::Boxed,
            param_types: vec![T, I],
            ret_types: vec![I],
            val_types,
            blocks,
        }
    };

    let ssa = SsaProgram {
        atom_table: [
            "sw_e2e",
            "val_u32",
            "val_i32_wide",
            "val_join",
            "bsearch_u32",
            "bsearch_i32",
        ]
        .map(str::to_owned)
        .to_vec(),
        functions: vec![
            f0,
            f1,
            f2,
            make_bsearch(3, 4, false),
            make_bsearch(4, 5, true),
        ],
        exports: vec![
            (0, 1, 1, FuncId(0)),
            (0, 2, 1, FuncId(1)),
            (0, 3, 4, FuncId(2)),
            (0, 4, 2, FuncId(3)),
            (0, 5, 2, FuncId(4)),
        ],
        ..Default::default()
    };

    // Assert every function actually selected the intended SwitchTableKind.
    let low = lower_rt::lower_program(&ssa, host_target).expect("lower sw_e2e");
    let mach_prog = mach::select_and_validate(&low, host_target, &[]).expect("select sw_e2e");
    assert_eq!(
        mach_prog.functions[0].jump_tables[0].kind,
        SwitchTableKind::Value { signed: false, val_kind: SwitchValKind::U32 }
    );
    assert_eq!(
        mach_prog.functions[1].jump_tables[0].kind,
        SwitchTableKind::Value { signed: true, val_kind: SwitchValKind::U64 }
    );
    assert_eq!(
        mach_prog.functions[2].jump_tables[0].kind,
        SwitchTableKind::Value { signed: false, val_kind: SwitchValKind::U32 }
    );
    assert_eq!(
        mach_prog.functions[3].jump_tables[0].kind,
        SwitchTableKind::BSearch { signed: false }
    );
    assert_eq!(
        mach_prog.functions[4].jump_tables[0].kind,
        SwitchTableKind::BSearch { signed: true }
    );

    let compiled = compile_ssa(&ssa, host_target, &ProgramWitness::default()).expect("compile sw_e2e");
    let dir = common::TempDir::new("sw-tables-e2e");
    let obj = dir.path().join("sw_e2e.o");
    let src = dir.path().join("driver.c");
    let exe = dir.path().join("sw_e2e");
    std::fs::write(&obj, write_object(&compiled).unwrap()).unwrap();

    let s0 = compiled.funcs[0].cabi_symbol.as_deref().expect("cabi s0");
    let s1 = compiled.funcs[1].cabi_symbol.as_deref().expect("cabi s1");
    let s2 = compiled.funcs[2].cabi_symbol.as_deref().expect("cabi s2");
    let s3 = compiled.funcs[3].cabi_symbol.as_deref().expect("cabi s3");
    let s4 = compiled.funcs[4].cabi_symbol.as_deref().expect("cabi s4");
    let wide_base: i64 = 1i64 << 42;
    let c_code = format!(
        r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* Runtime slow-path stubs (never invoked on small-int fast path). */
void beamrt_bif_add_thunk(void) {{ fprintf(stderr, "STUB: bif_add_thunk\n"); abort(); }}
void beamrt_yield_thunk(void) {{ fprintf(stderr, "STUB: yield_thunk\n"); abort(); }}
void beamrt_grow_stack(void) {{ fprintf(stderr, "STUB: grow_stack\n"); abort(); }}
void beamrt_raise(void) {{ fprintf(stderr, "STUB: raise\n"); abort(); }}

extern uint64_t {s0}(void *, uint64_t);
extern uint64_t {s1}(void *, uint64_t);
extern int64_t  {s2}(void *, uint64_t, int64_t, int64_t, int64_t);
extern int64_t  {s3}(void *, uint64_t, int64_t);
extern int64_t  {s4}(void *, uint64_t, int64_t);

#define CHECK(expr, msg) do {{ if (!(expr)) {{ fprintf(stderr, "FAIL: %s\n", msg); return 1; }} }} while (0)

int main(void) {{
    uint64_t ctx[128] = {{0}};
    ctx[{reds_idx}] = 10000;

    /* 1. Value Mode A unsigned (U32) + dup first-match + 64-bit upper-bits collision */
    CHECK({s0}(ctx, {a10}ULL) == {r111}ULL, "val_u32 hit first");
    CHECK({s0}(ctx, {a50}ULL) == {r222}ULL, "val_u32 dup first-match");
    CHECK({s0}(ctx, {a4000}ULL) == {r555}ULL, "val_u32 hit last");
    CHECK({s0}(ctx, {a99}ULL) == {nil}ULL, "val_u32 miss");
    CHECK({s0}(ctx, (1ULL << 32) | {a10}ULL) == {nil}ULL, "val_u32 upper-32 collision -> default");

    /* 2. Value Mode A signed (U64 wide) + dup first-match + 64-bit non-sign-ext collision */
    CHECK({s1}(ctx, {sm5000}ULL) == {w1}ULL, "val_i32_wide hit min");
    CHECK({s1}(ctx, {sm10}ULL) == {w2}ULL, "val_i32_wide dup first-match");
    CHECK({s1}(ctx, {s9999}ULL) == {w5}ULL, "val_i32_wide hit max");
    CHECK({s1}(ctx, {s42}ULL) == {nil}ULL, "val_i32_wide miss");
    CHECK({s1}(ctx, (uint32_t){sm10}ULL) == {nil}ULL, "val_i32_wide neg low32 zero-upper -> default");
    CHECK({s1}(ctx, (0xFFFFFFFEULL << 32) | (uint32_t){sm10}ULL) == {nil}ULL, "val_i32_wide neg low32 bad-upper -> default");
    CHECK({s1}(ctx, (1ULL << 32) | (uint32_t){s9999}ULL) == {nil}ULL, "val_i32_wide pos low32 bad-upper -> default");

    /* 3. Value Mode B single-join constant-arg with 3 live regs surviving across helper */
    CHECK({s2}(ctx, {a11}ULL, 100, 2000, 30000) == 32110, "val_join hit first + live regs");
    CHECK({s2}(ctx, {a22}ULL, 100, 2000, 30000) == 32120, "val_join dup first-match + live regs");
    CHECK({s2}(ctx, {a55}ULL, 7, -3, 100) == 154, "val_join hit last + live regs");
    CHECK({s2}(ctx, {a99}ULL, 100, 2000, 30000) == 33100, "val_join miss + live regs");
    CHECK({s2}(ctx, (1ULL << 32) | {a11}ULL, 100, 2000, 30000) == 33100, "val_join upper-32 collision -> default");

    /* 4. BSearch unsigned (14 unique + dup) + 64-bit upper-bits collision */
    CHECK({s3}(ctx, {a10}ULL, 100) == 101, "bsearch_u32 hit first");
    CHECK({s3}(ctx, {a500}ULL, 100) == 107, "bsearch_u32 dup first-match");
    CHECK({s3}(ctx, {a50000}ULL, 100) == 114, "bsearch_u32 hit last");
    CHECK({s3}(ctx, {a99}ULL, 100) == 100, "bsearch_u32 miss");
    CHECK({s3}(ctx, (1ULL << 32) | {a500}ULL, 100) == 100, "bsearch_u32 upper-32 collision -> default");

    /* 5. BSearch signed (14 unique + dup) + 64-bit non-sign-ext collision */
    CHECK({s4}(ctx, {sm50000}ULL, 1000) == 1001, "bsearch_i32 hit min");
    CHECK({s4}(ctx, {sm100}ULL, 1000) == 1005, "bsearch_i32 dup first-match");
    CHECK({s4}(ctx, {s99999}ULL, 1000) == 1014, "bsearch_i32 hit max");
    CHECK({s4}(ctx, {s42}ULL, 1000) == 1000, "bsearch_i32 miss");
    CHECK({s4}(ctx, (uint32_t){sm100}ULL, 1000) == 1000, "bsearch_i32 neg low32 zero-upper -> default");
    CHECK({s4}(ctx, (1ULL << 32) | (uint32_t){s99999}ULL, 1000) == 1000, "bsearch_i32 pos low32 bad-upper -> default");

    return 0;
}}
"#,
        reds_idx = CTX_OFF_REDS_LEFT / 8,
        a10 = tag_atom(10),
        a11 = tag_atom(11),
        a22 = tag_atom(22),
        a50 = tag_atom(50),
        a55 = tag_atom(55),
        a99 = tag_atom(99),
        a500 = tag_atom(500),
        a4000 = tag_atom(4000),
        a50000 = tag_atom(50000),
        r111 = tag_small(111),
        r222 = tag_small(222),
        r555 = tag_small(555),
        nil = TERM_NIL,
        sm50000 = tag_small(-50000),
        sm5000 = tag_small(-5000),
        sm100 = tag_small(-100),
        sm10 = tag_small(-10),
        s42 = tag_small(42),
        s9999 = tag_small(9999),
        s99999 = tag_small(99999),
        w1 = tag_small(wide_base + 1),
        w2 = tag_small(wide_base + 2),
        w5 = tag_small(wide_base + 5),
    );
    std::fs::write(&src, c_code).unwrap();
    run(Command::new("cc").arg(&src).arg(&obj).arg("-o").arg(&exe));
    run(&mut Command::new(&exe));
}

#[test]
fn x64_machine_outliner_native_execution_and_metadata() {
    use beamc_core::abi::{encode_small, CTX_OFF_REDS_LEFT};
    use beamc_core::ssa::{
        BlockId, CallConv, FuncId, SsaBlock, SsaFunction, SsaInstr, SsaProgram, SsaTerm,
        SwitchCase, SwitchKey, SwitchKind, ValId,
    };

    let t = T;
    let i = I;

    // Helper function (FuncId 0): helper(a: I64, b: I64) -> I64 = a + b
    let helper = SsaFunction {
        id: FuncId(0),
        mod_atom: 0,
        fun_atom: 1,
        arity: 2,
        conv: CallConv::Boxed,
        param_types: vec![i, i],
        ret_types: vec![i],
        val_types: vec![i, i, i],
        blocks: vec![SsaBlock {
            id: BlockId(0),
            params: vec![ValId(0), ValId(1)],
            instrs: vec![SsaInstr::Add {
                dst: ValId(2),
                lhs: ValId(0),
                rhs: ValId(1),
                overflow: None,
            }],
            term: SsaTerm::Return(vec![ValId(2)]),
        }],
    };

    // 4 callers sharing identical switch tables, arithmetic/compare chains, cross-call stack spills,
    // safepoints, and tails.
    let make_caller = |fid: u32, fun_atom: u32, bias: i64| -> SsaFunction {
        // Params: v0=k (Term small 0..=3), v1=x (I64), v2=y (I64), v3=z (I64)
        let b = B;
        let val_types = vec![
            t, i, i, i, // 0..4 params
            t, i, i, i, b, // 4..9 block 1: c100_t, c100, t1, t2, cond
            t, i, i, i, i, i, t, i, i, // 9..18 block 2
            t, i, i, i, // 18..22 block 3
            t, i, // 22..24 block 4
        ];
        SsaFunction {
            id: FuncId(fid),
            mod_atom: 0,
            fun_atom,
            arity: 4,
            conv: CallConv::Boxed,
            param_types: vec![t, i, i, i],
            ret_types: vec![i],
            val_types,
            blocks: vec![
                SsaBlock {
                    id: BlockId(0),
                    params: vec![ValId(0), ValId(1), ValId(2), ValId(3)],
                    instrs: vec![],
                    term: SsaTerm::Switch {
                        val: ValId(0),
                        kind: SwitchKind::Exact,
                        cases: vec![
                            SwitchCase { key: SwitchKey::Small(0), target: BlockId(1), args: vec![] },
                            SwitchCase { key: SwitchKey::Small(1), target: BlockId(2), args: vec![] },
                            SwitchCase { key: SwitchKey::Small(2), target: BlockId(3), args: vec![] },
                            SwitchCase { key: SwitchKey::Small(3), target: BlockId(4), args: vec![] },
                        ],
                        default: BlockId(4),
                        default_args: vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(1),
                    params: vec![],
                    instrs: vec![
                        SsaInstr::ConstSmall { dst: ValId(4), val: 100 },
                        SsaInstr::UnboxI64 { dst: ValId(5), src: ValId(4), fail: BlockId(4) },
                        SsaInstr::Add { dst: ValId(6), lhs: ValId(1), rhs: ValId(5), overflow: None },
                        SsaInstr::Add { dst: ValId(7), lhs: ValId(6), rhs: ValId(3), overflow: None },
                        SsaInstr::CmpLt { dst: ValId(8), lhs: ValId(5), rhs: ValId(7) },
                    ],
                    term: SsaTerm::Branch {
                        cond: ValId(8),
                        then_bb: BlockId(2),
                        then_args: vec![],
                        else_bb: BlockId(3),
                        else_args: vec![],
                    },
                },
                SsaBlock {
                    id: BlockId(2),
                    params: vec![],
                    instrs: vec![
                        SsaInstr::ConstSmall { dst: ValId(9), val: 777 },
                        SsaInstr::UnboxI64 { dst: ValId(10), src: ValId(9), fail: BlockId(4) },
                        SsaInstr::Add { dst: ValId(11), lhs: ValId(1), rhs: ValId(10), overflow: None },
                        SsaInstr::Sub { dst: ValId(12), lhs: ValId(11), rhs: ValId(2), overflow: None },
                        SsaInstr::CallDirect {
                            dsts: vec![ValId(13)],
                            callee: FuncId(0),
                            args: vec![ValId(12), ValId(2)],
                            exc: None,
                        },
                        SsaInstr::Add { dst: ValId(14), lhs: ValId(13), rhs: ValId(3), overflow: None },
                        SsaInstr::ConstSmall { dst: ValId(15), val: bias },
                        SsaInstr::UnboxI64 { dst: ValId(16), src: ValId(15), fail: BlockId(4) },
                        SsaInstr::Add { dst: ValId(17), lhs: ValId(14), rhs: ValId(16), overflow: None },
                    ],
                    term: SsaTerm::Return(vec![ValId(17)]),
                },
                SsaBlock {
                    id: BlockId(3),
                    params: vec![],
                    instrs: vec![
                        SsaInstr::ConstSmall { dst: ValId(18), val: 333 },
                        SsaInstr::UnboxI64 { dst: ValId(19), src: ValId(18), fail: BlockId(4) },
                        SsaInstr::Add { dst: ValId(20), lhs: ValId(1), rhs: ValId(19), overflow: None },
                        SsaInstr::Add { dst: ValId(21), lhs: ValId(20), rhs: ValId(3), overflow: None },
                    ],
                    term: SsaTerm::Return(vec![ValId(21)]),
                },
                SsaBlock {
                    id: BlockId(4),
                    params: vec![],
                    instrs: vec![
                        SsaInstr::ConstSmall { dst: ValId(22), val: 999 },
                        SsaInstr::UnboxI64 { dst: ValId(23), src: ValId(22), fail: BlockId(4) },
                    ],
                    term: SsaTerm::Return(vec![ValId(23)]),
                },
            ],
        }
    };

    let ssa = SsaProgram {
        atom_table: vec![
            "outline_test".into(),
            "helper".into(),
            "f0".into(),
            "f1".into(),
            "f2".into(),
            "f3".into(),
        ],
        functions: vec![
            helper,
            make_caller(1, 2, 10),
            make_caller(2, 3, 10),
            make_caller(3, 4, 20),
            make_caller(4, 5, 20),
        ],
        exports: vec![
            (0, 2, 4, FuncId(1)),
            (0, 3, 4, FuncId(2)),
            (0, 4, 4, FuncId(3)),
            (0, 5, 4, FuncId(4)),
        ],
        literals: vec![],
        on_load: vec![],
        records: vec![],
    };

    let compiled = compile_ssa(&ssa, Target::LinuxX86_64, &ProgramWitness::default())
        .expect("compile x64 outliner test");

    // Every StackMap and Pcln entry must fall within its owning compiled function range.
    for sm in &compiled.stack_maps {
        assert!(
            compiled.funcs.iter().any(|f| {
                sm.pc_offset >= f.text_offset && sm.pc_offset <= f.text_offset + f.text_len
            }),
            "stack map pc {} outside all functions",
            sm.pc_offset
        );
    }
    for row in &compiled.pcln {
        assert!(
            compiled.funcs.iter().any(|f| {
                row.pc_offset >= f.text_offset && row.pc_offset <= f.text_offset + f.text_len
            }),
            "pcln pc {} outside all functions",
            row.pc_offset
        );
    }

    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) || !have("cc") {
        return;
    }
    let dir = common::TempDir::new("x64-outliner-e2e");
    let obj = dir.path().join("outliner.o");
    let src = dir.path().join("harness.c");
    let exe = dir.path().join("harness");
    std::fs::write(&obj, write_object(&compiled).unwrap()).unwrap();

    let s1 = compiled.funcs[1].cabi_symbol.as_deref().unwrap();
    let s2 = compiled.funcs[2].cabi_symbol.as_deref().unwrap();
    let s3 = compiled.funcs[3].cabi_symbol.as_deref().unwrap();
    let s4 = compiled.funcs[4].cabi_symbol.as_deref().unwrap();
    let c_code = format!(
        r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern int64_t {s1}(void *ctx, uint64_t k, int64_t x, int64_t y, int64_t z);
extern int64_t {s2}(void *ctx, uint64_t k, int64_t x, int64_t y, int64_t z);
extern int64_t {s3}(void *ctx, uint64_t k, int64_t x, int64_t y, int64_t z);
extern int64_t {s4}(void *ctx, uint64_t k, int64_t x, int64_t y, int64_t z);

void beamrt_yield_thunk(void *ctx) {{ (void)ctx; }}
void beamrt_grow_stack_thunk(void *ctx, uint64_t frame) {{ (void)ctx; (void)frame; abort(); }}
void beamrt_gc_alloc_thunk(void *ctx, uint64_t words) {{ (void)ctx; (void)words; abort(); }}

#define CHECK(cond, msg) do {{ \
    if (!(cond)) {{ fprintf(stderr, "FAIL: %s\n", msg); return 1; }} \
}} while (0)

int main(void) {{
    uint64_t ctx_buf[64] = {{0}};
    ctx_buf[{reds_idx}] = 100000;
    void *ctx = (void *)ctx_buf;

    CHECK({s1}(ctx, {k0}ULL, 50, 7, 100) == 50 + 777 + 100 + 10, "f0 arm0->b2");
    CHECK({s2}(ctx, {k0}ULL, 50, 7, 100) == 50 + 777 + 100 + 10, "f1 arm0->b2");
    CHECK({s3}(ctx, {k0}ULL, 50, 7, 100) == 50 + 777 + 100 + 20, "f2 arm0->b2");
    CHECK({s4}(ctx, {k0}ULL, 50, 7, 100) == 50 + 777 + 100 + 20, "f3 arm0->b2");

    CHECK({s1}(ctx, {k0}ULL, -200, 0, 0) == -200 + 333, "f0 arm0->b3");
    CHECK({s3}(ctx, {k0}ULL, -200, 0, 5) == -200 + 333 + 5, "f2 arm0->b3");

    CHECK({s1}(ctx, {k1}ULL, 10, 20, 30) == 10 + 777 + 30 + 10, "f0 arm1");
    CHECK({s4}(ctx, {k1}ULL, 10, 20, 30) == 10 + 777 + 30 + 20, "f3 arm1");

    CHECK({s2}(ctx, {k2}ULL, 11, 22, 33) == 11 + 333 + 33, "f1 arm2");

    CHECK({s1}(ctx, {k3}ULL, 1, 2, 3) == 999, "f0 arm3");
    CHECK({s4}(ctx, {k99}ULL, 1, 2, 3) == 999, "f3 default");

    return 0;
}}
"#,
        reds_idx = CTX_OFF_REDS_LEFT / 8,
        k0 = encode_small(0).unwrap(),
        k1 = encode_small(1).unwrap(),
        k2 = encode_small(2).unwrap(),
        k3 = encode_small(3).unwrap(),
        k99 = encode_small(99).unwrap(),
    );
    std::fs::write(&src, c_code).unwrap();
    run(Command::new("cc").arg(&src).arg(&obj).arg("-o").arg(&exe));
    run(&mut Command::new(&exe));
}

/// The Lean spelling of a `MachOp` (the extracted constructor applied to its fields in declaration
/// order), as in `proofs/BeamcProofs/Sim/MachToIsa/DivGuardRun.lean`.
fn lean_op(op: &mach::MachOp) -> String {
    use mach::MachOp as M;
    fn i32_(v: i32) -> String {
        if v < 0 { format!("({v})#i32") } else { format!("{v}#i32") }
    }
    let sym = |s: &mach::SymRef| match s {
        mach::SymRef::Literal(n) => format!("(mach.SymRef.Literal {n}#u32)"),
        mach::SymRef::XEntry(n) => format!("(mach.SymRef.XEntry {n}#u32)"),
        mach::SymRef::XRet => "mach.SymRef.XRet".to_string(),
    };
    match op {
        M::Label(l) => format!(".Label {l}#u32"),
        M::MovRR { dst, src } => format!(".MovRR {dst}#u8 {src}#u8"),
        M::MovRI { dst, imm } => format!(".MovRI {dst}#u8 {imm}#u64"),
        M::Load { dst, base, off } => format!(".Load {dst}#u8 {base}#u8 {}", i32_(*off)),
        M::Store { src, base, off } => format!(".Store {src}#u8 {base}#u8 {}", i32_(*off)),
        M::Lea { dst, base, off } => format!(".Lea {dst}#u8 {base}#u8 {}", i32_(*off)),
        M::AluRR { op, dst, src } => format!(".AluRR mach.AluOp.{op:?} {dst}#u8 {src}#u8"),
        M::AluRI { op, dst, imm } => format!(".AluRI mach.AluOp.{op:?} {dst}#u8 {}", i32_(*imm)),
        M::MulOvf { dst, src } => format!(".MulOvf {dst}#u8 {src}#u8"),
        M::Shift { op, dst, amt } => format!(".Shift mach.ShiftOp.{op:?} {dst}#u8 {amt}#u8"),
        M::CmpRR { a, b } => format!(".CmpRR {a}#u8 {b}#u8"),
        M::CmpRI { a, imm } => format!(".CmpRI {a}#u8 {}", i32_(*imm)),
        M::SetCC { cond, dst } => format!(".SetCC mach.Cond.{cond:?} {dst}#u8"),
        M::Jmp { label } => format!(".Jmp {label}#u32"),
        M::Jcc { cond, label } => format!(".Jcc mach.Cond.{cond:?} {label}#u32"),
        M::DivRem { rem } => format!(".DivRem {rem}"),
        M::CallFunc { func, safepoint } => format!(".CallFunc {func}#u32 {safepoint}#u32"),
        M::CallRt { sym, safepoint } => format!(".CallRt mach.RtSym.{sym:?} {safepoint}#u32"),
        M::TailJmpFunc { func } => format!(".TailJmpFunc {func}#u32"),
        M::GrowStack { frame } => format!(".GrowStack {frame}#u32"),
        M::FrameEnter { frame } => format!(".FrameEnter {frame}#u32"),
        M::FrameExit { frame } => format!(".FrameExit {frame}#u32"),
        M::Ret => ".Ret".to_string(),
        M::Trap => ".Trap".to_string(),
        M::LeaSym { dst, sym: s } => format!(".LeaSym {dst}#u8 {}", sym(s)),
        M::PrimDesc { dst, local } => format!(".PrimDesc {dst}#u8 {local}#u32"),
        M::CallInd { reg, safepoint } => format!(".CallInd {reg}#u8 {safepoint}#u32"),
        M::TailJmpInd { reg } => format!(".TailJmpInd {reg}#u8"),
        M::LoadIdx { dst, base, index, size } => {
            format!(".LoadIdx {dst}#u8 {base}#u8 {index}#u8 {size}#u8")
        }
        M::Bswap { dst, wide } => format!(".Bswap {dst}#u8 {wide}"),
        M::RorRI { dst, amt } => format!(".RorRI {dst}#u8 {amt}#u8"),
        M::FloatBin { op, dst, lhs, rhs } => {
            format!(".FloatBin mach.FloatBin.{op:?} {dst}#u8 {lhs}#u8 {rhs}#u8")
        }
        M::FloatSqrt { dst, src } => format!(".FloatSqrt {dst}#u8 {src}#u8"),
        M::FloatNeg { dst, src } => format!(".FloatNeg {dst}#u8 {src}#u8"),
        M::IntToFloat { dst, src } => format!(".IntToFloat {dst}#u8 {src}#u8"),
        M::FloatToInt { dst, src } => format!(".FloatToInt {dst}#u8 {src}#u8"),
        M::FloatCmp { a, b } => format!(".FloatCmp {a}#u8 {b}#u8"),
    }
}

/// R10 data check: `divmodOpsX86` / `divmodOpsA64` in
/// `proofs/BeamcProofs/Sim/MachToIsa/DivGuardRun.lean` (the witness of `MState.divDefined`) are
/// the final selected ops of `test_program`'s F6 (`divmod`, I64 `IntDiv` / `IntRem`) as this
/// compiler produces them. A selector change that alters them fails here; regenerate the Lean
/// literals from the `actual` this test prints and re-check the witness indices.
#[test]
fn divguard_run_lean_ops_match_selection() {
    let lean_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../proofs/BeamcProofs/Sim/MachToIsa/DivGuardRun.lean");
    let lean = std::fs::read_to_string(&lean_path).expect("read DivGuardRun.lean");
    let low = beamc_driver::pipeline::lower_program_par(&test_program()).unwrap();
    for (target, name) in [(Target::LinuxX86_64, "divmodOpsX86"), (Target::LinuxAArch64, "divmodOpsA64")] {
        let mach = beamc_driver::pipeline::select_program_par(&low, target, &[]).unwrap();
        let f = mach
            .functions
            .iter()
            .find(|f| f.id == FuncId(6))
            .expect("divmod (F6) selected");
        let actual = format!(
            "[{}]",
            f.ops.iter().map(lean_op).collect::<Vec<_>>().join(", ")
        );
        let head = format!("def {name} : List mach.MachOp :=");
        let start = lean.find(&head).expect("Lean definition") + head.len();
        let end = start + lean[start..].find("\n\n").expect("blank line after the literal");
        let expected = lean[start..end].split_whitespace().collect::<Vec<_>>().join(" ");
        let actual_norm = actual.split_whitespace().collect::<Vec<_>>().join(" ");
        assert_eq!(expected, actual_norm, "{name} differs from {target:?} selection; actual:\n{actual}");
    }
}
