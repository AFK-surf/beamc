import BeamcProofs.Top.F0.RunData

/-!
# The second sample of the CUT build's static facts (x86-64): the compiler's output

The compiled module (`r10.erl`, OTP 29 `erlc +deterministic`):

```erlang
-module(r10).
-export([f/1, b/1]).
f(X) -> g(X), ok.
g(X) when is_integer(X) -> {X, X}.
b(X) -> _ = atom_to_list(X), ok.
```

`lowR` and `machR` are the lowered and the selected program as the Rust compiler gives them (the certified lowering
and selection, with the oracle's witness), `certsR` the producer's certificates (`beamc_oracle::cut_cert::cert_for`),
printed from Rust's `Debug` output. That they are the compiler's rests on that printing, not on a proof; what the
certificates are worth is `Accepted.accepted_r10`, the extracted checker's acceptance, evaluated by the kernel.

Against the F0 sample it has a call of a compiled function that may raise (`f` calls `g`), a raise (`g`'s missing
clause), a heap allocation with its collector stub (`g`'s tuple) and a direct builtin call (`atom_to_list/1` in `b`).
-/

namespace BeamcProofs.Top.R10.Sample

open Aeneas Aeneas.Std
open BeamcProofs.Top.F0.RunData (vec slice)

set_option maxRecDepth 100000

/-- The atom table. -/
def atoms : alloc.vec.Vec String :=
  (vec ["false", "true", "ok", "error", "undefined", "badarg", "badarith", "badmatch", "function_clause",
    "case_clause", "if_clause", "undef", "badarity", "badfun", "badmap", "badkey", "badrecord", "system_limit",
    "normal", "kill", "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled", "erlang", "!", "try_clause",
    "all", "error_handler", "undefined_function", "r10", "f", "g", "b", "atom_to_list", "module_info",
    "get_module_info"])

/-- The exports. -/
def exports : alloc.vec.Vec (U32 × U32 × U32 × BeamcCore.Opt.ssa.FuncId) :=
  (vec [(31#u32, (36#u32, (1#u32, 4#u32))), (31#u32, (36#u32, (0#u32, 3#u32))), (31#u32, (34#u32, (1#u32, 2#u32))),
    (31#u32, (32#u32, (1#u32, 0#u32)))])

/-- `f/1`, lowered. -/
def low0 : BeamcCore.Mach.lower_rt.LowFunction :=
  (BeamcCore.Mach.lower_rt.LowFunction.mk (BeamcCore.Opt.ssa.SsaFunction.mk 0#u32 31#u32 32#u32 1#u16
    BeamcCore.Opt.ssa.CallConv.Boxed (vec [BeamcCore.Opt.ssa.ValType.Term]) (vec [BeamcCore.Opt.ssa.ValType.Term])
    (vec [(BeamcCore.Opt.ssa.SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(BeamcCore.Opt.ssa.SsaInstr.RedsCheck 1#u32)])
    (BeamcCore.Opt.ssa.SsaTerm.Jump 1#u32 (vec [0#u32]))), (BeamcCore.Opt.ssa.SsaBlock.mk 1#u32 (vec [1#u32]) (vec
    [(BeamcCore.Opt.ssa.SsaInstr.CallDirect (vec [3#u32]) 1#u32 (vec [1#u32]) none),
    (BeamcCore.Opt.ssa.SsaInstr.ConstAtom 4#u32 2#u32)]) (BeamcCore.Opt.ssa.SsaTerm.Return (vec [4#u32])))]) (vec
    [BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term])) (vec [(BeamcCore.Mach.lower_rt.Safepoint.mk
    0#u32 0#u32 0#u32 (vec [(0#u32, beamc_core.abi.GcRootKind.TaggedTerm)])), (BeamcCore.Mach.lower_rt.Safepoint.mk
    1#u32 0#u32 0#u32 (vec []))]))

/-- `g/1`, lowered. -/
def low1 : BeamcCore.Mach.lower_rt.LowFunction :=
  (BeamcCore.Mach.lower_rt.LowFunction.mk (BeamcCore.Opt.ssa.SsaFunction.mk 1#u32 31#u32 33#u32 1#u16
    BeamcCore.Opt.ssa.CallConv.Boxed (vec [BeamcCore.Opt.ssa.ValType.Term]) (vec [BeamcCore.Opt.ssa.ValType.Term])
    (vec [(BeamcCore.Opt.ssa.SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(BeamcCore.Opt.ssa.SsaInstr.RedsCheck 1#u32)])
    (BeamcCore.Opt.ssa.SsaTerm.Jump 2#u32 (vec [0#u32]))), (BeamcCore.Opt.ssa.SsaBlock.mk 1#u32 (vec []) (vec
    [(BeamcCore.Opt.ssa.SsaInstr.Line 7#u32), (BeamcCore.Opt.ssa.SsaInstr.ConstAtom 2#u32 8#u32)])
    (BeamcCore.Opt.ssa.SsaTerm.Raise 2#u64 2#u32)), (BeamcCore.Opt.ssa.SsaBlock.mk 2#u32 (vec [1#u32]) (vec
    [(BeamcCore.Opt.ssa.SsaInstr.Prim (vec [3#u32]) (BeamcCore.Opt.ssa.PrimOp.TypeTest
    BeamcCore.Opt.ssa.TypeTest.Integer) (vec [1#u32]) none)]) (BeamcCore.Opt.ssa.SsaTerm.Branch 3#u32 3#u32 (vec [])
    1#u32 (vec []))), (BeamcCore.Opt.ssa.SsaBlock.mk 3#u32 (vec []) (vec [(BeamcCore.Opt.ssa.SsaInstr.HeapCheck
    3#u32), (BeamcCore.Opt.ssa.SsaInstr.MakeTuple 4#u32 (vec [1#u32, 1#u32]) false)])
    (BeamcCore.Opt.ssa.SsaTerm.Return (vec [4#u32])))]) (vec [BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Bool,
    BeamcCore.Opt.ssa.ValType.Term])) (vec [(BeamcCore.Mach.lower_rt.Safepoint.mk 0#u32 0#u32 0#u32 (vec [(0#u32,
    beamc_core.abi.GcRootKind.TaggedTerm)])), (BeamcCore.Mach.lower_rt.Safepoint.mk 1#u32 2#u32 7#u32 (vec [])),
    (BeamcCore.Mach.lower_rt.Safepoint.mk 3#u32 0#u32 0#u32 (vec [(1#u32, beamc_core.abi.GcRootKind.TaggedTerm)]))]))

/-- `b/1`, lowered. -/
def low2 : BeamcCore.Mach.lower_rt.LowFunction :=
  (BeamcCore.Mach.lower_rt.LowFunction.mk (BeamcCore.Opt.ssa.SsaFunction.mk 2#u32 31#u32 34#u32 1#u16
    BeamcCore.Opt.ssa.CallConv.Boxed (vec [BeamcCore.Opt.ssa.ValType.Term]) (vec [BeamcCore.Opt.ssa.ValType.Term])
    (vec [(BeamcCore.Opt.ssa.SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(BeamcCore.Opt.ssa.SsaInstr.RedsCheck 1#u32)])
    (BeamcCore.Opt.ssa.SsaTerm.Jump 1#u32 (vec [0#u32]))), (BeamcCore.Opt.ssa.SsaBlock.mk 1#u32 (vec [1#u32]) (vec
    [(BeamcCore.Opt.ssa.SsaInstr.CallBif 3#u32 25#u32 35#u32 (vec [1#u32]) none),
    (BeamcCore.Opt.ssa.SsaInstr.ConstAtom 4#u32 2#u32)]) (BeamcCore.Opt.ssa.SsaTerm.Return (vec [4#u32])))]) (vec
    [BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term])) (vec [(BeamcCore.Mach.lower_rt.Safepoint.mk
    0#u32 0#u32 0#u32 (vec [(0#u32, beamc_core.abi.GcRootKind.TaggedTerm)])), (BeamcCore.Mach.lower_rt.Safepoint.mk
    1#u32 0#u32 0#u32 (vec [])), (BeamcCore.Mach.lower_rt.Safepoint.mk 1#u32 0#u32 0#u32 (vec []))]))

/-- `module_info/0`, lowered. -/
def low3 : BeamcCore.Mach.lower_rt.LowFunction :=
  (BeamcCore.Mach.lower_rt.LowFunction.mk (BeamcCore.Opt.ssa.SsaFunction.mk 3#u32 31#u32 36#u32 0#u16
    BeamcCore.Opt.ssa.CallConv.Boxed (vec []) (vec [BeamcCore.Opt.ssa.ValType.Term]) (vec
    [(BeamcCore.Opt.ssa.SsaBlock.mk 0#u32 (vec []) (vec [(BeamcCore.Opt.ssa.SsaInstr.RedsCheck 1#u32)])
    (BeamcCore.Opt.ssa.SsaTerm.Jump 1#u32 (vec []))), (BeamcCore.Opt.ssa.SsaBlock.mk 1#u32 (vec []) (vec
    [(BeamcCore.Opt.ssa.SsaInstr.ConstAtom 1#u32 31#u32)]) (BeamcCore.Opt.ssa.SsaTerm.TailCallBif 25#u32 37#u32 (vec
    [1#u32])))]) (vec [BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term])) (vec
    [(BeamcCore.Mach.lower_rt.Safepoint.mk 0#u32 0#u32 0#u32 (vec [])), (BeamcCore.Mach.lower_rt.Safepoint.mk 1#u32
    1#u32 0#u32 (vec []))]))

/-- `module_info/1`, lowered. -/
def low4 : BeamcCore.Mach.lower_rt.LowFunction :=
  (BeamcCore.Mach.lower_rt.LowFunction.mk (BeamcCore.Opt.ssa.SsaFunction.mk 4#u32 31#u32 36#u32 1#u16
    BeamcCore.Opt.ssa.CallConv.Boxed (vec [BeamcCore.Opt.ssa.ValType.Term]) (vec [BeamcCore.Opt.ssa.ValType.Term])
    (vec [(BeamcCore.Opt.ssa.SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(BeamcCore.Opt.ssa.SsaInstr.RedsCheck 1#u32)])
    (BeamcCore.Opt.ssa.SsaTerm.Jump 1#u32 (vec [0#u32]))), (BeamcCore.Opt.ssa.SsaBlock.mk 1#u32 (vec [1#u32]) (vec
    [(BeamcCore.Opt.ssa.SsaInstr.ConstAtom 3#u32 31#u32)]) (BeamcCore.Opt.ssa.SsaTerm.TailCallBif 25#u32 37#u32 (vec
    [3#u32, 1#u32])))]) (vec [BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term])) (vec [(BeamcCore.Mach.lower_rt.Safepoint.mk
    0#u32 0#u32 0#u32 (vec [(0#u32, beamc_core.abi.GcRootKind.TaggedTerm)])), (BeamcCore.Mach.lower_rt.Safepoint.mk
    1#u32 1#u32 0#u32 (vec []))]))

/-- The lowered program. -/
def lowR : BeamcCore.Mach.lower_rt.LowProgram :=
  BeamcCore.Mach.lower_rt.LowProgram.mk atoms (vec [low0, low1, low2, low3, low4]) exports (vec []) (vec []) (vec [])

/-- `f/1`, selected for x86-64. -/
def mach0 : BeamcCore.Mach.mach.PhysMachFunction :=
  (BeamcCore.Mach.mach.PhysMachFunction.mk 0#u32 31#u32 32#u32 1#u16 1#u32 1#u32 8#u32 0#u8 7#u32 (vec
    [(beamc_core.mach.MachOp.Lea 10#u8 4#u8 (-40)#i32), (beamc_core.mach.MachOp.Load 11#u8 15#u8 16#i32),
    (beamc_core.mach.MachOp.CmpRR 10#u8 11#u8), (beamc_core.mach.MachOp.Jcc beamc_core.mach.Cond.Ult 3#u32),
    (beamc_core.mach.MachOp.Label 4#u32), (beamc_core.mach.MachOp.FrameEnter 8#u32), (beamc_core.mach.MachOp.MovRR
    0#u8 7#u8), (beamc_core.mach.MachOp.AluRI beamc_core.mach.AluOp.Sub 14#u8 1#i32), (beamc_core.mach.MachOp.Jcc
    beamc_core.mach.Cond.Le 5#u32), (beamc_core.mach.MachOp.Label 6#u32), (beamc_core.mach.MachOp.MovRR 7#u8 0#u8),
    (beamc_core.mach.MachOp.CallFunc 1#u32 1#u32), (beamc_core.mach.MachOp.CmpRI 0#u8 19#i32),
    (beamc_core.mach.MachOp.Jcc beamc_core.mach.Cond.Eq 2#u32), (beamc_core.mach.MachOp.MovRI 0#u8 139#u64),
    (beamc_core.mach.MachOp.FrameExit 8#u32), beamc_core.mach.MachOp.Ret, beamc_core.mach.MachOp.Trap,
    (beamc_core.mach.MachOp.Label 3#u32), (beamc_core.mach.MachOp.GrowStack 8#u32), (beamc_core.mach.MachOp.Jmp
    4#u32), (beamc_core.mach.MachOp.Label 5#u32), (beamc_core.mach.MachOp.Store 0#u8 4#u8 0#i32),
    (beamc_core.mach.MachOp.MovRR 7#u8 15#u8), (beamc_core.mach.MachOp.CallRt beamc_core.mach.RtSym.Yield 0#u32),
    (beamc_core.mach.MachOp.Load 0#u8 4#u8 0#i32), (beamc_core.mach.MachOp.Jmp 6#u32), (beamc_core.mach.MachOp.Label
    2#u32), (beamc_core.mach.MachOp.MovRI 0#u8 19#u64), (beamc_core.mach.MachOp.FrameExit 8#u32),
    beamc_core.mach.MachOp.Ret]) (vec []) (vec [(BeamcCore.Mach.mach.MachSafepoint.mk 0#u32 (vec
    [(beamc_core.abi.StackMapRoot.mk beamc_core.abi.GcLocKind.StackSlot beamc_core.abi.GcRootKind.TaggedTerm
    0#i16)])), (BeamcCore.Mach.mach.MachSafepoint.mk 0#u32 (vec []))]) (BeamcCore.Opt.witness.FuncRegAllocWitness.mk
    0#u32 0#u32 (vec [(0#u32, (BeamcCore.Opt.witness.PhysLoc.Reg 0#u8)), (1#u32, (BeamcCore.Opt.witness.PhysLoc.Reg
    0#u8)), (3#u32, (BeamcCore.Opt.witness.PhysLoc.Reg 0#u8)), (4#u32, (BeamcCore.Opt.witness.PhysLoc.Reg 0#u8))]))
    BeamcCore.Mach.mach.RegAllocSource.BaselineAfterRejectedWitness (vec []))

/-- `g/1`, selected for x86-64. -/
def mach1 : BeamcCore.Mach.mach.PhysMachFunction :=
  (BeamcCore.Mach.mach.PhysMachFunction.mk 1#u32 31#u32 33#u32 1#u16 1#u32 1#u32 8#u32 0#u8 11#u32 (vec
    [(beamc_core.mach.MachOp.FrameEnter 8#u32), (beamc_core.mach.MachOp.MovRR 0#u8 7#u8),
    (beamc_core.mach.MachOp.AluRI beamc_core.mach.AluOp.Sub 14#u8 1#i32), (beamc_core.mach.MachOp.Jcc
    beamc_core.mach.Cond.Le 7#u32), (beamc_core.mach.MachOp.Label 8#u32), (beamc_core.mach.MachOp.MovRR 10#u8 0#u8),
    (beamc_core.mach.MachOp.AluRI beamc_core.mach.AluOp.And 10#u8 15#i32), (beamc_core.mach.MachOp.CmpRI 10#u8
    15#i32), (beamc_core.mach.MachOp.Jcc beamc_core.mach.Cond.Eq 3#u32), (beamc_core.mach.MachOp.MovRR 10#u8 0#u8),
    (beamc_core.mach.MachOp.AluRI beamc_core.mach.AluOp.And 10#u8 3#i32), (beamc_core.mach.MachOp.CmpRI 10#u8 2#i32),
    (beamc_core.mach.MachOp.Jcc beamc_core.mach.Cond.Ne 1#u32), (beamc_core.mach.MachOp.Load 10#u8 0#u8 (-2)#i32),
    (beamc_core.mach.MachOp.AluRI beamc_core.mach.AluOp.And 10#u8 60#i32), (beamc_core.mach.MachOp.CmpRI 10#u8
    8#i32), (beamc_core.mach.MachOp.Jcc beamc_core.mach.Cond.Eq 3#u32), (beamc_core.mach.MachOp.CmpRI 10#u8 12#i32),
    (beamc_core.mach.MachOp.Jcc beamc_core.mach.Cond.Ne 1#u32), (beamc_core.mach.MachOp.Label 3#u32),
    (beamc_core.mach.MachOp.Lea 10#u8 13#u8 24#i32), (beamc_core.mach.MachOp.Load 11#u8 15#u8 8#i32),
    (beamc_core.mach.MachOp.CmpRR 10#u8 11#u8), (beamc_core.mach.MachOp.Jcc beamc_core.mach.Cond.Ugt 9#u32),
    (beamc_core.mach.MachOp.Label 10#u32), (beamc_core.mach.MachOp.Store 0#u8 13#u8 8#i32),
    (beamc_core.mach.MachOp.Store 0#u8 13#u8 16#i32), (beamc_core.mach.MachOp.MovRI 10#u8 128#u64),
    (beamc_core.mach.MachOp.Store 10#u8 13#u8 0#i32), (beamc_core.mach.MachOp.Lea 0#u8 13#u8 2#i32),
    (beamc_core.mach.MachOp.AluRI beamc_core.mach.AluOp.Add 13#u8 24#i32), (beamc_core.mach.MachOp.FrameExit 8#u32),
    beamc_core.mach.MachOp.Ret, beamc_core.mach.MachOp.Trap, (beamc_core.mach.MachOp.Label 1#u32),
    (beamc_core.mach.MachOp.MovRI 0#u8 523#u64), (beamc_core.mach.MachOp.MovRR 2#u8 0#u8),
    (beamc_core.mach.MachOp.MovRR 7#u8 15#u8), (beamc_core.mach.MachOp.MovRI 6#u8 2#u64),
    (beamc_core.mach.MachOp.CallRt beamc_core.mach.RtSym.Raise 1#u32), (beamc_core.mach.MachOp.Jmp 4#u32),
    (beamc_core.mach.MachOp.Label 7#u32), (beamc_core.mach.MachOp.Store 0#u8 4#u8 0#i32),
    (beamc_core.mach.MachOp.MovRR 7#u8 15#u8), (beamc_core.mach.MachOp.CallRt beamc_core.mach.RtSym.Yield 0#u32),
    (beamc_core.mach.MachOp.Load 0#u8 4#u8 0#i32), (beamc_core.mach.MachOp.Jmp 8#u32), (beamc_core.mach.MachOp.Label
    9#u32), (beamc_core.mach.MachOp.Store 0#u8 4#u8 0#i32), (beamc_core.mach.MachOp.MovRR 7#u8 15#u8),
    (beamc_core.mach.MachOp.MovRI 6#u8 3#u64), (beamc_core.mach.MachOp.CallRt beamc_core.mach.RtSym.GcAlloc 2#u32),
    (beamc_core.mach.MachOp.Load 0#u8 4#u8 0#i32), (beamc_core.mach.MachOp.Jmp 10#u32), (beamc_core.mach.MachOp.Label
    4#u32), (beamc_core.mach.MachOp.MovRI 0#u8 19#u64), (beamc_core.mach.MachOp.FrameExit 8#u32),
    beamc_core.mach.MachOp.Ret]) (vec []) (vec [(BeamcCore.Mach.mach.MachSafepoint.mk 0#u32 (vec
    [(beamc_core.abi.StackMapRoot.mk beamc_core.abi.GcLocKind.StackSlot beamc_core.abi.GcRootKind.TaggedTerm
    0#i16)])), (BeamcCore.Mach.mach.MachSafepoint.mk 7#u32 (vec [])), (BeamcCore.Mach.mach.MachSafepoint.mk 0#u32
    (vec [(beamc_core.abi.StackMapRoot.mk beamc_core.abi.GcLocKind.StackSlot beamc_core.abi.GcRootKind.TaggedTerm
    0#i16)]))]) (BeamcCore.Opt.witness.FuncRegAllocWitness.mk 1#u32 0#u32 (vec [(0#u32,
    (BeamcCore.Opt.witness.PhysLoc.Reg 0#u8)), (1#u32, (BeamcCore.Opt.witness.PhysLoc.Reg 0#u8)), (2#u32,
    (BeamcCore.Opt.witness.PhysLoc.Reg 0#u8)), (3#u32, (BeamcCore.Opt.witness.PhysLoc.Reg 1#u8)), (4#u32,
    (BeamcCore.Opt.witness.PhysLoc.Reg 0#u8))])) BeamcCore.Mach.mach.RegAllocSource.BaselineAfterRejectedWitness (vec
    []))

/-- `b/1`, selected for x86-64. -/
def mach2 : BeamcCore.Mach.mach.PhysMachFunction :=
  (BeamcCore.Mach.mach.PhysMachFunction.mk 2#u32 31#u32 34#u32 1#u16 1#u32 1#u32 8#u32 0#u8 7#u32 (vec
    [(beamc_core.mach.MachOp.FrameEnter 8#u32), (beamc_core.mach.MachOp.MovRR 0#u8 7#u8),
    (beamc_core.mach.MachOp.AluRI beamc_core.mach.AluOp.Sub 14#u8 1#i32), (beamc_core.mach.MachOp.Jcc
    beamc_core.mach.Cond.Le 5#u32), (beamc_core.mach.MachOp.Label 6#u32), (beamc_core.mach.MachOp.MovRR 2#u8 0#u8),
    (beamc_core.mach.MachOp.MovRI 6#u8 54525977#u64), (beamc_core.mach.MachOp.CallFunc 4294967291#u32 1#u32),
    (beamc_core.mach.MachOp.CmpRI 0#u8 19#i32), (beamc_core.mach.MachOp.Jcc beamc_core.mach.Cond.Eq 2#u32),
    (beamc_core.mach.MachOp.MovRI 0#u8 139#u64), (beamc_core.mach.MachOp.FrameExit 8#u32),
    beamc_core.mach.MachOp.Ret, beamc_core.mach.MachOp.Trap, (beamc_core.mach.MachOp.Label 5#u32),
    (beamc_core.mach.MachOp.Store 0#u8 4#u8 0#i32), (beamc_core.mach.MachOp.MovRR 7#u8 15#u8),
    (beamc_core.mach.MachOp.CallRt beamc_core.mach.RtSym.Yield 0#u32), (beamc_core.mach.MachOp.Load 0#u8 4#u8 0#i32),
    (beamc_core.mach.MachOp.Jmp 6#u32), (beamc_core.mach.MachOp.Label 2#u32), (beamc_core.mach.MachOp.MovRI 0#u8
    19#u64), (beamc_core.mach.MachOp.FrameExit 8#u32), beamc_core.mach.MachOp.Ret]) (vec []) (vec
    [(BeamcCore.Mach.mach.MachSafepoint.mk 0#u32 (vec [(beamc_core.abi.StackMapRoot.mk
    beamc_core.abi.GcLocKind.StackSlot beamc_core.abi.GcRootKind.TaggedTerm 0#i16)])),
    (BeamcCore.Mach.mach.MachSafepoint.mk 0#u32 (vec []))]) (BeamcCore.Opt.witness.FuncRegAllocWitness.mk 2#u32 0#u32
    (vec [(0#u32, (BeamcCore.Opt.witness.PhysLoc.Reg 0#u8)), (1#u32, (BeamcCore.Opt.witness.PhysLoc.Reg 0#u8)),
    (3#u32, (BeamcCore.Opt.witness.PhysLoc.Reg 0#u8)), (4#u32, (BeamcCore.Opt.witness.PhysLoc.Reg 0#u8))]))
    BeamcCore.Mach.mach.RegAllocSource.BaselineAfterRejectedWitness (vec []))

/-- `module_info/0`, selected for x86-64. -/
def mach3 : BeamcCore.Mach.mach.PhysMachFunction :=
  (BeamcCore.Mach.mach.PhysMachFunction.mk 3#u32 31#u32 36#u32 0#u16 0#u32 1#u32 8#u32 0#u8 7#u32 (vec
    [(beamc_core.mach.MachOp.FrameEnter 8#u32), (beamc_core.mach.MachOp.AluRI beamc_core.mach.AluOp.Sub 14#u8 1#i32),
    (beamc_core.mach.MachOp.Jcc beamc_core.mach.Cond.Le 5#u32), (beamc_core.mach.MachOp.Label 6#u32),
    (beamc_core.mach.MachOp.MovRI 0#u8 1995#u64), (beamc_core.mach.MachOp.Store 0#u8 15#u8 104#i32),
    (beamc_core.mach.MachOp.MovRI 6#u8 4297392153#u64), (beamc_core.mach.MachOp.CallFunc 4294967292#u32 1#u32),
    (beamc_core.mach.MachOp.CmpRI 0#u8 0#i32), (beamc_core.mach.MachOp.Jcc beamc_core.mach.Cond.Eq 2#u32),
    (beamc_core.mach.MachOp.FrameExit 8#u32), (beamc_core.mach.MachOp.TailJmpInd 0#u8), beamc_core.mach.MachOp.Trap,
    (beamc_core.mach.MachOp.Label 5#u32), (beamc_core.mach.MachOp.MovRR 7#u8 15#u8), (beamc_core.mach.MachOp.CallRt
    beamc_core.mach.RtSym.Yield 0#u32), (beamc_core.mach.MachOp.Jmp 6#u32), (beamc_core.mach.MachOp.Label 2#u32),
    (beamc_core.mach.MachOp.MovRI 0#u8 19#u64), (beamc_core.mach.MachOp.FrameExit 8#u32),
    beamc_core.mach.MachOp.Ret]) (vec []) (vec [(BeamcCore.Mach.mach.MachSafepoint.mk 0#u32 (vec [])),
    (BeamcCore.Mach.mach.MachSafepoint.mk 0#u32 (vec []))]) (BeamcCore.Opt.witness.FuncRegAllocWitness.mk 3#u32 0#u32
    (vec [(1#u32, (BeamcCore.Opt.witness.PhysLoc.Reg 0#u8))])) BeamcCore.Mach.mach.RegAllocSource.Witness (vec []))

/-- `module_info/1`, selected for x86-64. -/
def mach4 : BeamcCore.Mach.mach.PhysMachFunction :=
  (BeamcCore.Mach.mach.PhysMachFunction.mk 4#u32 31#u32 36#u32 1#u16 1#u32 1#u32 8#u32 0#u8 7#u32 (vec
    [(beamc_core.mach.MachOp.FrameEnter 8#u32), (beamc_core.mach.MachOp.MovRR 0#u8 7#u8),
    (beamc_core.mach.MachOp.AluRI beamc_core.mach.AluOp.Sub 14#u8 1#i32), (beamc_core.mach.MachOp.Jcc
    beamc_core.mach.Cond.Le 5#u32), (beamc_core.mach.MachOp.Label 6#u32), (beamc_core.mach.MachOp.MovRI 1#u8
    1995#u64), (beamc_core.mach.MachOp.Store 1#u8 15#u8 104#i32), (beamc_core.mach.MachOp.Store 0#u8 15#u8 112#i32),
    (beamc_core.mach.MachOp.MovRI 6#u8 8592359449#u64), (beamc_core.mach.MachOp.CallFunc 4294967292#u32 1#u32),
    (beamc_core.mach.MachOp.CmpRI 0#u8 0#i32), (beamc_core.mach.MachOp.Jcc beamc_core.mach.Cond.Eq 2#u32),
    (beamc_core.mach.MachOp.FrameExit 8#u32), (beamc_core.mach.MachOp.TailJmpInd 0#u8), beamc_core.mach.MachOp.Trap,
    (beamc_core.mach.MachOp.Label 5#u32), (beamc_core.mach.MachOp.Store 0#u8 4#u8 0#i32),
    (beamc_core.mach.MachOp.MovRR 7#u8 15#u8), (beamc_core.mach.MachOp.CallRt beamc_core.mach.RtSym.Yield 0#u32),
    (beamc_core.mach.MachOp.Load 0#u8 4#u8 0#i32), (beamc_core.mach.MachOp.Jmp 6#u32), (beamc_core.mach.MachOp.Label
    2#u32), (beamc_core.mach.MachOp.MovRI 0#u8 19#u64), (beamc_core.mach.MachOp.FrameExit 8#u32),
    beamc_core.mach.MachOp.Ret]) (vec []) (vec [(BeamcCore.Mach.mach.MachSafepoint.mk 0#u32 (vec
    [(beamc_core.abi.StackMapRoot.mk beamc_core.abi.GcLocKind.StackSlot beamc_core.abi.GcRootKind.TaggedTerm
    0#i16)])), (BeamcCore.Mach.mach.MachSafepoint.mk 0#u32 (vec []))]) (BeamcCore.Opt.witness.FuncRegAllocWitness.mk
    4#u32 0#u32 (vec [(0#u32, (BeamcCore.Opt.witness.PhysLoc.Reg 0#u8)), (1#u32, (BeamcCore.Opt.witness.PhysLoc.Reg
    0#u8)), (3#u32, (BeamcCore.Opt.witness.PhysLoc.Reg 1#u8))]))
    BeamcCore.Mach.mach.RegAllocSource.BaselineAfterRejectedWitness (vec []))

/-- The selected program. -/
def machR : BeamcCore.Mach.mach.PhysMachProgram :=
  BeamcCore.Mach.mach.PhysMachProgram.mk atoms (vec [mach0, mach1, mach2, mach3, mach4]) exports (vec []) (vec [])
    (vec [])

/-- `f/1`'s certificate. -/
def cert0 : BeamcCore.Opt.certfmt.Cert :=
  (BeamcCore.Opt.certfmt.Cert.mk (BeamcCore.Opt.opt_verify.cut.CutCert.mk (vec [(0#u32, 0#u32)]) (vec
    [(BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec [0#u32]) (vec [0#u32, 1#u32]) (vec [0#u32, 0#u32])
    BeamcCore.Opt.opt_verify.cut.PathEnd.Exit), (BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec [1#u32])
    (vec [0#u32, 1#u32]) (vec [0#u32, 0#u32]) BeamcCore.Opt.opt_verify.cut.PathEnd.Exit)]) (vec
    [(BeamcCore.Opt.opt_verify.cut.CutInv.mk (vec []) (vec []))]) (vec [])) (vec
    [(BeamcCore.Opt.certfmt.ContractExt.mk (vec []) (vec []) (vec []) (vec []) (vec [])
    (BeamcCore.Opt.certfmt.MachCarry.mk false none false false) (vec [((BeamcCore.Opt.certfmt.MachLoc.Reg 3#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 3#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 5#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 5#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 7#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8 (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 0#u32))),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 12#u32), (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 12#u32))]))]) (vec
    [(BeamcCore.Opt.certfmt.PathExt.mk (vec [(12#u32, 2#u32)]) (vec []) (vec []) 4294967295#u32 (vec
    [(BeamcCore.Opt.certfmt.WordPremise.TgtLit 3#u32 true)]) (vec [])), (BeamcCore.Opt.certfmt.PathExt.mk (vec
    [(23#u32, 2#u32)]) (vec []) (vec []) 4294967295#u32 (vec [(BeamcCore.Opt.certfmt.WordPremise.TgtLit 3#u32
    false)]) (vec []))]) (vec [1#u32]))

/-- `g/1`'s certificate. -/
def cert1 : BeamcCore.Opt.certfmt.Cert :=
  (BeamcCore.Opt.certfmt.Cert.mk (BeamcCore.Opt.opt_verify.cut.CutCert.mk (vec [(0#u32, 0#u32), (1#u32, 1#u32),
    (3#u32, 3#u32)]) (vec [(BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec [0#u32]) (vec [0#u32, 2#u32])
    (vec [0#u32, 0#u32]) (BeamcCore.Opt.opt_verify.cut.PathEnd.Block 3#u32)),
    (BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec [1#u32, 0#u32]) (vec [0#u32, 2#u32]) (vec [0#u32,
    1#u32]) (BeamcCore.Opt.opt_verify.cut.PathEnd.Block 1#u32)), (BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec
    [0#u32]) (vec [1#u32, 1#u32, 0#u32]) (vec [0#u32, 2#u32]) (vec [0#u32, 0#u32])
    (BeamcCore.Opt.opt_verify.cut.PathEnd.Block 3#u32)), (BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec
    [1#u32, 1#u32, 1#u32, 0#u32]) (vec [0#u32, 2#u32]) (vec [0#u32, 1#u32])
    (BeamcCore.Opt.opt_verify.cut.PathEnd.Block 1#u32)), (BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec
    [1#u32, 1#u32, 1#u32, 1#u32]) (vec [0#u32, 2#u32]) (vec [0#u32, 0#u32])
    (BeamcCore.Opt.opt_verify.cut.PathEnd.Block 3#u32)), (BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [1#u32]) (vec
    []) (vec [1#u32]) (vec [0#u32]) BeamcCore.Opt.opt_verify.cut.PathEnd.Exit),
    (BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [3#u32]) (vec []) (vec [3#u32]) (vec [0#u32])
    BeamcCore.Opt.opt_verify.cut.PathEnd.Exit)]) (vec [(BeamcCore.Opt.opt_verify.cut.CutInv.mk (vec []) (vec [])),
    (BeamcCore.Opt.opt_verify.cut.CutInv.mk (vec []) (vec [])), (BeamcCore.Opt.opt_verify.cut.CutInv.mk (vec []) (vec
    []))]) (vec [])) (vec [(BeamcCore.Opt.certfmt.ContractExt.mk (vec []) (vec []) (vec []) (vec []) (vec [])
    (BeamcCore.Opt.certfmt.MachCarry.mk false none false false) (vec [((BeamcCore.Opt.certfmt.MachLoc.Reg 3#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 3#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 5#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 5#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 7#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8 (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 0#u32))),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 12#u32), (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 12#u32))])),
    (BeamcCore.Opt.certfmt.ContractExt.mk (vec []) (vec []) (vec []) (vec []) (vec [])
    (BeamcCore.Opt.certfmt.MachCarry.mk false none false false) (vec [((BeamcCore.Opt.certfmt.MachLoc.Reg 3#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 3#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 5#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 5#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 12#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 12#u32))])), (BeamcCore.Opt.certfmt.ContractExt.mk (vec []) (vec [])
    (vec []) (vec []) (vec []) (BeamcCore.Opt.certfmt.MachCarry.mk false none false false) (vec
    [((BeamcCore.Opt.certfmt.MachLoc.Reg 0#u32), (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8
    (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 1#u32))), ((BeamcCore.Opt.certfmt.MachLoc.Reg 3#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 3#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 5#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 5#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 12#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 12#u32))]))]) (vec [(BeamcCore.Opt.certfmt.PathExt.mk (vec []) (vec
    [(BeamcCore.Opt.certfmt.Decision.FromTgtWord 8#u32 27#u16 0#u32 1#u32)]) (vec []) 4294967295#u32 (vec
    [(BeamcCore.Opt.certfmt.WordPremise.TgtLit 8#u32 true)]) (vec [])), (BeamcCore.Opt.certfmt.PathExt.mk (vec [])
    (vec [(BeamcCore.Opt.certfmt.Decision.FromTgtWord 8#u32 27#u16 0#u32 2#u32)]) (vec []) 4294967295#u32 (vec
    [(BeamcCore.Opt.certfmt.WordPremise.TgtLit 8#u32 false), (BeamcCore.Opt.certfmt.WordPremise.TgtLit 13#u32 true)])
    (vec [])), (BeamcCore.Opt.certfmt.PathExt.mk (vec []) (vec [(BeamcCore.Opt.certfmt.Decision.FromTgtWord 8#u32
    27#u16 0#u32 3#u32)]) (vec []) 4294967295#u32 (vec [(BeamcCore.Opt.certfmt.WordPremise.TgtLit 8#u32 false),
    (BeamcCore.Opt.certfmt.WordPremise.TgtLit 13#u32 false), (BeamcCore.Opt.certfmt.WordPremise.TgtLit 18#u32 true)])
    (vec [])), (BeamcCore.Opt.certfmt.PathExt.mk (vec []) (vec [(BeamcCore.Opt.certfmt.Decision.FromTgtWord 8#u32
    27#u16 0#u32 4#u32)]) (vec []) 4294967295#u32 (vec [(BeamcCore.Opt.certfmt.WordPremise.TgtLit 8#u32 false),
    (BeamcCore.Opt.certfmt.WordPremise.TgtLit 13#u32 false), (BeamcCore.Opt.certfmt.WordPremise.TgtLit 18#u32 false),
    (BeamcCore.Opt.certfmt.WordPremise.TgtLit 21#u32 true)]) (vec [])), (BeamcCore.Opt.certfmt.PathExt.mk (vec [])
    (vec [(BeamcCore.Opt.certfmt.Decision.FromTgtWord 8#u32 27#u16 0#u32 4#u32)]) (vec []) 4294967295#u32 (vec
    [(BeamcCore.Opt.certfmt.WordPremise.TgtLit 8#u32 false), (BeamcCore.Opt.certfmt.WordPremise.TgtLit 13#u32 false),
    (BeamcCore.Opt.certfmt.WordPremise.TgtLit 18#u32 false), (BeamcCore.Opt.certfmt.WordPremise.TgtLit 21#u32
    false)]) (vec [])), (BeamcCore.Opt.certfmt.PathExt.mk (vec []) (vec []) (vec []) 4294967295#u32 (vec []) (vec
    [])), (BeamcCore.Opt.certfmt.PathExt.mk (vec []) (vec []) (vec []) 4294967295#u32 (vec []) (vec []))]) (vec
    [1#u32, 0#u32, 0#u32]))

/-- `b/1`'s certificate. -/
def cert2 : BeamcCore.Opt.certfmt.Cert :=
  (BeamcCore.Opt.certfmt.Cert.mk (BeamcCore.Opt.opt_verify.cut.CutCert.mk (vec [(0#u32, 0#u32)]) (vec
    [(BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec []) (vec [0#u32, 1#u32]) (vec [0#u32, 0#u32])
    BeamcCore.Opt.opt_verify.cut.PathEnd.Exit)]) (vec [(BeamcCore.Opt.opt_verify.cut.CutInv.mk (vec []) (vec []))])
    (vec [])) (vec [(BeamcCore.Opt.certfmt.ContractExt.mk (vec []) (vec []) (vec []) (vec []) (vec [])
    (BeamcCore.Opt.certfmt.MachCarry.mk false none false false) (vec [((BeamcCore.Opt.certfmt.MachLoc.Reg 3#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 3#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 5#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 5#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 7#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8 (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 0#u32))),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 12#u32), (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 12#u32))]))]) (vec
    [(BeamcCore.Opt.certfmt.PathExt.mk (vec [(7#u32, 2#u32)]) (vec []) (vec []) 4294967295#u32 (vec []) (vec []))])
    (vec [1#u32]))

/-- `module_info/0`'s certificate. -/
def cert3 : BeamcCore.Opt.certfmt.Cert :=
  (BeamcCore.Opt.certfmt.Cert.mk (BeamcCore.Opt.opt_verify.cut.CutCert.mk (vec [(0#u32, 0#u32)]) (vec
    [(BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec [0#u32]) (vec [0#u32, 1#u32]) (vec [0#u32, 0#u32])
    BeamcCore.Opt.opt_verify.cut.PathEnd.Exit), (BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec [1#u32])
    (vec [0#u32, 1#u32]) (vec [0#u32, 0#u32]) BeamcCore.Opt.opt_verify.cut.PathEnd.Exit)]) (vec
    [(BeamcCore.Opt.opt_verify.cut.CutInv.mk (vec []) (vec []))]) (vec [])) (vec
    [(BeamcCore.Opt.certfmt.ContractExt.mk (vec []) (vec []) (vec []) (vec []) (vec [])
    (BeamcCore.Opt.certfmt.MachCarry.mk false none false false) (vec [((BeamcCore.Opt.certfmt.MachLoc.Reg 3#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 3#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 5#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 5#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 12#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 12#u32))]))]) (vec [(BeamcCore.Opt.certfmt.PathExt.mk (vec [(9#u32,
    3#u32)]) (vec []) (vec []) 4294967295#u32 (vec [(BeamcCore.Opt.certfmt.WordPremise.TgtLit 2#u32 true)]) (vec
    [])), (BeamcCore.Opt.certfmt.PathExt.mk (vec [(15#u32, 3#u32)]) (vec []) (vec []) 4294967295#u32 (vec
    [(BeamcCore.Opt.certfmt.WordPremise.TgtLit 2#u32 false)]) (vec []))]) (vec [1#u32]))

/-- `module_info/1`'s certificate. -/
def cert4 : BeamcCore.Opt.certfmt.Cert :=
  (BeamcCore.Opt.certfmt.Cert.mk (BeamcCore.Opt.opt_verify.cut.CutCert.mk (vec [(0#u32, 0#u32)]) (vec
    [(BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec []) (vec [0#u32, 1#u32]) (vec [0#u32, 0#u32])
    BeamcCore.Opt.opt_verify.cut.PathEnd.Exit)]) (vec [(BeamcCore.Opt.opt_verify.cut.CutInv.mk (vec []) (vec []))])
    (vec [])) (vec [(BeamcCore.Opt.certfmt.ContractExt.mk (vec []) (vec []) (vec []) (vec []) (vec [])
    (BeamcCore.Opt.certfmt.MachCarry.mk false none false false) (vec [((BeamcCore.Opt.certfmt.MachLoc.Reg 3#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 3#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 5#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 5#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 7#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8 (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 0#u32))),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 12#u32), (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 12#u32))]))]) (vec
    [(BeamcCore.Opt.certfmt.PathExt.mk (vec [(9#u32, 3#u32)]) (vec []) (vec []) 4294967295#u32 (vec []) (vec []))])
    (vec [1#u32]))

/-- The certificates. -/
def certsR : Slice BeamcCore.Opt.certfmt.Cert := slice [cert0, cert1, cert2, cert3, cert4]

end BeamcProofs.Top.R10.Sample
