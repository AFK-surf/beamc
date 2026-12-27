import BeamcProofs.Top.F0.RunData
import BeamcProofs.Top.R10.DynTailData

/-!
# The dynamic tail call sample: the lowered program and its certificates (x86-64)

The compiled module (`crates/beamc-driver/tests/fixtures/dyn_tail.erl`):

```erlang
-module(dyn_tail).
-export([none/2, one/3, four/6]).
none(M, F) -> M:F().
one(M, F, A) -> M:F(A).
four(M, F, A, B, C, D) -> M:F(D, A, B, C).
```

`lowD` is the lowered program as the Rust compiler gives it, `certsD` the producer's certificates
(`beamc_oracle::cut_cert::cut_certs_any`), printed from Rust's `Debug` output of

    cargo run -p beamc-bench --example cut_dump -- crates/beamc-driver/tests/fixtures/dyn_tail.beam

No check compares this file with that output again: that they are the compiler's rests on the printing, not on a proof.
What they are worth is `DynTailAccepted.accepted_dyn`, the extracted checker's acceptance, evaluated by the kernel. The
selected program there is `DynTailData.machD`, which the generating test compares with the driver's on every run.
-/

namespace BeamcProofs.Top.R10.DynTailSample

open Aeneas Aeneas.Std
open BeamcProofs.Top.F0.RunData (vec slice)

set_option maxRecDepth 100000

/-- The atom table. -/
def atoms : alloc.vec.Vec String :=
  (vec ["false", "true", "ok", "error", "undefined", "badarg", "badarith", "badmatch", "function_clause",
    "case_clause", "if_clause", "undef", "badarity", "badfun", "badmap", "badkey", "badrecord", "system_limit",
    "normal", "kill", "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled", "erlang", "!",
    "try_clause", "all", "error_handler", "undefined_function", "dyn_tail", "none", "one", "four", "module_info",
    "get_module_info"])

/-- The exports. -/
def exports : alloc.vec.Vec (U32 × U32 × U32 × BeamcCore.Opt.ssa.FuncId) :=
  (vec [(31#u32, (35#u32, (1#u32, 4#u32))), (31#u32, (35#u32, (0#u32, 3#u32))), (31#u32, (34#u32, (6#u32, 2#u32))),
    (31#u32, (33#u32, (3#u32, 1#u32))), (31#u32, (32#u32, (2#u32, 0#u32)))])

/-- `none/2`, lowered. -/
def low0 : BeamcCore.Mach.lower_rt.LowFunction :=
  (BeamcCore.Mach.lower_rt.LowFunction.mk (BeamcCore.Opt.ssa.SsaFunction.mk 0#u32 31#u32 32#u32 2#u16
    BeamcCore.Opt.ssa.CallConv.Boxed (vec [BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term]) (vec
    [BeamcCore.Opt.ssa.ValType.Term]) (vec [(BeamcCore.Opt.ssa.SsaBlock.mk 0#u32 (vec [0#u32, 1#u32]) (vec
    [(BeamcCore.Opt.ssa.SsaInstr.RedsCheck 1#u32)]) (BeamcCore.Opt.ssa.SsaTerm.Jump 1#u32 (vec [0#u32, 1#u32]))),
    (BeamcCore.Opt.ssa.SsaBlock.mk 1#u32 (vec [2#u32, 3#u32]) (vec []) (BeamcCore.Opt.ssa.SsaTerm.TailCallApply
    2#u32 3#u32 (vec [])))]) (vec [BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term])) (vec
    [(BeamcCore.Mach.lower_rt.Safepoint.mk 0#u32 0#u32 0#u32 (vec [(0#u32, beamc_core.abi.GcRootKind.TaggedTerm),
    (1#u32, beamc_core.abi.GcRootKind.TaggedTerm)])), (BeamcCore.Mach.lower_rt.Safepoint.mk 1#u32 0#u32 0#u32 (vec
    []))]))

/-- `one/3`, lowered. -/
def low1 : BeamcCore.Mach.lower_rt.LowFunction :=
  (BeamcCore.Mach.lower_rt.LowFunction.mk (BeamcCore.Opt.ssa.SsaFunction.mk 1#u32 31#u32 33#u32 3#u16
    BeamcCore.Opt.ssa.CallConv.Boxed (vec [BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term]) (vec [BeamcCore.Opt.ssa.ValType.Term]) (vec [(BeamcCore.Opt.ssa.SsaBlock.mk
    0#u32 (vec [0#u32, 1#u32, 2#u32]) (vec [(BeamcCore.Opt.ssa.SsaInstr.RedsCheck 1#u32)])
    (BeamcCore.Opt.ssa.SsaTerm.Jump 1#u32 (vec [0#u32, 1#u32, 2#u32]))), (BeamcCore.Opt.ssa.SsaBlock.mk 1#u32 (vec
    [3#u32, 4#u32, 5#u32]) (vec []) (BeamcCore.Opt.ssa.SsaTerm.TailCallApply 3#u32 4#u32 (vec [5#u32])))]) (vec
    [BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term])) (vec [(BeamcCore.Mach.lower_rt.Safepoint.mk 0#u32 0#u32 0#u32 (vec [(0#u32,
    beamc_core.abi.GcRootKind.TaggedTerm), (1#u32, beamc_core.abi.GcRootKind.TaggedTerm), (2#u32,
    beamc_core.abi.GcRootKind.TaggedTerm)])), (BeamcCore.Mach.lower_rt.Safepoint.mk 1#u32 0#u32 0#u32 (vec []))]))

/-- `four/6`, lowered. -/
def low2 : BeamcCore.Mach.lower_rt.LowFunction :=
  (BeamcCore.Mach.lower_rt.LowFunction.mk (BeamcCore.Opt.ssa.SsaFunction.mk 2#u32 31#u32 34#u32 6#u16
    BeamcCore.Opt.ssa.CallConv.Boxed (vec [BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term]) (vec [BeamcCore.Opt.ssa.ValType.Term]) (vec [(BeamcCore.Opt.ssa.SsaBlock.mk
    0#u32 (vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32]) (vec [(BeamcCore.Opt.ssa.SsaInstr.RedsCheck 1#u32)])
    (BeamcCore.Opt.ssa.SsaTerm.Jump 1#u32 (vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32]))),
    (BeamcCore.Opt.ssa.SsaBlock.mk 1#u32 (vec [6#u32, 7#u32, 8#u32, 9#u32, 10#u32, 11#u32]) (vec [])
    (BeamcCore.Opt.ssa.SsaTerm.TailCallApply 6#u32 7#u32 (vec [11#u32, 8#u32, 9#u32, 10#u32])))]) (vec
    [BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term])) (vec [(BeamcCore.Mach.lower_rt.Safepoint.mk 0#u32 0#u32 0#u32 (vec [(0#u32,
    beamc_core.abi.GcRootKind.TaggedTerm), (1#u32, beamc_core.abi.GcRootKind.TaggedTerm), (2#u32,
    beamc_core.abi.GcRootKind.TaggedTerm), (3#u32, beamc_core.abi.GcRootKind.TaggedTerm), (4#u32,
    beamc_core.abi.GcRootKind.TaggedTerm), (5#u32, beamc_core.abi.GcRootKind.TaggedTerm)])),
    (BeamcCore.Mach.lower_rt.Safepoint.mk 1#u32 0#u32 0#u32 (vec []))]))

/-- `module_info/0`, lowered. -/
def low3 : BeamcCore.Mach.lower_rt.LowFunction :=
  (BeamcCore.Mach.lower_rt.LowFunction.mk (BeamcCore.Opt.ssa.SsaFunction.mk 3#u32 31#u32 35#u32 0#u16
    BeamcCore.Opt.ssa.CallConv.Boxed (vec []) (vec [BeamcCore.Opt.ssa.ValType.Term]) (vec
    [(BeamcCore.Opt.ssa.SsaBlock.mk 0#u32 (vec []) (vec [(BeamcCore.Opt.ssa.SsaInstr.RedsCheck 1#u32)])
    (BeamcCore.Opt.ssa.SsaTerm.Jump 1#u32 (vec []))), (BeamcCore.Opt.ssa.SsaBlock.mk 1#u32 (vec []) (vec
    [(BeamcCore.Opt.ssa.SsaInstr.ConstAtom 1#u32 31#u32)]) (BeamcCore.Opt.ssa.SsaTerm.TailCallBif 25#u32 36#u32 (vec
    [1#u32])))]) (vec [BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term])) (vec
    [(BeamcCore.Mach.lower_rt.Safepoint.mk 0#u32 0#u32 0#u32 (vec [])), (BeamcCore.Mach.lower_rt.Safepoint.mk 1#u32
    1#u32 0#u32 (vec []))]))

/-- `module_info/1`, lowered. -/
def low4 : BeamcCore.Mach.lower_rt.LowFunction :=
  (BeamcCore.Mach.lower_rt.LowFunction.mk (BeamcCore.Opt.ssa.SsaFunction.mk 4#u32 31#u32 35#u32 1#u16
    BeamcCore.Opt.ssa.CallConv.Boxed (vec [BeamcCore.Opt.ssa.ValType.Term]) (vec [BeamcCore.Opt.ssa.ValType.Term])
    (vec [(BeamcCore.Opt.ssa.SsaBlock.mk 0#u32 (vec [0#u32]) (vec [(BeamcCore.Opt.ssa.SsaInstr.RedsCheck 1#u32)])
    (BeamcCore.Opt.ssa.SsaTerm.Jump 1#u32 (vec [0#u32]))), (BeamcCore.Opt.ssa.SsaBlock.mk 1#u32 (vec [1#u32]) (vec
    [(BeamcCore.Opt.ssa.SsaInstr.ConstAtom 3#u32 31#u32)]) (BeamcCore.Opt.ssa.SsaTerm.TailCallBif 25#u32 36#u32 (vec
    [3#u32, 1#u32])))]) (vec [BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term,
    BeamcCore.Opt.ssa.ValType.Term, BeamcCore.Opt.ssa.ValType.Term])) (vec [(BeamcCore.Mach.lower_rt.Safepoint.mk
    0#u32 0#u32 0#u32 (vec [(0#u32, beamc_core.abi.GcRootKind.TaggedTerm)])), (BeamcCore.Mach.lower_rt.Safepoint.mk
    1#u32 1#u32 0#u32 (vec []))]))

/-- The lowered program. -/
def lowD : BeamcCore.Mach.lower_rt.LowProgram :=
  BeamcCore.Mach.lower_rt.LowProgram.mk atoms (vec [low0, low1, low2, low3, low4]) exports (vec []) (vec []) (vec
    [])

/-- `none/2`'s certificate. -/
def cert0 : BeamcCore.Opt.certfmt.Cert :=
  (BeamcCore.Opt.certfmt.Cert.mk (BeamcCore.Opt.opt_verify.cut.CutCert.mk (vec [(0#u32, 0#u32)]) (vec
    [(BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec []) (vec [0#u32, 1#u32]) (vec [0#u32, 0#u32])
    BeamcCore.Opt.opt_verify.cut.PathEnd.Exit)]) (vec [(BeamcCore.Opt.opt_verify.cut.CutInv.mk (vec []) (vec []))])
    (vec [])) (vec [(BeamcCore.Opt.certfmt.ContractExt.mk (vec []) (vec []) (vec []) (vec []) (vec [])
    (BeamcCore.Opt.certfmt.MachCarry.mk false none false false) (vec [((BeamcCore.Opt.certfmt.MachLoc.Reg 3#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 3#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 5#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 5#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 6#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8 (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 1#u32))),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 7#u32), (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8
    (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 0#u32))), ((BeamcCore.Opt.certfmt.MachLoc.Reg 12#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 12#u32))]))]) (vec [(BeamcCore.Opt.certfmt.PathExt.mk (vec [(9#u32,
    2#u32)]) (vec []) (vec []) 4294967295#u32 (vec []) (vec []))]) (vec [1#u32]))

/-- `one/3`'s certificate. -/
def cert1 : BeamcCore.Opt.certfmt.Cert :=
  (BeamcCore.Opt.certfmt.Cert.mk (BeamcCore.Opt.opt_verify.cut.CutCert.mk (vec [(0#u32, 0#u32)]) (vec
    [(BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec []) (vec [0#u32, 1#u32]) (vec [0#u32, 0#u32])
    BeamcCore.Opt.opt_verify.cut.PathEnd.Exit)]) (vec [(BeamcCore.Opt.opt_verify.cut.CutInv.mk (vec []) (vec []))])
    (vec [])) (vec [(BeamcCore.Opt.certfmt.ContractExt.mk (vec []) (vec []) (vec []) (vec []) (vec [])
    (BeamcCore.Opt.certfmt.MachCarry.mk false none false false) (vec [((BeamcCore.Opt.certfmt.MachLoc.Reg 2#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8 (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 2#u32))),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 3#u32), (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 3#u32)),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 5#u32), (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 5#u32)),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 6#u32), (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8
    (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 1#u32))), ((BeamcCore.Opt.certfmt.MachLoc.Reg 7#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8 (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 0#u32))),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 12#u32), (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 12#u32))]))]) (vec
    [(BeamcCore.Opt.certfmt.PathExt.mk (vec [(10#u32, 2#u32)]) (vec []) (vec []) 4294967295#u32 (vec []) (vec []))])
    (vec [1#u32]))

/-- `four/6`'s certificate. -/
def cert2 : BeamcCore.Opt.certfmt.Cert :=
  (BeamcCore.Opt.certfmt.Cert.mk (BeamcCore.Opt.opt_verify.cut.CutCert.mk (vec [(0#u32, 0#u32)]) (vec
    [(BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec []) (vec [0#u32, 1#u32]) (vec [0#u32, 0#u32])
    BeamcCore.Opt.opt_verify.cut.PathEnd.Exit)]) (vec [(BeamcCore.Opt.opt_verify.cut.CutInv.mk (vec []) (vec []))])
    (vec [])) (vec [(BeamcCore.Opt.certfmt.ContractExt.mk (vec []) (vec []) (vec []) (vec []) (vec [])
    (BeamcCore.Opt.certfmt.MachCarry.mk false none false false) (vec [((BeamcCore.Opt.certfmt.MachLoc.Reg 1#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8 (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 3#u32))),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 2#u32), (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8
    (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 2#u32))), ((BeamcCore.Opt.certfmt.MachLoc.Reg 3#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 3#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 5#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 5#u32)), ((BeamcCore.Opt.certfmt.MachLoc.Reg 6#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8 (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 1#u32))),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 7#u32), (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8
    (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 0#u32))), ((BeamcCore.Opt.certfmt.MachLoc.Reg 8#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8 (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 4#u32))),
    ((BeamcCore.Opt.certfmt.MachLoc.Reg 9#u32), (BeamcCore.Opt.certfmt.LocMeaning.Val 0#u8
    (BeamcCore.Opt.opt_verify.cut.ValExpr.Val 5#u32))), ((BeamcCore.Opt.certfmt.MachLoc.Reg 12#u32),
    (BeamcCore.Opt.certfmt.LocMeaning.EntryWord 12#u32))]))]) (vec [(BeamcCore.Opt.certfmt.PathExt.mk (vec [(17#u32,
    2#u32)]) (vec []) (vec []) 4294967295#u32 (vec []) (vec []))]) (vec [1#u32]))

/-- `module_info/0`'s certificate. -/
def cert3 : BeamcCore.Opt.certfmt.Cert :=
  (BeamcCore.Opt.certfmt.Cert.mk (BeamcCore.Opt.opt_verify.cut.CutCert.mk (vec [(0#u32, 0#u32)]) (vec
    [(BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec [0#u32]) (vec [0#u32, 1#u32]) (vec [0#u32, 0#u32])
    BeamcCore.Opt.opt_verify.cut.PathEnd.Exit), (BeamcCore.Opt.opt_verify.cut.PathCert.mk (vec [0#u32]) (vec
    [1#u32]) (vec [0#u32, 1#u32]) (vec [0#u32, 0#u32]) BeamcCore.Opt.opt_verify.cut.PathEnd.Exit)]) (vec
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
def certsD : Slice BeamcCore.Opt.certfmt.Cert :=
  slice [cert0, cert1, cert2, cert3, cert4]

end BeamcProofs.Top.R10.DynTailSample
