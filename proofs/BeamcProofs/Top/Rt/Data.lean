import BeamcProofs.Sim.BeamToSsa.LiftFixtureData

/-!
# The lift hop's witness: the program

The bytes of `rt.beam`, the module they decode to, the lift plan and the lifted program.
Printed by `DiffFuzzMain/LiftRunData.lean`, which runs the extracted stages on `tests/fixtures/rt/rt.beam` outside the
kernel. Nothing is taken on trust: each value is a side of an equation that the kernel checks in `Top/Rt`.
-/

namespace BeamcProofs.Top.Rt.Data

open Aeneas Aeneas.Std BeamcCore.Opt
open beamc_core.beam BeamcCore.Opt.ssa BeamcCore.Opt.ssa.program BeamcCore.Lift.ssa.program BeamcCore.Lift.ssa.atoms
open BeamcProofs.Sim.BeamToSsa.LiftOptimizedEcho.Fixture (vec)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- No block, no function. -/
abbrev none_ : U32 := 4294967295#u32

/-- `tests/fixtures/rt/rt.beam`. -/
def raw : Slice Std.U8 :=
    Slice.from [70#u8, 79#u8, 82#u8, 49#u8, 0#u8, 0#u8, 2#u8, 72#u8, 66#u8, 69#u8, 65#u8, 77#u8, 65#u8, 116#u8,
    85#u8, 56#u8, 0#u8, 0#u8, 0#u8, 51#u8, 255#u8, 255#u8, 255#u8, 248#u8, 32#u8, 114#u8, 116#u8, 16#u8, 102#u8,
    32#u8, 111#u8, 107#u8, 16#u8, 103#u8, 16#u8, 97#u8, 176#u8, 109#u8, 111#u8, 100#u8, 117#u8, 108#u8, 101#u8,
    95#u8, 105#u8, 110#u8, 102#u8, 111#u8, 96#u8, 101#u8, 114#u8, 108#u8, 97#u8, 110#u8, 103#u8, 240#u8, 103#u8,
    101#u8, 116#u8, 95#u8, 109#u8, 111#u8, 100#u8, 117#u8, 108#u8, 101#u8, 95#u8, 105#u8, 110#u8, 102#u8,
    111#u8, 0#u8, 67#u8, 111#u8, 100#u8, 101#u8, 0#u8, 0#u8, 0#u8, 125#u8, 0#u8, 0#u8, 0#u8, 16#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 181#u8, 0#u8, 0#u8, 0#u8, 12#u8, 0#u8, 0#u8, 0#u8, 4#u8, 1#u8, 16#u8, 153#u8,
    16#u8, 2#u8, 18#u8, 34#u8, 16#u8, 1#u8, 32#u8, 12#u8, 16#u8, 16#u8, 104#u8, 4#u8, 53#u8, 153#u8, 32#u8,
    4#u8, 16#u8, 117#u8, 105#u8, 4#u8, 18#u8, 16#u8, 19#u8, 1#u8, 48#u8, 106#u8, 4#u8, 1#u8, 64#u8, 23#u8,
    85#u8, 3#u8, 21#u8, 18#u8, 16#u8, 19#u8, 1#u8, 80#u8, 26#u8, 69#u8, 161#u8, 22#u8, 64#u8, 50#u8, 3#u8,
    18#u8, 16#u8, 19#u8, 1#u8, 96#u8, 153#u8, 48#u8, 2#u8, 18#u8, 66#u8, 16#u8, 1#u8, 112#u8, 43#u8, 101#u8,
    3#u8, 82#u8, 64#u8, 50#u8, 3#u8, 19#u8, 1#u8, 128#u8, 153#u8, 0#u8, 2#u8, 18#u8, 98#u8, 0#u8, 1#u8, 144#u8,
    64#u8, 18#u8, 3#u8, 78#u8, 16#u8, 0#u8, 1#u8, 160#u8, 153#u8, 0#u8, 2#u8, 18#u8, 98#u8, 16#u8, 1#u8, 176#u8,
    64#u8, 3#u8, 19#u8, 64#u8, 18#u8, 3#u8, 78#u8, 32#u8, 16#u8, 3#u8, 0#u8, 0#u8, 0#u8, 83#u8, 116#u8, 114#u8,
    84#u8, 0#u8, 0#u8, 0#u8, 0#u8, 73#u8, 109#u8, 112#u8, 84#u8, 0#u8, 0#u8, 0#u8, 28#u8, 0#u8, 0#u8, 0#u8,
    2#u8, 0#u8, 0#u8, 0#u8, 7#u8, 0#u8, 0#u8, 0#u8, 8#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 7#u8, 0#u8,
    0#u8, 0#u8, 8#u8, 0#u8, 0#u8, 0#u8, 2#u8, 69#u8, 120#u8, 112#u8, 84#u8, 0#u8, 0#u8, 0#u8, 40#u8, 0#u8, 0#u8,
    0#u8, 3#u8, 0#u8, 0#u8, 0#u8, 6#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 11#u8, 0#u8, 0#u8, 0#u8, 6#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 9#u8, 0#u8, 0#u8, 0#u8, 2#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8,
    0#u8, 2#u8, 77#u8, 101#u8, 116#u8, 97#u8, 0#u8, 0#u8, 0#u8, 45#u8, 131#u8, 108#u8, 0#u8, 0#u8, 0#u8, 1#u8,
    104#u8, 2#u8, 119#u8, 16#u8, 101#u8, 110#u8, 97#u8, 98#u8, 108#u8, 101#u8, 100#u8, 95#u8, 102#u8, 101#u8,
    97#u8, 116#u8, 117#u8, 114#u8, 101#u8, 115#u8, 108#u8, 0#u8, 0#u8, 0#u8, 1#u8, 119#u8, 10#u8, 109#u8, 97#u8,
    121#u8, 98#u8, 101#u8, 95#u8, 101#u8, 120#u8, 112#u8, 114#u8, 106#u8, 106#u8, 0#u8, 0#u8, 0#u8, 76#u8,
    111#u8, 99#u8, 84#u8, 0#u8, 0#u8, 0#u8, 16#u8, 0#u8, 0#u8, 0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 4#u8, 0#u8, 0#u8,
    0#u8, 1#u8, 0#u8, 0#u8, 0#u8, 7#u8, 65#u8, 116#u8, 116#u8, 114#u8, 0#u8, 0#u8, 0#u8, 39#u8, 131#u8, 108#u8,
    0#u8, 0#u8, 0#u8, 1#u8, 104#u8, 2#u8, 119#u8, 3#u8, 118#u8, 115#u8, 110#u8, 108#u8, 0#u8, 0#u8, 0#u8, 1#u8,
    110#u8, 16#u8, 0#u8, 214#u8, 179#u8, 75#u8, 171#u8, 168#u8, 168#u8, 15#u8, 175#u8, 103#u8, 191#u8, 44#u8,
    77#u8, 19#u8, 29#u8, 204#u8, 133#u8, 106#u8, 106#u8, 0#u8, 67#u8, 73#u8, 110#u8, 102#u8, 0#u8, 0#u8, 0#u8,
    27#u8, 131#u8, 108#u8, 0#u8, 0#u8, 0#u8, 1#u8, 104#u8, 2#u8, 119#u8, 7#u8, 118#u8, 101#u8, 114#u8, 115#u8,
    105#u8, 111#u8, 110#u8, 107#u8, 0#u8, 6#u8, 49#u8, 48#u8, 46#u8, 48#u8, 46#u8, 55#u8, 106#u8, 0#u8, 68#u8,
    98#u8, 103#u8, 105#u8, 0#u8, 0#u8, 0#u8, 66#u8, 131#u8, 104#u8, 3#u8, 119#u8, 13#u8, 100#u8, 101#u8, 98#u8,
    117#u8, 103#u8, 95#u8, 105#u8, 110#u8, 102#u8, 111#u8, 95#u8, 118#u8, 49#u8, 119#u8, 17#u8, 101#u8, 114#u8,
    108#u8, 95#u8, 97#u8, 98#u8, 115#u8, 116#u8, 114#u8, 97#u8, 99#u8, 116#u8, 95#u8, 99#u8, 111#u8, 100#u8,
    101#u8, 104#u8, 2#u8, 119#u8, 4#u8, 110#u8, 111#u8, 110#u8, 101#u8, 108#u8, 0#u8, 0#u8, 0#u8, 1#u8, 119#u8,
    13#u8, 100#u8, 101#u8, 116#u8, 101#u8, 114#u8, 109#u8, 105#u8, 110#u8, 105#u8, 115#u8, 116#u8, 105#u8,
    99#u8, 106#u8, 0#u8, 0#u8, 76#u8, 105#u8, 110#u8, 101#u8, 0#u8, 0#u8, 0#u8, 23#u8, 0#u8, 0#u8, 0#u8, 0#u8,
    0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 5#u8, 0#u8, 0#u8, 0#u8, 3#u8, 0#u8, 0#u8, 0#u8, 0#u8, 97#u8,
    113#u8, 177#u8, 0#u8, 84#u8, 121#u8, 112#u8, 101#u8, 0#u8, 0#u8, 0#u8, 10#u8, 0#u8, 0#u8, 0#u8, 4#u8, 0#u8,
    0#u8, 0#u8, 1#u8, 31#u8, 255#u8, 0#u8, 0#u8] (by scalar_tac)

/-- The module the lifter gets. -/
def beamModule : BeamModule :=
    (BeamModule.mk "rt" (vec ["rt", "f", "ok", "g", "a", "module_info", "erlang", "get_module_info"]) (vec
    [(ExportEntry.mk 5#u32 1#u32 11#u32), (ExportEntry.mk 5#u32 0#u32 9#u32), (ExportEntry.mk 1#u32 1#u32
    2#u32)]) (vec [(ImportEntry.mk 6#u32 7#u32 1#u32), (ImportEntry.mk 6#u32 7#u32 2#u32)]) (vec []) (vec [])
    (vec []) (vec [(LineEntry.mk 0#u32 0#u32), (LineEntry.mk 0#u32 6#u32), (LineEntry.mk 0#u32 7#u32),
    (LineEntry.mk 0#u32 11#u32)]) (vec [0#u8, 0#u8, 0#u8, 4#u8, 0#u8, 0#u8, 0#u8, 1#u8, 31#u8, 255#u8]) (vec
    [(BeamInstr.mk 1#u16 (vec [(.Unsigned 1#u64)])), (BeamInstr.mk 153#u16 (vec [(.Unsigned 1#u64)])),
    (BeamInstr.mk 2#u16 (vec [(.Atom 0#u32), (.Atom 1#u32), (.Unsigned 1#u64)])), (BeamInstr.mk 1#u16 (vec
    [(.Unsigned 2#u64)])), (BeamInstr.mk 12#u16 (vec [(.Unsigned 1#u64), (.Unsigned 1#u64)])), (BeamInstr.mk
    104#u16 (vec [(.YReg 0#u32), (.Label 3#u32)])), (BeamInstr.mk 153#u16 (vec [(.Unsigned 2#u64)])),
    (BeamInstr.mk 4#u16 (vec [(.Unsigned 1#u64), (.Label 7#u32)])), (BeamInstr.mk 105#u16 (vec [(.YReg
    0#u32)])), (BeamInstr.mk 18#u16 (vec [(.Unsigned 1#u64)])), (BeamInstr.mk 19#u16 (vec [])), (BeamInstr.mk
    1#u16 (vec [(.Unsigned 3#u64)])), (BeamInstr.mk 106#u16 (vec [(.YReg 0#u32)])), (BeamInstr.mk 1#u16 (vec
    [(.Unsigned 4#u64)])), (BeamInstr.mk 23#u16 (vec [(.Label 5#u32), (.XReg 0#u32)])), (BeamInstr.mk 21#u16
    (vec [])), (BeamInstr.mk 18#u16 (vec [(.Unsigned 1#u64)])), (BeamInstr.mk 19#u16 (vec [])), (BeamInstr.mk
    1#u16 (vec [(.Unsigned 5#u64)])), (BeamInstr.mk 26#u16 (vec [(.Label 4#u32), (.LiteralInt 10#i64)])),
    (BeamInstr.mk 22#u16 (vec [])), (BeamInstr.mk 64#u16 (vec [(.Atom 2#u32), (.XReg 0#u32)])), (BeamInstr.mk
    18#u16 (vec [(.Unsigned 1#u64)])), (BeamInstr.mk 19#u16 (vec [])), (BeamInstr.mk 1#u16 (vec [(.Unsigned
    6#u64)])), (BeamInstr.mk 153#u16 (vec [(.Unsigned 3#u64)])), (BeamInstr.mk 2#u16 (vec [(.Atom 0#u32), (.Atom
    3#u32), (.Unsigned 1#u64)])), (BeamInstr.mk 1#u16 (vec [(.Unsigned 7#u64)])), (BeamInstr.mk 43#u16 (vec
    [(.Label 6#u32), (.XReg 0#u32), (.Atom 4#u32)])), (BeamInstr.mk 64#u16 (vec [(.Atom 2#u32), (.XReg
    0#u32)])), (BeamInstr.mk 19#u16 (vec [])), (BeamInstr.mk 1#u16 (vec [(.Unsigned 8#u64)])), (BeamInstr.mk
    153#u16 (vec [(.Unsigned 0#u64)])), (BeamInstr.mk 2#u16 (vec [(.Atom 0#u32), (.Atom 5#u32), (.Unsigned
    0#u64)])), (BeamInstr.mk 1#u16 (vec [(.Unsigned 9#u64)])), (BeamInstr.mk 64#u16 (vec [(.Atom 0#u32), (.XReg
    0#u32)])), (BeamInstr.mk 78#u16 (vec [(.Unsigned 1#u64), (.Unsigned 0#u64)])), (BeamInstr.mk 1#u16 (vec
    [(.Unsigned 10#u64)])), (BeamInstr.mk 153#u16 (vec [(.Unsigned 0#u64)])), (BeamInstr.mk 2#u16 (vec [(.Atom
    0#u32), (.Atom 5#u32), (.Unsigned 1#u64)])), (BeamInstr.mk 1#u16 (vec [(.Unsigned 11#u64)])), (BeamInstr.mk
    64#u16 (vec [(.XReg 0#u32), (.XReg 1#u32)])), (BeamInstr.mk 64#u16 (vec [(.Atom 0#u32), (.XReg 0#u32)])),
    (BeamInstr.mk 78#u16 (vec [(.Unsigned 2#u64), (.Unsigned 1#u64)])), (BeamInstr.mk 3#u16 (vec []))]) 181#u32
    12#u32 4#u32 (vec [(ExportEntry.mk 3#u32 1#u32 7#u32)]) (vec []) (vec ["rt.erl"]) (vec [131#u8, 108#u8,
    0#u8, 0#u8, 0#u8, 1#u8, 104#u8, 2#u8, 119#u8, 16#u8, 101#u8, 110#u8, 97#u8, 98#u8, 108#u8, 101#u8, 100#u8,
    95#u8, 102#u8, 101#u8, 97#u8, 116#u8, 117#u8, 114#u8, 101#u8, 115#u8, 108#u8, 0#u8, 0#u8, 0#u8, 1#u8,
    119#u8, 10#u8, 109#u8, 97#u8, 121#u8, 98#u8, 101#u8, 95#u8, 101#u8, 120#u8, 112#u8, 114#u8, 106#u8, 106#u8])
    (vec []) (vec []) none (vec []) 0#u32)

/-- What `decode_module` returns: the same but for `attr_chunk`, `cinf_chunk`. -/
def decoded : BeamModule :=
  { beamModule with
    attr_chunk :=
      (vec [131#u8, 108#u8, 0#u8, 0#u8, 0#u8, 1#u8, 104#u8, 2#u8, 119#u8, 3#u8, 118#u8, 115#u8, 110#u8, 108#u8,
      0#u8, 0#u8, 0#u8, 1#u8, 110#u8, 16#u8, 0#u8, 214#u8, 179#u8, 75#u8, 171#u8, 168#u8, 168#u8, 15#u8, 175#u8,
      103#u8, 191#u8, 44#u8, 77#u8, 19#u8, 29#u8, 204#u8, 133#u8, 106#u8, 106#u8])
    cinf_chunk :=
      (vec [131#u8, 108#u8, 0#u8, 0#u8, 0#u8, 1#u8, 104#u8, 2#u8, 119#u8, 7#u8, 118#u8, 101#u8, 114#u8, 115#u8,
      105#u8, 111#u8, 110#u8, 107#u8, 0#u8, 6#u8, 49#u8, 48#u8, 46#u8, 48#u8, 46#u8, 55#u8, 106#u8]) }

def beamProgram : BeamcCore.Lift.beam.BeamProgram := ⟨vec [beamModule]⟩

def info0 : FuncInfo :=
    (FuncInfo.mk 0#u32 0#usize 2#usize 24#usize 32#u32 1#u32)

def info1 : FuncInfo :=
    (FuncInfo.mk 0#u32 24#usize 26#usize 31#usize 33#u32 1#u32)

def info2 : FuncInfo :=
    (FuncInfo.mk 0#u32 31#usize 33#usize 37#usize 35#u32 0#u32)

def info3 : FuncInfo :=
    (FuncInfo.mk 0#u32 37#usize 39#usize 44#usize 35#u32 1#u32)

def infos : alloc.vec.Vec FuncInfo := vec [info0, info1, info2, info3]

def moduleContext : ModCtx :=
    (ModCtx.mk 31#u32 (vec [31#u32, 32#u32, 2#u32, 33#u32, 34#u32, 35#u32, 25#u32, 36#u32]) (vec []) (vec
    [none_, none_, 0#u32, none_, none_, none_, none_, 1#u32, none_, 2#u32, none_, 3#u32]) (vec [(.Bif 25#u32
    36#u32), (.Bif 25#u32 36#u32)]))

def plan : LiftPlan :=
    (LiftPlan.mk beamProgram (ProgCtx.mk (AtomTable.mk (vec ["false", "true", "ok", "error", "undefined",
    "badarg", "badarith", "badmatch", "function_clause", "case_clause", "if_clause", "undef", "badarity",
    "badfun", "badmap", "badkey", "badrecord", "system_limit", "normal", "kill", "killed", "exit", "throw",
    "nil", "dynamic_code_loading_disabled", "erlang", "!", "try_clause", "all", "error_handler",
    "undefined_function", "rt", "f", "g", "a", "module_info", "get_module_info"]) (vec [26#u32, 34#u32, 28#u32,
    5#u32, 6#u32, 12#u32, 13#u32, 15#u32, 14#u32, 7#u32, 16#u32, 9#u32, 24#u32, 25#u32, 3#u32, 29#u32, 21#u32,
    32#u32, 0#u32, 8#u32, 33#u32, 36#u32, 10#u32, 19#u32, 20#u32, 35#u32, 23#u32, 18#u32, 2#u32, 31#u32, 17#u32,
    22#u32, 1#u32, 27#u32, 11#u32, 4#u32, 30#u32]) (vec [0#u32, 1#u32, 2#u32, 3#u32, 4#u32, 5#u32, 6#u32, 7#u32,
    8#u32, 9#u32, 10#u32, 11#u32, 12#u32, 13#u32, 14#u32, 15#u32, 16#u32, 17#u32, 18#u32, 19#u32, 20#u32,
    21#u32, 22#u32, 23#u32, 24#u32, 25#u32, 26#u32, 27#u32, 28#u32, 4#u32, 29#u32, 30#u32, 31#u32, 32#u32,
    2#u32, 33#u32, 34#u32, 35#u32, 25#u32, 36#u32])) (Array.make _ [25#u32, 26#u32, 27#u32, 28#u32, 4#u32,
    29#u32, 30#u32]) infos (vec [moduleContext])) (vec []) (vec [(2130303787777#u64, 3#u32), (2130303787776#u64,
    2#u32), (2130303787009#u64, 0#u32)]) (vec [(2130303787009#u64, 0#u32), (2130303787265#u64, 1#u32),
    (2130303787776#u64, 2#u32), (2130303787777#u64, 3#u32)]) (vec []))

/-- Function 0, compacted. -/
def fn0 : SsaFunction :=
    (SsaFunction.mk 0#u32 31#u32 32#u32 1#u16 .Boxed (vec [.Term]) (vec [.Term]) (vec [(SsaBlock.mk 0#u32 (vec
    [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 1#u32 (vec [0#u32]))), (SsaBlock.mk 1#u32 (vec [1#u32]) (vec
    [(.Line 7#u32), (.CallDirect (vec [3#u32]) 1#u32 (vec [1#u32]) (some 5#u32))]) (.Return (vec [3#u32]))),
    (SsaBlock.mk 2#u32 (vec []) (vec [(.Prim (vec [4#u32, 5#u32, 6#u32]) .GetException (vec []) none)]) (.Jump
    3#u32 (vec []))), (SsaBlock.mk 3#u32 (vec []) (vec [(.RedsCheck 1#u32), (.RecvPeek 7#u32 8#u32)]) (.Branch
    8#u32 6#u32 (vec []) 4#u32 (vec []))), (SsaBlock.mk 4#u32 (vec []) (vec [(.ConstSmall 9#u32 10#i64), (.Prim
    (vec []) .CheckTimeout (vec [9#u32]) none), (.RecvWait (some 9#u32) (some 7#u32))]) (.Jump 3#u32 (vec []))),
    (SsaBlock.mk 5#u32 (vec []) (vec []) (.Jump 2#u32 (vec []))), (SsaBlock.mk 6#u32 (vec []) (vec
    [.RecvRemove]) (.Return (vec [7#u32]))), (SsaBlock.mk 7#u32 (vec []) (vec [(.Prim (vec []) .RecvTimeout (vec
    []) none), (.ConstAtom 10#u32 2#u32)]) (.Return (vec [10#u32])))]) (vec [.Term, .Term, .Term, .Term, .Term,
    .Term, .Term, .Term, .Bool, .Term, .Term]))

/-- Function 1, compacted. -/
def fn1 : SsaFunction :=
    (SsaFunction.mk 1#u32 31#u32 33#u32 1#u16 .Boxed (vec [.Term]) (vec [.Term]) (vec [(SsaBlock.mk 0#u32 (vec
    [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 2#u32 (vec [0#u32]))), (SsaBlock.mk 1#u32 (vec []) (vec [(.Line
    11#u32), (.ConstAtom 2#u32 8#u32)]) (.Raise 2#u64 2#u32)), (SsaBlock.mk 2#u32 (vec [1#u32]) (vec
    [(.ConstAtom 3#u32 34#u32), (.Prim (vec [4#u32]) (.Cmp .EqExact) (vec [1#u32, 3#u32]) none)]) (.Branch 4#u32
    3#u32 (vec []) 1#u32 (vec []))), (SsaBlock.mk 3#u32 (vec []) (vec [(.ConstAtom 5#u32 2#u32)]) (.Return (vec
    [5#u32])))]) (vec [.Term, .Term, .Term, .Term, .Bool, .Term]))

/-- Function 2, compacted. -/
def fn2 : SsaFunction :=
    (SsaFunction.mk 2#u32 31#u32 35#u32 0#u16 .Boxed (vec []) (vec [.Term]) (vec [(SsaBlock.mk 0#u32 (vec [])
    (vec [(.RedsCheck 1#u32)]) (.Jump 1#u32 (vec []))), (SsaBlock.mk 1#u32 (vec []) (vec [(.ConstAtom 1#u32
    31#u32)]) (.TailCallBif 25#u32 36#u32 (vec [1#u32])))]) (vec [.Term, .Term]))

/-- Function 3, compacted. -/
def fn3 : SsaFunction :=
    (SsaFunction.mk 3#u32 31#u32 35#u32 1#u16 .Boxed (vec [.Term]) (vec [.Term]) (vec [(SsaBlock.mk 0#u32 (vec
    [0#u32]) (vec [(.RedsCheck 1#u32)]) (.Jump 1#u32 (vec [0#u32]))), (SsaBlock.mk 1#u32 (vec [1#u32]) (vec
    [(.ConstAtom 3#u32 31#u32)]) (.TailCallBif 25#u32 36#u32 (vec [3#u32, 1#u32])))]) (vec [.Term, .Term, .Term,
    .Term]))

def core : SsaProgram :=
    (SsaProgram.mk (vec ["false", "true", "ok", "error", "undefined", "badarg", "badarith", "badmatch",
    "function_clause", "case_clause", "if_clause", "undef", "badarity", "badfun", "badmap", "badkey",
    "badrecord", "system_limit", "normal", "kill", "killed", "exit", "throw", "nil",
    "dynamic_code_loading_disabled", "erlang", "!", "try_clause", "all", "error_handler", "undefined_function",
    "rt", "f", "g", "a", "module_info", "get_module_info"]) (vec [fn0, fn1, fn2, fn3]) (vec [(31#u32, (35#u32,
    (1#u32, 3#u32))), (31#u32, (35#u32, (0#u32, 2#u32))), (31#u32, (32#u32, (1#u32, 0#u32)))]) (vec []) (vec [])
    (vec []))

/-- What the function lifter reads. -/
def input : BeamcCore.Lift.ssa.lift.LiftInput :=
  ⟨plan.ctx.atoms.names.deref, plan.ctx.extra, beamModule, moduleContext, plan.literals.deref⟩

end BeamcProofs.Top.Rt.Data
