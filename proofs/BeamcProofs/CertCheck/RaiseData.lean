import BeamcProofs.CertCheck.ArenaTab
import BeamcProofs.CertCheck.VecFold
import BeamcProofs.CertCheck.RaiseProgram

/-!
# The checker's intermediate values on `RaiseProgram` (`CUT-WITNESS`; P1)

The segments `segprod::produce` returns and the arena after each step of `check_function_cut`, as the Rust checker
printed them. They are only the statements of `RaiseEvalG.lean` and `RaiseEvalF.lean`, which evaluate the extracted
checker to them: a wrong value here fails there.
-/

namespace BeamcProofs.CertCheck.RaiseProgram

open Aeneas Aeneas.Std Result BeamcCore.CertCheck beamc_core
open scoped BeamcProofs.CertCheck.Eval BeamcProofs.CertCheck.ArenaTab BeamcProofs.CertCheck.VecFold
open BeamcProofs.CertCheck.Witness (vec none32 step)
open BeamcProofs.CertCheck.ArenaTab (tabOf)

set_option maxRecDepth 131072
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

def sigs : Slice (Std.U32 × Std.U32) := Slice.from [(1#u32, 1#u32), (1#u32, 1#u32)] (by scalar_tac)
def atoms : Slice String := alloc.vec.Vec.deref atomTable
def vals : Slice BeamcCore.Opt.witness.ValFact := Slice.from [.Any, .Any, .Any, .Any, .Any] (by scalar_tac)
def bifs : Slice (Std.U32 × Std.U32 × Std.Usize) := Slice.from [] (by scalar_tac)

def ar0 : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := alloc.vec.Vec.new _
  table := tabOf []
  fresh := 0#u32
  overflow := false

/-- `cut_abi` for one parameter, a frame of 8 bytes and no saved register. -/
def abi : certcheck_mach.path_check.Abi where
  arg_locs := vec [.Reg 7#u32]
  names := atomTable
  heap_reg := 13#u32
  stack_lo := 40#i64
  stack_hi := 8#i64
  csr_slots := vec []
  reg_roles := BeamcProofs.CertCheck.Witness.abi.reg_roles
  lit_tuples := vec []

/-- `g`'s segment from the entry. -/
def gSeg0 : opt_verify.seg.Segment where
  steps := vec [
    step .Float (vec [{ loc := .Flags, val := none32 }, { loc := .Mem 2#u32 8#u8, val := none32 }]) 1#u32,
    step .Float (vec [{ loc := .Reg 0#u32, val := 3#u32 }]) 2#u32,
    step .Float (vec [{ loc := .Reg 14#u32, val := 7#u32 }, { loc := .Flags, val := 8#u32 }]) 3#u32,
    step .Float (vec [
      { loc := .Reg 1#u32, val := none32 }, { loc := .Reg 2#u32, val := none32 },
      { loc := .Reg 6#u32, val := none32 }, { loc := .Reg 7#u32, val := none32 },
      { loc := .Reg 8#u32, val := none32 }, { loc := .Reg 9#u32, val := none32 },
      { loc := .Reg 10#u32, val := none32 }, { loc := .Reg 11#u32, val := none32 },
      { loc := .Reg 32#u32, val := none32 }, { loc := .Reg 33#u32, val := none32 },
      { loc := .Reg 34#u32, val := none32 }, { loc := .Reg 35#u32, val := none32 },
      { loc := .Reg 36#u32, val := none32 }, { loc := .Reg 37#u32, val := none32 },
      { loc := .Reg 38#u32, val := none32 }, { loc := .Reg 39#u32, val := none32 },
      { loc := .Reg 40#u32, val := none32 }, { loc := .Reg 41#u32, val := none32 },
      { loc := .Reg 42#u32, val := none32 }, { loc := .Reg 43#u32, val := none32 },
      { loc := .Reg 44#u32, val := none32 }, { loc := .Reg 45#u32, val := none32 },
      { loc := .Reg 46#u32, val := none32 }, { loc := .Reg 47#u32, val := none32 },
      { loc := .Flags, val := none32 }]) 4#u32,
    step (.Gc 0#u32 (vec [.Reg 0#u32]) (vec []) 0#u32) (vec []) 5#u32,
    step .Float (vec [{ loc := .Flags, val := 11#u32 }]) 6#u32,
    step (.Branch 13#u32 7#u32 8#u32) (vec []) none32,
    step .End (vec []) none32,
    step .Float (vec [{ loc := .Flags, val := none32 }]) 9#u32,
    step .End (vec []) none32]
  ends := vec [(7#u32, .Edge 1#u32 (vec [])), (9#u32, .Return (vec [9#u32]))]

/-- `g`'s segment from the `function_clause` arm: it ends in the raise. -/
def gSeg1 : opt_verify.seg.Segment where
  steps := vec [
    step .Float (vec [{ loc := .Reg 0#u32, val := 14#u32 }]) 1#u32,
    step .Float (vec [{ loc := .Reg 2#u32, val := 9#u32 }]) 2#u32,
    step .Float (vec [{ loc := .Reg 7#u32, val := 15#u32 }]) 3#u32,
    step .Float (vec [{ loc := .Reg 6#u32, val := 16#u32 }]) 4#u32,
    step .End (vec []) none32]
  ends := vec [(4#u32, .Raise 17#u32 18#u32)]

/-- `f`'s segment. -/
def fSeg0 : opt_verify.seg.Segment where
  steps := vec [
    step .Float (vec [{ loc := .Reg 10#u32, val := 2#u32 }]) 1#u32,
    step .Float (vec [{ loc := .Reg 11#u32, val := 6#u32 }]) 2#u32,
    step .Float (vec [{ loc := .Flags, val := 9#u32 }]) 3#u32,
    step .Float (vec [
      { loc := .Reg 0#u32, val := none32 }, { loc := .Reg 10#u32, val := none32 },
      { loc := .Reg 11#u32, val := none32 }, { loc := .Reg 32#u32, val := none32 },
      { loc := .Reg 33#u32, val := none32 }, { loc := .Reg 34#u32, val := none32 },
      { loc := .Reg 35#u32, val := none32 }, { loc := .Reg 36#u32, val := none32 },
      { loc := .Reg 37#u32, val := none32 }, { loc := .Reg 38#u32, val := none32 },
      { loc := .Reg 39#u32, val := none32 }, { loc := .Reg 40#u32, val := none32 },
      { loc := .Reg 41#u32, val := none32 }, { loc := .Reg 42#u32, val := none32 },
      { loc := .Reg 43#u32, val := none32 }, { loc := .Reg 44#u32, val := none32 },
      { loc := .Reg 45#u32, val := none32 }, { loc := .Reg 46#u32, val := none32 },
      { loc := .Reg 47#u32, val := none32 }, { loc := .Flags, val := none32 }]) 4#u32,
    step (.Gc none32 (vec [.Reg 7#u32, .Reg 6#u32, .Reg 2#u32, .Reg 1#u32, .Reg 8#u32, .Reg 9#u32]) (vec []) 0#u32) (vec []) 5#u32,
    step .Float (vec [{ loc := .Flags, val := none32 }, { loc := .Mem 11#u32 8#u8, val := none32 }]) 6#u32,
    step .Float (vec [{ loc := .Reg 0#u32, val := 12#u32 }]) 7#u32,
    step .Float (vec [{ loc := .Reg 14#u32, val := 16#u32 }, { loc := .Flags, val := 17#u32 }]) 8#u32,
    step .Float (vec [
      { loc := .Reg 1#u32, val := none32 }, { loc := .Reg 2#u32, val := none32 },
      { loc := .Reg 6#u32, val := none32 }, { loc := .Reg 7#u32, val := none32 },
      { loc := .Reg 8#u32, val := none32 }, { loc := .Reg 9#u32, val := none32 },
      { loc := .Reg 10#u32, val := none32 }, { loc := .Reg 11#u32, val := none32 },
      { loc := .Reg 32#u32, val := none32 }, { loc := .Reg 33#u32, val := none32 },
      { loc := .Reg 34#u32, val := none32 }, { loc := .Reg 35#u32, val := none32 },
      { loc := .Reg 36#u32, val := none32 }, { loc := .Reg 37#u32, val := none32 },
      { loc := .Reg 38#u32, val := none32 }, { loc := .Reg 39#u32, val := none32 },
      { loc := .Reg 40#u32, val := none32 }, { loc := .Reg 41#u32, val := none32 },
      { loc := .Reg 42#u32, val := none32 }, { loc := .Reg 43#u32, val := none32 },
      { loc := .Reg 44#u32, val := none32 }, { loc := .Reg 45#u32, val := none32 },
      { loc := .Reg 46#u32, val := none32 }, { loc := .Reg 47#u32, val := none32 },
      { loc := .Flags, val := none32 }]) 9#u32,
    step (.Gc 0#u32 (vec [.Reg 0#u32]) (vec []) 0#u32) (vec []) 10#u32,
    step .Float (vec [{ loc := .Reg 7#u32, val := 18#u32 }]) 11#u32,
    step (.Barrier 1#u32 (vec [0#u64]) (vec [12#u32]) (vec [])) (vec [
      { loc := .Reg 0#u32, val := 19#u32 }, { loc := .Reg 1#u32, val := none32 },
      { loc := .Reg 2#u32, val := none32 }, { loc := .Reg 6#u32, val := none32 },
      { loc := .Reg 7#u32, val := none32 }, { loc := .Reg 8#u32, val := none32 },
      { loc := .Reg 9#u32, val := none32 }, { loc := .Reg 10#u32, val := none32 },
      { loc := .Reg 11#u32, val := none32 }, { loc := .Reg 32#u32, val := none32 },
      { loc := .Reg 33#u32, val := none32 }, { loc := .Reg 34#u32, val := none32 },
      { loc := .Reg 35#u32, val := none32 }, { loc := .Reg 36#u32, val := none32 },
      { loc := .Reg 37#u32, val := none32 }, { loc := .Reg 38#u32, val := none32 },
      { loc := .Reg 39#u32, val := none32 }, { loc := .Reg 40#u32, val := none32 },
      { loc := .Reg 41#u32, val := none32 }, { loc := .Reg 42#u32, val := none32 },
      { loc := .Reg 43#u32, val := none32 }, { loc := .Reg 44#u32, val := none32 },
      { loc := .Reg 45#u32, val := none32 }, { loc := .Reg 46#u32, val := none32 },
      { loc := .Reg 47#u32, val := none32 }, { loc := .Reg 13#u32, val := none32 },
      { loc := .Reg 14#u32, val := none32 }, { loc := .Flags, val := none32 }]) 12#u32,
    step .Float (vec [{ loc := .Flags, val := 21#u32 }]) 13#u32,
    step .Float (vec [{ loc := .Reg 0#u32, val := 22#u32 }]) 14#u32,
    step .Float (vec [{ loc := .Flags, val := none32 }]) 15#u32,
    step .End (vec []) none32]
  ends := vec [(15#u32, .Return (vec [18#u32]))]

def gSegs : Slice opt_verify.seg.Segment := Slice.from [gSeg0, gSeg1] (by scalar_tac)
def fSegs : Slice opt_verify.seg.Segment := Slice.from [fSeg0] (by scalar_tac)

/-- `g`'s arena after `produce`. -/
def gAr0 : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec [
    .SpEntry, .Imm 18446744073709551608#u64, .Add 0#u32 1#u32, .Opaque 509607943#u32 none32 none32,
    .Opaque 509607950#u32 none32 none32, .Imm 1#u64, .Imm 18446744073709551615#u64, .Add 4#u32 6#u32,
    .Sub 4#u32 5#u32, .Opaque 509607936#u32 none32 none32, .Imm 2123#u64, .Sub 9#u32 10#u32,
    .Opaque 61863#u32 none32 none32, .SetCC 1#u8 12#u32 12#u32, .Imm 523#u64, .Ctx, .Imm 2#u64,
    .Opaque 509607942#u32 none32 none32, .Opaque 509607938#u32 none32 none32] (by simp only [List.length_cons, List.length_nil]; scalar_tac)
  table := tabOf [
    (710, 18#u32), (531, 17#u32), (0, 16#u32), (5, 15#u32), (861, 14#u32), (456, 13#u32), (915, 12#u32),
    (37, 11#u32), (960, 10#u32), (740, 9#u32), (180, 8#u32), (272, 7#u32), (201, 6#u32), (822, 5#u32),
    (382, 4#u32), (955, 3#u32), (387, 2#u32), (402, 1#u32), (4, 0#u32)]
  fresh := 0#u32
  overflow := false

/-- `g`'s arena after path 0. -/
def gAr1 : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec [
    .SpEntry, .Imm 18446744073709551608#u64, .Add 0#u32 1#u32, .Opaque 509607943#u32 none32 none32,
    .Opaque 509607950#u32 none32 none32, .Imm 1#u64, .Imm 18446744073709551615#u64, .Add 4#u32 6#u32,
    .Sub 4#u32 5#u32, .Opaque 509607936#u32 none32 none32, .Imm 2123#u64, .Sub 9#u32 10#u32,
    .Opaque 61863#u32 none32 none32, .SetCC 1#u8 12#u32 12#u32, .Imm 523#u64, .Ctx, .Imm 2#u64,
    .Opaque 509607942#u32 none32 none32, .Opaque 509607938#u32 none32 none32, .Val 0#u32, .Csr 3#u8, .Csr 5#u8,
    .Csr 12#u8, .Fresh 1#u32, .Fresh 2#u32, .Fresh 3#u32, .Fresh 4#u32, .Add 26#u32 6#u32, .Sub 26#u32 5#u32,
    .Fresh 5#u32, .Fresh 6#u32, .Fresh 7#u32, .Fresh 8#u32, .Fresh 9#u32, .Fresh 10#u32, .Fresh 11#u32,
    .Fresh 12#u32, .Fresh 13#u32, .Fresh 14#u32, .Fresh 15#u32, .Fresh 16#u32, .Fresh 17#u32, .Fresh 18#u32,
    .Fresh 19#u32, .Fresh 20#u32, .Fresh 21#u32, .Fresh 22#u32, .Fresh 23#u32, .Fresh 24#u32, .Fresh 25#u32,
    .Fresh 26#u32, .Fresh 27#u32, .Fresh 28#u32, .Fresh 29#u32, .Fresh 30#u32, .Fresh 31#u32, .Fresh 32#u32,
    .Fresh 33#u32, .Fresh 34#u32, .Fresh 35#u32, .Fresh 36#u32, .Fresh 37#u32, .Fresh 38#u32, .Fresh 39#u32,
    .Fresh 40#u32, .Fresh 41#u32, .Fresh 42#u32, .Fresh 43#u32, .Fresh 44#u32, .Fresh 45#u32, .Fresh 46#u32,
    .Fresh 47#u32, .Fresh 48#u32, .Fresh 49#u32, .Fresh 50#u32, .Fresh 51#u32, .Fresh 52#u32, .Fresh 53#u32,
    .Fresh 54#u32, .Fresh 55#u32, .Sub 19#u32 10#u32, .SetCC 1#u8 19#u32 10#u32, .AtomC 33#u32,
    .Op 200#u16 19#u32 82#u32, .SetCC 0#u8 19#u32 10#u32] (by simp only [List.length_cons, List.length_nil]; scalar_tac)
  table := tabOf [
    (399, 84#u32), (685, 83#u32), (269, 82#u32), (698, 81#u32), (961, 80#u32), (645, 28#u32), (862, 27#u32),
    (352, 22#u32), (823, 21#u32), (688, 20#u32), (956, 19#u32), (710, 18#u32), (531, 17#u32), (0, 16#u32),
    (5, 15#u32), (861, 14#u32), (456, 13#u32), (915, 12#u32), (37, 11#u32), (960, 10#u32), (740, 9#u32),
    (180, 8#u32), (272, 7#u32), (201, 6#u32), (822, 5#u32), (382, 4#u32), (955, 3#u32), (387, 2#u32),
    (402, 1#u32), (4, 0#u32)]
  fresh := 55#u32
  overflow := false

/-- `g`'s arena after path 1. -/
def gAr2 : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec [
    .SpEntry, .Imm 18446744073709551608#u64, .Add 0#u32 1#u32, .Opaque 509607943#u32 none32 none32,
    .Opaque 509607950#u32 none32 none32, .Imm 1#u64, .Imm 18446744073709551615#u64, .Add 4#u32 6#u32,
    .Sub 4#u32 5#u32, .Opaque 509607936#u32 none32 none32, .Imm 2123#u64, .Sub 9#u32 10#u32,
    .Opaque 61863#u32 none32 none32, .SetCC 1#u8 12#u32 12#u32, .Imm 523#u64, .Ctx, .Imm 2#u64,
    .Opaque 509607942#u32 none32 none32, .Opaque 509607938#u32 none32 none32, .Val 0#u32, .Csr 3#u8, .Csr 5#u8,
    .Csr 12#u8, .Fresh 1#u32, .Fresh 2#u32, .Fresh 3#u32, .Fresh 4#u32, .Add 26#u32 6#u32, .Sub 26#u32 5#u32,
    .Fresh 5#u32, .Fresh 6#u32, .Fresh 7#u32, .Fresh 8#u32, .Fresh 9#u32, .Fresh 10#u32, .Fresh 11#u32,
    .Fresh 12#u32, .Fresh 13#u32, .Fresh 14#u32, .Fresh 15#u32, .Fresh 16#u32, .Fresh 17#u32, .Fresh 18#u32,
    .Fresh 19#u32, .Fresh 20#u32, .Fresh 21#u32, .Fresh 22#u32, .Fresh 23#u32, .Fresh 24#u32, .Fresh 25#u32,
    .Fresh 26#u32, .Fresh 27#u32, .Fresh 28#u32, .Fresh 29#u32, .Fresh 30#u32, .Fresh 31#u32, .Fresh 32#u32,
    .Fresh 33#u32, .Fresh 34#u32, .Fresh 35#u32, .Fresh 36#u32, .Fresh 37#u32, .Fresh 38#u32, .Fresh 39#u32,
    .Fresh 40#u32, .Fresh 41#u32, .Fresh 42#u32, .Fresh 43#u32, .Fresh 44#u32, .Fresh 45#u32, .Fresh 46#u32,
    .Fresh 47#u32, .Fresh 48#u32, .Fresh 49#u32, .Fresh 50#u32, .Fresh 51#u32, .Fresh 52#u32, .Fresh 53#u32,
    .Fresh 54#u32, .Fresh 55#u32, .Sub 19#u32 10#u32, .SetCC 1#u8 19#u32 10#u32, .AtomC 33#u32,
    .Op 200#u16 19#u32 82#u32, .SetCC 0#u8 19#u32 10#u32, .Fresh 56#u32, .Fresh 57#u32, .Fresh 58#u32,
    .Fresh 59#u32, .Add 88#u32 6#u32, .Sub 88#u32 5#u32, .Fresh 60#u32, .Fresh 61#u32, .Fresh 62#u32,
    .Fresh 63#u32, .Fresh 64#u32, .Fresh 65#u32, .Fresh 66#u32, .Fresh 67#u32, .Fresh 68#u32, .Fresh 69#u32,
    .Fresh 70#u32, .Fresh 71#u32, .Fresh 72#u32, .Fresh 73#u32, .Fresh 74#u32, .Fresh 75#u32, .Fresh 76#u32,
    .Fresh 77#u32, .Fresh 78#u32, .Fresh 79#u32, .Fresh 80#u32, .Fresh 81#u32, .Fresh 82#u32, .Fresh 83#u32,
    .Fresh 84#u32, .Fresh 85#u32, .Fresh 86#u32, .Fresh 87#u32, .Fresh 88#u32, .Fresh 89#u32, .Fresh 90#u32,
    .Fresh 91#u32, .Fresh 92#u32, .Fresh 93#u32, .Fresh 94#u32, .Fresh 95#u32, .Fresh 96#u32, .Fresh 97#u32,
    .Fresh 98#u32, .Fresh 99#u32, .Fresh 100#u32, .Fresh 101#u32, .Fresh 102#u32, .Fresh 103#u32,
    .Fresh 104#u32, .Fresh 105#u32, .Fresh 106#u32, .Fresh 107#u32, .Fresh 108#u32, .Fresh 109#u32,
    .Fresh 110#u32, .Fresh 111#u32] (by simp only [List.length_cons, List.length_nil]; scalar_tac)
  table := tabOf [
    (971, 90#u32), (258, 89#u32), (399, 84#u32), (685, 83#u32), (269, 82#u32), (698, 81#u32), (961, 80#u32),
    (645, 28#u32), (862, 27#u32), (352, 22#u32), (823, 21#u32), (688, 20#u32), (956, 19#u32), (710, 18#u32),
    (531, 17#u32), (0, 16#u32), (5, 15#u32), (861, 14#u32), (456, 13#u32), (915, 12#u32), (37, 11#u32),
    (960, 10#u32), (740, 9#u32), (180, 8#u32), (272, 7#u32), (201, 6#u32), (822, 5#u32), (382, 4#u32),
    (955, 3#u32), (387, 2#u32), (402, 1#u32), (4, 0#u32)]
  fresh := 111#u32
  overflow := false

/-- `g`'s arena after path 2. -/
def gAr3 : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec [
    .SpEntry, .Imm 18446744073709551608#u64, .Add 0#u32 1#u32, .Opaque 509607943#u32 none32 none32,
    .Opaque 509607950#u32 none32 none32, .Imm 1#u64, .Imm 18446744073709551615#u64, .Add 4#u32 6#u32,
    .Sub 4#u32 5#u32, .Opaque 509607936#u32 none32 none32, .Imm 2123#u64, .Sub 9#u32 10#u32,
    .Opaque 61863#u32 none32 none32, .SetCC 1#u8 12#u32 12#u32, .Imm 523#u64, .Ctx, .Imm 2#u64,
    .Opaque 509607942#u32 none32 none32, .Opaque 509607938#u32 none32 none32, .Val 0#u32, .Csr 3#u8, .Csr 5#u8,
    .Csr 12#u8, .Fresh 1#u32, .Fresh 2#u32, .Fresh 3#u32, .Fresh 4#u32, .Add 26#u32 6#u32, .Sub 26#u32 5#u32,
    .Fresh 5#u32, .Fresh 6#u32, .Fresh 7#u32, .Fresh 8#u32, .Fresh 9#u32, .Fresh 10#u32, .Fresh 11#u32,
    .Fresh 12#u32, .Fresh 13#u32, .Fresh 14#u32, .Fresh 15#u32, .Fresh 16#u32, .Fresh 17#u32, .Fresh 18#u32,
    .Fresh 19#u32, .Fresh 20#u32, .Fresh 21#u32, .Fresh 22#u32, .Fresh 23#u32, .Fresh 24#u32, .Fresh 25#u32,
    .Fresh 26#u32, .Fresh 27#u32, .Fresh 28#u32, .Fresh 29#u32, .Fresh 30#u32, .Fresh 31#u32, .Fresh 32#u32,
    .Fresh 33#u32, .Fresh 34#u32, .Fresh 35#u32, .Fresh 36#u32, .Fresh 37#u32, .Fresh 38#u32, .Fresh 39#u32,
    .Fresh 40#u32, .Fresh 41#u32, .Fresh 42#u32, .Fresh 43#u32, .Fresh 44#u32, .Fresh 45#u32, .Fresh 46#u32,
    .Fresh 47#u32, .Fresh 48#u32, .Fresh 49#u32, .Fresh 50#u32, .Fresh 51#u32, .Fresh 52#u32, .Fresh 53#u32,
    .Fresh 54#u32, .Fresh 55#u32, .Sub 19#u32 10#u32, .SetCC 1#u8 19#u32 10#u32, .AtomC 33#u32,
    .Op 200#u16 19#u32 82#u32, .SetCC 0#u8 19#u32 10#u32, .Fresh 56#u32, .Fresh 57#u32, .Fresh 58#u32,
    .Fresh 59#u32, .Add 88#u32 6#u32, .Sub 88#u32 5#u32, .Fresh 60#u32, .Fresh 61#u32, .Fresh 62#u32,
    .Fresh 63#u32, .Fresh 64#u32, .Fresh 65#u32, .Fresh 66#u32, .Fresh 67#u32, .Fresh 68#u32, .Fresh 69#u32,
    .Fresh 70#u32, .Fresh 71#u32, .Fresh 72#u32, .Fresh 73#u32, .Fresh 74#u32, .Fresh 75#u32, .Fresh 76#u32,
    .Fresh 77#u32, .Fresh 78#u32, .Fresh 79#u32, .Fresh 80#u32, .Fresh 81#u32, .Fresh 82#u32, .Fresh 83#u32,
    .Fresh 84#u32, .Fresh 85#u32, .Fresh 86#u32, .Fresh 87#u32, .Fresh 88#u32, .Fresh 89#u32, .Fresh 90#u32,
    .Fresh 91#u32, .Fresh 92#u32, .Fresh 93#u32, .Fresh 94#u32, .Fresh 95#u32, .Fresh 96#u32, .Fresh 97#u32,
    .Fresh 98#u32, .Fresh 99#u32, .Fresh 100#u32, .Fresh 101#u32, .Fresh 102#u32, .Fresh 103#u32,
    .Fresh 104#u32, .Fresh 105#u32, .Fresh 106#u32, .Fresh 107#u32, .Fresh 108#u32, .Fresh 109#u32,
    .Fresh 110#u32, .Fresh 111#u32, .Fresh 112#u32, .AtomC 8#u32] (by simp only [List.length_cons, List.length_nil]; scalar_tac)
  table := tabOf [
    (973, 144#u32), (971, 90#u32), (258, 89#u32), (399, 84#u32), (685, 83#u32), (269, 82#u32), (698, 81#u32),
    (961, 80#u32), (645, 28#u32), (862, 27#u32), (352, 22#u32), (823, 21#u32), (688, 20#u32), (956, 19#u32),
    (710, 18#u32), (531, 17#u32), (0, 16#u32), (5, 15#u32), (861, 14#u32), (456, 13#u32), (915, 12#u32),
    (37, 11#u32), (960, 10#u32), (740, 9#u32), (180, 8#u32), (272, 7#u32), (201, 6#u32), (822, 5#u32),
    (382, 4#u32), (955, 3#u32), (387, 2#u32), (402, 1#u32), (4, 0#u32)]
  fresh := 112#u32
  overflow := false

/-- `f`'s arena after `produce`. -/
def fAr0 : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec [
    .SpEntry, .Imm 18446744073709551576#u64, .Add 0#u32 1#u32, .Ctx, .Imm 16#u64, .Add 3#u32 4#u32,
    .Opaque 506462216#u32 5#u32 none32, .Opaque 509607946#u32 none32 none32,
    .Opaque 509607947#u32 none32 none32, .Sub 7#u32 8#u32,
    .Imm 18446744073709551608#u64, .Add 0#u32 10#u32,
    .Opaque 509607943#u32 none32 none32, .Opaque 509607950#u32 none32 none32, .Imm 1#u64,
    .Imm 18446744073709551615#u64, .Add 13#u32 15#u32, .Sub 13#u32 14#u32, .Opaque 509607936#u32 none32 none32,
    .Imm 0#u64, .Imm 19#u64, .Sub 18#u32 20#u32, .Imm 139#u64] (by simp only [List.length_cons, List.length_nil]; scalar_tac)
  table := tabOf [
    (18, 22#u32), (773, 21#u32), (906, 20#u32), (889, 19#u32), (740, 18#u32), (392, 17#u32), (1014, 16#u32),
    (201, 15#u32), (822, 14#u32), (382, 13#u32), (955, 12#u32), (941, 11#u32), (402, 10#u32), (356, 9#u32),
    (928, 8#u32), (495, 7#u32), (967, 6#u32), (206, 5#u32), (839, 4#u32), (5, 3#u32), (387, 2#u32),
    (503, 1#u32), (4, 0#u32)]
  fresh := 0#u32
  overflow := false

/-- `f`'s arena after path 0. -/
def fAr1 : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec [
    .SpEntry, .Imm 18446744073709551576#u64, .Add 0#u32 1#u32, .Ctx, .Imm 16#u64, .Add 3#u32 4#u32,
    .Opaque 506462216#u32 5#u32 none32, .Opaque 509607946#u32 none32 none32,
    .Opaque 509607947#u32 none32 none32, .Sub 7#u32 8#u32, .Imm 18446744073709551608#u64, .Add 0#u32 10#u32,
    .Opaque 509607943#u32 none32 none32, .Opaque 509607950#u32 none32 none32, .Imm 1#u64,
    .Imm 18446744073709551615#u64, .Add 13#u32 15#u32, .Sub 13#u32 14#u32,
    .Opaque 509607936#u32 none32 none32, .Imm 0#u64, .Imm 19#u64, .Sub 18#u32 20#u32, .Imm 139#u64,
    .Val 0#u32, .Csr 3#u8, .Csr 5#u8, .Csr 12#u8, .Fresh 1#u32, .Val 3#u32, .Load 5#u32 0#u32,
    .Sub 2#u32 29#u32, .Fresh 2#u32, .Fresh 3#u32, .Fresh 4#u32, .Fresh 5#u32, .Fresh 6#u32, .Fresh 7#u32,
    .Fresh 8#u32, .Fresh 9#u32, .Fresh 10#u32, .Fresh 11#u32, .Fresh 12#u32, .Fresh 13#u32, .Fresh 14#u32,
    .Fresh 15#u32, .Fresh 16#u32, .Fresh 17#u32, .Fresh 18#u32, .Fresh 19#u32, .Fresh 20#u32, .Fresh 21#u32,
    .Fresh 22#u32, .Fresh 23#u32, .Fresh 24#u32, .Fresh 25#u32, .Fresh 26#u32, .Fresh 27#u32, .Fresh 28#u32,
    .Fresh 29#u32, .Fresh 30#u32, .Fresh 31#u32, .Fresh 32#u32, .Fresh 33#u32, .Fresh 34#u32, .Fresh 35#u32,
    .Fresh 36#u32, .Fresh 37#u32, .Fresh 38#u32, .Fresh 39#u32, .Fresh 40#u32, .Fresh 41#u32, .Fresh 42#u32,
    .Fresh 43#u32, .Fresh 44#u32, .Add 73#u32 15#u32, .Sub 73#u32 14#u32, .Fresh 45#u32, .Fresh 46#u32,
    .Fresh 47#u32, .Fresh 48#u32, .Fresh 49#u32, .Fresh 50#u32, .Fresh 51#u32, .Fresh 52#u32, .Fresh 53#u32,
    .Fresh 54#u32, .Fresh 55#u32, .Fresh 56#u32, .Fresh 57#u32, .Fresh 58#u32, .Fresh 59#u32, .Fresh 60#u32,
    .Fresh 61#u32, .Fresh 62#u32, .Fresh 63#u32, .Fresh 64#u32, .Fresh 65#u32, .Fresh 66#u32, .Fresh 67#u32,
    .Fresh 68#u32, .Fresh 69#u32, .Fresh 70#u32, .Fresh 71#u32, .Fresh 72#u32, .Fresh 73#u32, .Fresh 74#u32,
    .Fresh 75#u32, .Fresh 76#u32, .Fresh 77#u32, .Fresh 78#u32, .Fresh 79#u32, .Fresh 80#u32, .Fresh 81#u32,
    .Fresh 82#u32, .Fresh 83#u32, .Fresh 84#u32, .Fresh 85#u32, .Fresh 86#u32, .Fresh 87#u32, .Fresh 88#u32,
    .Fresh 89#u32, .Fresh 90#u32, .Fresh 91#u32, .Fresh 92#u32, .Fresh 93#u32, .Fresh 94#u32, .Fresh 95#u32,
    .Fresh 96#u32, .Fresh 97#u32, .Fresh 98#u32, .Fresh 99#u32, .Fresh 100#u32, .Fresh 101#u32,
    .Fresh 102#u32, .Fresh 103#u32, .Fresh 104#u32, .Fresh 105#u32, .Fresh 106#u32, .Fresh 107#u32,
    .Fresh 108#u32, .Fresh 109#u32, .Fresh 110#u32, .Fresh 111#u32, .Fresh 112#u32, .Fresh 113#u32,
    .Fresh 114#u32, .Fresh 115#u32, .Fresh 116#u32, .Fresh 117#u32, .Fresh 118#u32, .Fresh 119#u32,
    .Fresh 120#u32, .Fresh 121#u32, .Fresh 122#u32, .Fresh 123#u32, .Fresh 124#u32, .Fresh 125#u32,
    .Fresh 126#u32, .Fresh 127#u32, .Fresh 128#u32, .Fresh 129#u32, .Fresh 130#u32, .Fresh 131#u32,
    .Fresh 132#u32, .Fresh 133#u32, .Fresh 134#u32, .Fresh 135#u32, .Fresh 136#u32, .Fresh 137#u32,
    .Fresh 138#u32, .Fresh 139#u32, .Fresh 140#u32, .Fresh 141#u32, .Fresh 142#u32, .Fresh 143#u32,
    .Fresh 144#u32, .Fresh 145#u32, .Fresh 146#u32, .Fresh 147#u32, .Fresh 148#u32, .Fresh 149#u32,
    .Sub 28#u32 20#u32, .Fresh 150#u32, .AtomC 2#u32] (by simp only [List.length_cons, List.length_nil]; scalar_tac)
  table := tabOf [
    (302, 183#u32), (996, 181#u32), (284, 75#u32), (83, 74#u32), (804, 30#u32), (992, 29#u32), (890, 28#u32),
    (352, 26#u32), (823, 25#u32), (688, 24#u32), (956, 23#u32), (18, 22#u32), (773, 21#u32), (906, 20#u32),
    (889, 19#u32), (740, 18#u32), (392, 17#u32), (1014, 16#u32), (201, 15#u32), (822, 14#u32), (382, 13#u32),
    (955, 12#u32), (941, 11#u32), (402, 10#u32), (356, 9#u32), (928, 8#u32), (495, 7#u32), (967, 6#u32),
    (206, 5#u32), (839, 4#u32), (5, 3#u32), (387, 2#u32), (503, 1#u32), (4, 0#u32)]
  fresh := 150#u32
  overflow := false

/-! ## One evaluated call inside its continuations -/

theorem inBind {α β : Type} {x y : Result α} {k : α → Result β} (h : x = y) :
    Aeneas.Std.bind x k = Aeneas.Std.bind y k := h ▸ rfl

/-- A new key bitmap, its first five words apart (`Witness.bitmap_new` has one): the program's keys are below 320. -/
theorem bitmap_new5 (n : Std.Usize) (hn : 5 ≤ n.val) :
    ∃ (rest : List Std.U64) (p : (0#u64 :: 0#u64 :: 0#u64 :: 0#u64 :: 0#u64 :: rest).length ≤ Usize.max),
      alloc.vec.Vec.resize core.clone.CloneU64 (alloc.vec.Vec.new Std.U64) n 0#u64
        = ok (alloc.vec.Vec.from (0#u64 :: 0#u64 :: 0#u64 :: 0#u64 :: 0#u64 :: rest) p) := by
  obtain ⟨m, hm⟩ : ∃ m, n.val = m + 5 := ⟨n.val - 5, by omega⟩
  refine ⟨List.replicate m 0#u64, by
    simp only [List.length_cons, List.length_replicate]; scalar_tac, ?_⟩
  have hlen : (alloc.vec.Vec.new Std.U64).length = 0 := rfl
  have hval : (alloc.vec.Vec.new Std.U64).val = [] := rfl
  have hcl : core.clone.CloneU64.clone 0#u64 = ok 0#u64 := rfl
  unfold alloc.vec.Vec.resize
  simp only [hlen, Nat.not_lt_zero, ↓reduceIte, hcl, Bind.bind, bind_ok]
  apply congrArg ok
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.from_val, hval, hm]
  change ([] : List Std.U64).resize (m + 5) 0#u64 =
    0#u64 :: 0#u64 :: 0#u64 :: 0#u64 :: 0#u64 :: List.replicate m 0#u64
  simp [List.resize, List.replicate_succ]

/-- Rewrites the call that the left side runs next with `h`. It goes down the first arguments of the binds only: `rw`
walks the continuations too, and they share so much that the walk does not end. -/
macro "step_by " h:term : tactic =>
  `(tactic| (apply Eq.trans; · repeat (first | with_reducible exact $h | apply inBind)))

end BeamcProofs.CertCheck.RaiseProgram
