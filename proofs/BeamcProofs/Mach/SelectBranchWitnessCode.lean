import BeamcCore.Mach.Funs

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std BeamcCore.Mach beamc_core

def vec (rows : List α) (bounded : rows.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α :=
  alloc.vec.Vec.from rows bounded

def flags : Slice Bool := Slice.from [true] (by scalar_tac)

def mergedRows : List mach.MachOp :=
  [.FrameEnter 8#u32, .MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8, .Label 0#u32,
    .CmpRI 1#u8 0#i32, .Jcc .Ne 1#u32, .Label 2#u32, .FrameExit 8#u32, .Ret,
    .Label 1#u32, .AluRR .Sub 0#u8 2#u8, .FrameExit 8#u32, .Ret]

def rawRows : List mach.MachOp :=
  [.MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8, .Label 0#u32, .CmpRI 1#u8 0#i32,
    .Jcc .Ne 1#u32, .Label 2#u32, .Ret, .Label 1#u32, .AluRR .Sub 0#u8 2#u8, .Ret]

def cleanedRows : List mach.MachOp :=
  [.MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8, .CmpRI 1#u8 0#i32, .Jcc .Ne 1#u32,
    .Ret, .Label 1#u32, .AluRR .Sub 0#u8 2#u8, .Ret]

def finalRows : List mach.MachOp :=
  [.MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8, .CmpRI 1#u8 0#i32, .Jcc .Ne 1#u32,
    .Ret, .Trap, .Label 1#u32, .AluRR .Sub 0#u8 2#u8, .Ret, .Trap]

def mergedOps := vec mergedRows (by unfold mergedRows; scalar_tac)
def raw := vec rawRows (by unfold rawRows; scalar_tac)
def clean := vec cleanedRows (by unfold cleanedRows; scalar_tac)
def tables : Slice mach.JumpTable := Slice.from [] (by scalar_tac)

end BeamcProofs.Mach.SelectRefinement.BranchWitness
