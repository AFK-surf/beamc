import BeamcCore.Mach.Funs

namespace BeamcProofs.Mach.SelectRefinement.LocalWitness

open Aeneas Aeneas.Std BeamcCore.Mach beamc_core

def vec (rows : List α) (bounded : rows.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α :=
  alloc.vec.Vec.from rows bounded

def flags : Slice Bool := Slice.from [true] (by scalar_tac)

def mergedRows : List mach.MachOp :=
  [.FrameEnter 8#u32, .Label 0#u32, .MovRI 0#u8 383#u64, .FrameExit 8#u32, .Ret]

def rawRows : List mach.MachOp :=
  [.Label 0#u32, .MovRI 0#u8 383#u64, .Ret]

def cleanedRows : List mach.MachOp :=
  [.MovRI 0#u8 383#u64, .Ret]

def mergedOps := vec mergedRows (by unfold mergedRows; scalar_tac)
def raw := vec rawRows (by unfold rawRows; scalar_tac)
def clean := vec cleanedRows (by unfold cleanedRows; scalar_tac)
def tables : Slice mach.JumpTable := Slice.from [] (by scalar_tac)

end BeamcProofs.Mach.SelectRefinement.LocalWitness
