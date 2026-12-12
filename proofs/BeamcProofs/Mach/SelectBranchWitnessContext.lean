import BeamcProofs.Mach.SelectBranchWitnessPlan

namespace BeamcProofs.Mach.SelectRefinement.BranchWitness

open Aeneas Aeneas.Std BeamcCore.Mach BeamcCore.Opt beamc_core

def offsets : Slice U32 := Slice.from [0#u32, 0#u32, 0#u32, 0#u32] (by scalar_tac)

def phantoms : alloc.vec.Vec Bool := vec [false, false, false, false]

def initial : mach.Sel :=
  { prog := subtractProgram, f := subtractFunc, ri := mach.X86_REGS,
    nothrow := flags, target := .LinuxX86_64, locs := subtractLocs, plan
    use_counts := vec [], ops := vec [], cold := vec [], in_cold := false
    next_label := 3#u32, frame := 8#u32, stack_base := 0#u32, stack_cursor := 0#u32
    propagate := 0#u32, propagate_used := false, sp_next := 0#u32
    skipped_safepoints := vec [], sp_owner := vec [],
    save_off := vec (List.replicate 64 (-1)#i32) (by simp; scalar_tac)
    det := ⟨0#usize, vec [], vec [], vec [], vec [], vec [], vec []⟩
    cur_b := 0#usize, cur_k := 0#usize, next_block := core.num.U32.MAX
    prims := vec [], jump_tables := vec [], webs, web_base := 0#u32, web_loc := vec []
    bs_bound := none, heap_context := none, leaf_skip := core.num.U32.MAX,
    elide_leaf := false, rejoin := vec [], compact_cold := false, entry_match_ctx := 0#u64
    elide_entry_reds := false, no_tables := false }

def stackCheckRows : List mach.MachOp :=
  [.Lea 10#u8 4#u8 (-40)#i32, .Load 11#u8 15#u8 beamc_core.abi.CTX_OFF_STACK_LIMIT,
    .CmpRR 10#u8 11#u8, .Jcc .Ult 4#u32, .Label 5#u32]

def prologueRows : List mach.MachOp :=
  stackCheckRows ++ [.FrameEnter 8#u32, .MovRR 1#u8 7#u8, .MovRR 0#u8 6#u8]

def prologueColdRows : List mach.MachOp :=
  [.Label 4#u32, .GrowStack 8#u32, .Jmp 5#u32]

def prologue : mach.Sel :=
  { initial with
    ops := vec prologueRows (by unfold prologueRows stackCheckRows; scalar_tac)
    cold := vec prologueColdRows (by unfold prologueColdRows; scalar_tac)
    next_label := 6#u32
    propagate := 3#u32 }


end BeamcProofs.Mach.SelectRefinement.BranchWitness
