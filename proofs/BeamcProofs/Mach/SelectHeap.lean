import BeamcProofs.Mach.SelectFragments

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState MachStep IsGpr machLTS effOp)
open BeamcProofs.Spec.Mach (Star)

/-- The selected load accesses a tagged word at the production displacement. -/
theorem heap_load_step
    {code : List mach.MachOp} {base result : U8} {off : I32} {m : MState}
    (row : code[m.pc]? = some (.Load result base off))
    (baseReg : IsGpr base) (destReg : IsGpr result) :
    MachStep code m (effOp (.Load result base off) m).adv ∧
      (effOp (.Load result base off) m).regs result.val =
        m.mem.read64 (m.regs base.val + off.bv.signExtend 64) := by
  exact ⟨MachStep.load row destReg baseReg, by
    simp [effOp, MState.load64, MState.set, MState.addr]⟩

/-- Tuple indexing emits the payload load after accounting for the header
    word and the boxed pointer's tag. -/
theorem sel_instr_tuple_get
    {s read loaded out : mach.Sel} {dst tuple : ssa.ValId} {idx : U32}
    {base result : U8} {next stride disp limit : I64} {place : mach.MLoc}
    (input : mach.vtype s tuple = ok .Term)
    (output : mach.vtype s dst = ok .Term)
    (inc : (UScalar.hcast .I64 idx) + 1#i64 = ok next)
    (scaled : (8#i64 : I64) * next = ok stride)
    (tagged : stride - UScalar.hcast .I64 beamc_core.abi.TAG_PRIMARY_BOXED = ok disp)
    (shift : (1#i64 : I64) <<< 30#i32 = ok limit) (bound : disp < limit)
    (get : mach.get s tuple s.ri.s0 = ok (.Ok base, read))
    (loc : mach.dst_reg read dst s.ri.s0 = ok (.Ok result))
    (emit : mach.emit read (.Load result base (IScalar.cast .I32 disp)) = ok loaded)
    (writePlace : mach.vloc loaded dst = ok (.Ok place))
    (write : mach.put loaded dst result = ok (.Ok (), out))
    (hot : read.in_cold = false) :
    let ops := [.Load result base (IScalar.cast .I32 disp)] ++ putOps place loaded.ri.sp result
    mach.sel_instr s (.TupleGet dst tuple idx) = ok (.Ok (), out) ∧
      out.ops.val = read.ops.val ++ ops ∧ out.in_cold = false ∧
      ∀ m : MState, m.pc = read.ops.val.length → FragmentFallsThrough m ops →
        Star (machLTS out.ops.val) m [] (fragmentState m ops) ∧
          (fragmentState m ops).pc = out.ops.val.length := by
  obtain ⟨loadOps, loadedHot, _⟩ := emit_hot_append hot emit
  have rows : out.ops.val = read.ops.val ++
      ([.Load result base (IScalar.cast .I32 disp)] ++ putOps place loaded.ri.sp result) := by
    rw [put_hot_append loadedHot writePlace write, loadOps, List.append_assoc]
  refine ⟨?_, rows, put_hot_mode loadedHot writePlace write, fun _ pc valid =>
    fallthrough_emitted_suffix rows pc valid⟩
  simp only [mach.sel_instr, input, output, bind_ok, lift, mach.require,
    ssa.ValType.Insts.CoreCmpPartialEqValType.eq, decide_true, ite_true,
    core.result.Result.Insts.CoreOpsTry.branch]
  have bounded : disp.val < limit.val := bound
  simp [inc, scaled, tagged, shift, bounded, get, loc, emit, write, bind_ok]

/-- Head and tail are loaded at the two word offsets relative to a tagged
    list pointer, with the actual selected register or spill writeback. -/
theorem sel_instr_cons_field
    {s read loaded out : mach.Sel} {dst list : ssa.ValId} {base result : U8}
    {place : mach.MLoc} (tail : Bool)
    (input : mach.vtype s list = ok .Term) (output : mach.vtype s dst = ok .Term)
    (get : mach.get s list s.ri.s0 = ok (.Ok base, read))
    (loc : mach.dst_reg read dst s.ri.s0 = ok (.Ok result))
    (emit : mach.emit read (.Load result base (if tail then 7#i32 else (-1)#i32)) = ok loaded)
    (writePlace : mach.vloc loaded dst = ok (.Ok place))
    (write : mach.put loaded dst result = ok (.Ok (), out))
    (hot : read.in_cold = false) :
    let ins := if tail then ssa.SsaInstr.ConsTail dst list else .ConsHead dst list
    let ops := [.Load result base (if tail then 7#i32 else (-1)#i32)] ++ putOps place loaded.ri.sp result
    mach.sel_instr s ins = ok (.Ok (), out) ∧ out.ops.val = read.ops.val ++ ops ∧ out.in_cold = false ∧
      ∀ m : MState, m.pc = read.ops.val.length → FragmentFallsThrough m ops →
        Star (machLTS out.ops.val) m [] (fragmentState m ops) ∧
          (fragmentState m ops).pc = out.ops.val.length := by
  obtain ⟨loadOps, loadedHot, _⟩ := emit_hot_append hot emit
  have rows : out.ops.val = read.ops.val ++
      ([.Load result base (if tail then 7#i32 else (-1)#i32)] ++ putOps place loaded.ri.sp result) := by
    rw [put_hot_append loadedHot writePlace write, loadOps, List.append_assoc]
  refine ⟨?_, rows, put_hot_mode loadedHot writePlace write, fun _ pc valid =>
    fallthrough_emitted_suffix rows pc valid⟩
  have listTag : UScalar.hcast .I32 beamc_core.abi.TAG_PRIMARY_LIST = 1#i32 := by
    rw [beamc_core.abi.TAG_PRIMARY_LIST]
    rfl
  have headOff : (-. (1#i32 : I32) : Result I32) = ok (-1)#i32 := rfl
  have tailOff : ((8#i32 : I32) - 1#i32 : Result I32) = ok 7#i32 := rfl
  cases tail
  · simp only [Bool.false_eq_true, ite_false] at emit ⊢
    simp [mach.sel_instr, input, output, bind_ok, mach.require,
      ssa.ValType.Insts.CoreCmpPartialEqValType.eq, core.result.Result.Insts.CoreOpsTry.branch,
      lift, listTag, headOff, get, loc, emit, write]
  · simp only [ite_true] at emit ⊢
    simp [mach.sel_instr, input, output, bind_ok, mach.require,
      ssa.ValType.Insts.CoreCmpPartialEqValType.eq, core.result.Result.Insts.CoreOpsTry.branch,
      lift, listTag, tailOff, get, loc, emit, write]

/-- The heap cons constructor stores the head and tail in order, then forms
    the tagged result pointer and advances the heap by two words. -/
theorem sel_instr_make_cons
    {s headRead headStored tailRead tailStored tagged bump out : mach.Sel}
    {dst head tail : ssa.ValId} {headReg tailReg result : U8}
    {place : mach.MLoc} {reloadOps : List mach.MachOp}
    (headType : mach.vtype s head = ok .Term) (tailType : mach.vtype s tail = ok .Term)
    (output : mach.vtype s dst = ok .Term)
    (getHead : mach.get s head s.ri.s0 = ok (.Ok headReg, headRead))
    (storeHead : mach.emit headRead (.Store headReg s.ri.heap 0#i32) = ok headStored)
    (getTail : mach.get headStored tail s.ri.s0 = ok (.Ok tailReg, tailRead))
    (reload : tailRead.ops.val = headStored.ops.val ++ reloadOps)
    (storeTail : mach.emit tailRead (.Store tailReg s.ri.heap 8#i32) = ok tailStored)
    (loc : mach.dst_reg tailStored dst s.ri.s0 = ok (.Ok result))
    (tag : mach.emit tailStored (.Lea result s.ri.heap 1#i32) = ok tagged)
    (advance : mach.emit tagged (.AluRI .Add s.ri.heap 16#i32) = ok bump)
    (placeAt : mach.vloc bump dst = ok (.Ok place))
    (put : mach.put bump dst result = ok (.Ok (), out))
    (headHot : headRead.in_cold = false) (tailHot : tailRead.in_cold = false) :
    let ops := [.Store headReg s.ri.heap 0#i32] ++ reloadOps ++
      [.Store tailReg s.ri.heap 8#i32, .Lea result s.ri.heap 1#i32,
        .AluRI .Add s.ri.heap 16#i32] ++ putOps place bump.ri.sp result
    mach.sel_instr s (.MakeCons dst head tail) = ok (.Ok (), out) ∧
      out.ops.val = headRead.ops.val ++ ops ∧ out.in_cold = false ∧
      ∀ m : MState, m.pc = headRead.ops.val.length → FragmentFallsThrough m ops →
        Star (machLTS out.ops.val) m [] (fragmentState m ops) ∧
          (fragmentState m ops).pc = out.ops.val.length := by
  have headOps := (emit_hot_append headHot storeHead).1
  obtain ⟨tailOps, storedHot, _⟩ := emit_hot_append tailHot storeTail
  obtain ⟨tagOps, taggedHot, _⟩ := emit_hot_append storedHot tag
  obtain ⟨advanceOps, bumpHot, _⟩ := emit_hot_append taggedHot advance
  have rows := put_hot_append bumpHot placeAt put
  rw [advanceOps, tagOps, tailOps, reload, headOps] at rows
  simp only [List.append_assoc, List.cons_append, List.nil_append] at rows
  have final : out.ops.val = headRead.ops.val ++
      ([.Store headReg s.ri.heap 0#i32] ++ reloadOps ++
        [.Store tailReg s.ri.heap 8#i32, .Lea result s.ri.heap 1#i32,
          .AluRI .Add s.ri.heap 16#i32] ++ putOps place bump.ri.sp result) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using rows
  refine ⟨?_, final, put_hot_mode bumpHot placeAt put, fun _ pc valid =>
    fallthrough_emitted_suffix final pc valid⟩
  have listTag : UScalar.hcast .I32 beamc_core.abi.TAG_PRIMARY_LIST = 1#i32 := by
    rw [beamc_core.abi.TAG_PRIMARY_LIST]
    rfl
  simp [mach.sel_instr, headType, tailType, output, getHead, storeHead, getTail,
    storeTail, loc, listTag, tag, advance, put, mach.require, lift, bind_ok,
    ssa.ValType.Insts.CoreCmpPartialEqValType.eq, core.result.Result.Insts.CoreOpsTry.branch]

/-- Register-resident cons fields are stored at the old heap cursor. The
    returned tagged pointer refers to that cell, and the new cursor skips it. -/
theorem make_cons_register_effect (m : MState) (head tail heap result : U8)
    (distinct : result.val ≠ heap.val) :
    let out := fragmentState m [.Store head heap 0#i32, .Store tail heap 8#i32,
      .Lea result heap 1#i32, .AluRI .Add heap 16#i32]
    out.mem = (m.mem.write64 (m.regs heap.val) (m.regs head.val)).write64
      (m.regs heap.val + 8#64) (m.regs tail.val) ∧
      out.regs result.val = m.regs heap.val + 1#64 ∧
      out.regs heap.val = m.regs heap.val + 16#64 := by
  simp [fragmentState, effOp, MState.store64, MState.addr, MState.set, MState.adv,
    MState.setFlags, BeamcProofs.Sim.effAluRI, BeamcProofs.Sim.effAluRI3, MState.alu_regs, MState.alu_mem,
    BeamcProofs.Sim.aluVal, distinct, Ne.symm distinct]

end BeamcProofs.Mach.SelectRefinement
