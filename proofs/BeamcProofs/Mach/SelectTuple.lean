import BeamcProofs.Mach.SelectFragments

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState machLTS effOp)
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.Opt.Escape (loop_success)

/-- A row records the actual element lookup, physical register and checked
    byte offset emitted by the tuple loop. -/
def TupleRegisterStore (s : mach.Sel) (elems : Slice ssa.ValId) (j : Nat) (op : mach.MachOp) : Prop :=
  ∃ (i : Usize) (v : ssa.ValId) (r : U8) (words bytes offset : I32),
    i.val = j ∧ elems.index_usize i = ok v ∧
    mach.value_loc s.locs.deref v = ok (.Ok (.Reg r)) ∧
    (UScalar.hcast .I32 i + 1#i32 : Result I32) = ok words ∧
    (8#i32 * words : Result I32) = ok bytes ∧
    (0#i32 + bytes : Result I32) = ok offset ∧
    op = .Store r s.ri.heap offset

/-- The production element loop for an arbitrary number of register operands
    appends one heap store for each element, in source order. -/
theorem tuple_register_elements
    {s out : mach.Sel} {elems : Slice ssa.ValId} (hot : s.in_cold = false)
    (inRegs : ∀ i v, elems.index_usize i = ok v → ∃ r,
      s.plan.skip_def.deref.index_usize (UScalar.cast .Usize v) = ok false ∧
      mach.value_loc s.locs.deref v = ok (.Ok (.Reg r)))
    (run : mach.emit_tuple_elements s elems s.ri.heap 0#i32 s.ri.s0 = ok (.Ok (), out)) :
    out.in_cold = false ∧ ∃ ops, out.ops.val = s.ops.val ++ ops ∧ ops.length = elems.val.length ∧
      ∀ j op, ops[j]? = some op → TupleRegisterStore s elems j op := by
  simp only [mach.emit_tuple_elements, hot, Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨result, emitted⟩, elementLoop, same⟩ := (bind_eq_ok
    (mach.emit_tuple_elements_into s.ops s.locs.deref s.plan.skip_def.deref s.plan.consts.deref
      elems (s.ri.heap, 0#i32) (s.ri.sp, s.ri.s0, s.ri.s0))
    (fun | (r, v) => ok (r, ({ s with ops := v, in_cold := false } : mach.Sel)))
    (core.result.Result.Ok (), out)).mp run
  have fields := Result.ok_injective same
  have resultAt : result = core.result.Result.Ok () := congrArg Prod.fst fields
  have outAt : { s with ops := emitted, in_cold := false } = out := congrArg Prod.snd fields
  subst result
  subst out
  refine ⟨rfl, ?_⟩
  let body := fun p : alloc.vec.Vec mach.MachOp × Usize =>
    mach.emit_tuple_elements_into_loop.body s.locs.deref s.plan.skip_def.deref s.plan.consts.deref
      elems s.ri.heap 0#i32 s.ri.sp s.ri.s0 s.ri.s0 p.1 p.2
  let I := fun p : alloc.vec.Vec mach.MachOp × Usize =>
    p.2.val ≤ elems.val.length ∧
      ∃ ops, p.1.val = s.ops.val ++ ops ∧ ops.length = p.2.val ∧
        ∀ j op, ops[j]? = some op → TupleRegisterStore s elems j op
  let Q := fun p : core.result.Result Unit BeamcCore.Opt.CompileError × alloc.vec.Vec mach.MachOp =>
    ∃ ops, p.2.val = s.ops.val ++ ops ∧ ops.length = elems.val.length ∧
      ∀ j op, ops[j]? = some op → TupleRegisterStore s elems j op
  change loop body (s.ops, 0#usize) = ok (.Ok (), emitted) at elementLoop
  have readReg (before : alloc.vec.Vec mach.MachOp) {i v}
      (read : elems.index_usize i = ok v) :
      ∃ r, mach.value_loc s.locs.deref v = ok (.Ok (.Reg r)) ∧
        mach.get_into_ops before s.locs.deref s.plan.skip_def.deref s.plan.consts.deref v
          s.ri.s0 (s.ri.sp, s.ri.s0) = ok (.Ok r, before) := by
    obtain ⟨r, ordinary, loc⟩ := inRegs i v read
    refine ⟨r, loc, ?_⟩
    simp [mach.get_into_ops, lift, bind_ok, ordinary, loc,
      core.result.Result.Insts.CoreOpsTry.branch]
  refine loop_success body I Q ?_ ?_ _ _ ⟨Nat.zero_le _, [], by simp, rfl, by simp⟩ elementLoop
  · rintro ⟨before, i⟩ ⟨after, next⟩ ⟨within, ops, rows, length, storeAt⟩ step
    change i.val ≤ elems.val.length at within
    change ops.length = i.val at length
    simp only [body, mach.emit_tuple_elements_into_loop.body] at step
    split at step
    · rename_i inside
      obtain ⟨v, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r, loc, getRun⟩ := readReg before read
      rw [getRun, bind_ok] at step
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue r)) _ = _ at step
      rw [bind_ok] at step
      simp only [lift, bind_ok] at step
      obtain ⟨words, wordAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨bytes, byteAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨offset, offAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨written, push, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨j, plus, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
      have equiv := UScalar.add_equiv i 1#usize
      rw [plus] at equiv
      have nextIndex : next.val = i.val + 1 := by simpa using equiv.2.1
      have bound : i.val < elems.val.length := by simpa [Slice.len_val] using inside
      refine ⟨?_, ops ++ [.Store r s.ri.heap offset], ?_, by simp [length, nextIndex], ?_⟩
      · change next.val ≤ elems.val.length
        omega
      · rw [push_ok _ _ _ push, rows, List.append_assoc]
      · intro k op hit
        by_cases prior : k < ops.length
        · rw [List.getElem?_append_left prior] at hit
          exact storeAt k op hit
        · rw [List.getElem?_append_right (by omega)] at hit
          have bound := (List.getElem?_eq_some_iff.mp hit).choose
          have kAt : k = i.val := by simp at bound; omega
          rw [kAt, ← length, Nat.sub_self] at hit
          exact ⟨i, v, r, words, bytes, offset, kAt.symm, read, loc, wordAt, byteAt, offAt,
            (Option.some.inj hit).symm⟩
    · cases Result.ok_injective step
  · rintro ⟨before, i⟩ ⟨result, final⟩ ⟨within, ops, rows, length, storeAt⟩ step
    change i.val ≤ elems.val.length at within
    change ops.length = i.val at length
    simp only [body, mach.emit_tuple_elements_into_loop.body] at step
    split at step
    · rename_i inside
      obtain ⟨v, read, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨r, _, getRun⟩ := readReg before read
      rw [getRun, bind_ok] at step
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue r)) _ = _ at step
      rw [bind_ok] at step
      simp only [lift, bind_ok] at step
      iterate 5
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · rename_i endAt
      cases Result.ok_injective step
      have done : ¬ i.val < elems.val.length := by simpa [Slice.len_val] using endAt
      exact ⟨ops, rows, by omega, storeAt⟩

/-- The consecutive element stores change precisely the heap words
    written by the register/offset rows and preserve the input registers. -/
theorem tuple_register_stores_effect (m : MState) (heap : U8) (rows : List (U8 × I32)) :
    let after := fragmentState m (rows.map fun (r, off) => .Store r heap off)
    after.regs = m.regs ∧
      after.mem = rows.foldl (fun mem (r, off) =>
        mem.write64 (m.addr heap.val off) (m.regs r.val)) m.mem := by
  induction rows generalizing m with
  | nil => exact ⟨rfl, rfl⟩
  | cons row rows ih =>
    obtain ⟨r, off⟩ := row
    let written := (m.store64 r.val heap.val off).adv
    change (fragmentState written (rows.map fun (r, off) => .Store r heap off)).regs = m.regs ∧ _
    obtain ⟨regs, mem⟩ := ih written
    exact ⟨regs, mem⟩

/-- The heap tuple selector stores the elements, stores the arity header,
    tags the old heap pointer, advances it, and writes back the tagged word. -/
theorem sel_instr_make_tuple_heap
    {s elements headerReg headerStored tagged bumped out : mach.Sel}
    {dst : ssa.ValId} {elems : alloc.vec.Vec ssa.ValId} {elementOps : List mach.MachOp}
    {headerKind header : U64} {words bytes : I32} {result : U8} {place : mach.MLoc}
    (types : mach.all_type s.f.val_types.deref elems.deref .Term = ok true)
    (output : mach.vtype s dst = ok .Term)
    (elementRun : mach.emit_tuple_elements s elems.deref s.ri.heap 0#i32 s.ri.s0 = ok (.Ok (), elements))
    (elementRows : elements.ops.val = s.ops.val ++ elementOps) (hot : elements.in_cold = false)
    (headerTag : abi.HDR_TUPLE = ok headerKind)
    (headerValue : abi.make_header headerKind (UScalar.cast .U64 elems.deref.len) = ok header)
    (loadHeader : mach.emit elements (.MovRI s.ri.s0 header) = ok headerReg)
    (storeHeader : mach.emit headerReg (.Store s.ri.s0 s.ri.heap 0#i32) = ok headerStored)
    (destination : mach.dst_reg headerStored dst s.ri.s0 = ok (.Ok result))
    (putTag : mach.emit headerStored (.Lea result s.ri.heap 2#i32) = ok tagged)
    (wordCount : (UScalar.hcast .I32 elems.deref.len + 1#i32 : Result I32) = ok words)
    (byteCount : (8#i32 * words : Result I32) = ok bytes)
    (advance : mach.emit tagged (.AluRI .Add s.ri.heap bytes) = ok bumped)
    (loc : mach.vloc bumped dst = ok (.Ok place))
    (write : mach.put bumped dst result = ok (.Ok (), out)) :
    let ops := elementOps ++ [.MovRI s.ri.s0 header, .Store s.ri.s0 s.ri.heap 0#i32,
        .Lea result s.ri.heap 2#i32, .AluRI .Add s.ri.heap bytes] ++ putOps place bumped.ri.sp result
    mach.sel_instr s (.MakeTuple dst elems false) = ok (.Ok (), out) ∧
      out.ops.val = s.ops.val ++ ops ∧ out.in_cold = false ∧
      ∀ m : MState, m.pc = s.ops.val.length → FragmentFallsThrough m ops →
        Star (machLTS out.ops.val) m [] (fragmentState m ops) ∧
          (fragmentState m ops).pc = out.ops.val.length := by
  obtain ⟨loadRows, loadedHot, _⟩ := emit_hot_append hot loadHeader
  obtain ⟨storeRows, storedHot, _⟩ := emit_hot_append loadedHot storeHeader
  obtain ⟨tagRows, taggedHot, _⟩ := emit_hot_append storedHot putTag
  obtain ⟨bumpRows, bumpedHot, _⟩ := emit_hot_append taggedHot advance
  have rows := put_hot_append bumpedHot loc write
  rw [bumpRows, tagRows, storeRows, loadRows, elementRows] at rows
  have exactRows : out.ops.val = s.ops.val ++ (elementOps ++
      [.MovRI s.ri.s0 header, .Store s.ri.s0 s.ri.heap 0#i32, .Lea result s.ri.heap 2#i32,
        .AluRI .Add s.ri.heap bytes] ++ putOps place bumped.ri.sp result) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using rows
  refine ⟨?_, exactRows, put_hot_mode bumpedHot loc write, fun _ pc valid =>
    fallthrough_emitted_suffix exactRows pc valid⟩
  have boxedTag : UScalar.hcast .I32 abi.TAG_PRIMARY_BOXED = 2#i32 := by
    rw [abi.TAG_PRIMARY_BOXED]
    rfl
  have tagAt : (0#i32 + 2#i32 : Result I32) = ok 2#i32 := by rfl
  have elementRun' : mach.emit_tuple_elements {s with stack_cursor := s.stack_cursor}
      elems.deref s.ri.heap 0#i32 s.ri.s0 = ok (.Ok (), elements) := elementRun
  simp [mach.sel_instr, mach.sel_make_tuple, mach.require, types, output, lift, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, mach.tuple_storage, boxedTag, elementRun',
    headerTag, headerValue, loadHeader, storeHeader, destination, tagAt, putTag,
    mach.advance_tuple_heap, wordCount, byteCount, advance, write]

/-- Effects of the header store, boxed tag and heap-pointer bump, after the
    element stores have run. The tagged word still names the old cursor. -/
theorem tuple_header_effect (m : MState) (scratch heap result : U8) (header : U64)
    (bytes : I32) (scratchSeparate : scratch.val ≠ heap.val) (resultSeparate : result.val ≠ heap.val) :
    let out := fragmentState m [.MovRI scratch header, .Store scratch heap 0#i32,
      .Lea result heap 2#i32, .AluRI .Add heap bytes]
    out.mem = m.mem.write64 (m.regs heap.val) header.bv ∧
      out.regs result.val = m.regs heap.val + 2#64 ∧
      out.regs heap.val = m.regs heap.val + bytes.bv.signExtend 64 := by
  simp [fragmentState, effOp, MState.store64, MState.addr, MState.set, MState.adv,
    MState.setFlags, BeamcProofs.Sim.effAluRI, BeamcProofs.Sim.effAluRI3, MState.alu_regs, MState.alu_mem,
    BeamcProofs.Sim.aluVal, Ne.symm scratchSeparate,
    resultSeparate, Ne.symm resultSeparate]

end BeamcProofs.Mach.SelectRefinement
