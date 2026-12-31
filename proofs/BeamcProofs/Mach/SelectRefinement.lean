import BeamcProofs.Sim.SsaToMach.PhysMachRegCheckBridge
import BeamcProofs.Sim.MachToIsa.Effects

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Ssa (bind_eq_ok push_ok spec_iff_ok cast_usize)
open BeamcProofs.Sim (MState MachStep LabelAt effOp effAluRR effAluRR3 aluVal
  vec_index_at slice_index_ok')

def emission (s : mach.Sel) : mach.MachEmission :=
  ⟨s.ops, s.cold, s.in_cold, s.next_label, s.propagate, s.propagate_used⟩

/-- The two output streams extend their original prefixes and the label counter is monotone. -/
structure Extends (before after : mach.MachEmission) : Prop where
  hot : ∃ suffix, after.hot.val = before.hot.val ++ suffix
  cold : ∃ suffix, after.cold.val = before.cold.val ++ suffix
  labels : before.next_label.val ≤ after.next_label.val

theorem Extends.refl (s : mach.MachEmission) : Extends s s :=
  ⟨⟨[], by simp⟩, ⟨[], by simp⟩, Nat.le_refl _⟩

theorem Extends.trans {a b c : mach.MachEmission}
    (hab : Extends a b) (hbc : Extends b c) : Extends a c := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hn⟩ := hab
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, hm⟩ := hbc
  exact ⟨⟨x ++ u, by rw [hu, hx, List.append_assoc]⟩,
    ⟨y ++ v, by rw [hv, hy, List.append_assoc]⟩, hn.trans hm⟩

private theorem emit_with_propagation_append
    {ops out : alloc.vec.Vec mach.MachOp} {op : mach.MachOp}
    {label : U32} {used used' : Bool}
    (h : mach.emit_with_propagation ops op label used = ok (out, used')) :
    out.val = ops.val ++ [op] := by
  unfold mach.emit_with_propagation at h
  obtain ⟨b, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨nextUsed, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨nextOps, hpush, h⟩ := (bind_eq_ok _ _ _).mp h
  cases Result.ok_injective h
  exact push_ok ops op out hpush

/-- Appending an opcode affects only the currently selected output stream. -/
theorem emit_mach_op_append {s s' : mach.MachEmission} {op : mach.MachOp}
    (h : mach.emit_mach_op s op = ok s') :
    s'.next_label = s.next_label ∧
      (if s.in_cold then
        s'.hot.val = s.hot.val ∧ s'.cold.val = s.cold.val ++ [op]
      else s'.hot.val = s.hot.val ++ [op] ∧ s'.cold.val = s.cold.val) := by
  unfold mach.emit_mach_op at h
  split at h
  · next hc =>
    obtain ⟨⟨ops, used⟩, hemit, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    simp [hc, emit_with_propagation_append hemit]
  · next hc =>
    obtain ⟨⟨ops, used⟩, hemit, h⟩ := (bind_eq_ok _ _ _).mp h
    cases Result.ok_injective h
    simp [hc, emit_with_propagation_append hemit]

theorem new_label_extends {s s' : mach.Sel} {label : U32}
    (h : mach.new_label s = ok (label, s')) :
    label = s.next_label ∧ s'.next_label.val = label.val + 1 ∧
      Extends (emission s) (emission s') := by
  unfold mach.new_label at h
  obtain ⟨⟨i, j⟩, htake, h⟩ := (bind_eq_ok _ _ _).mp h
  unfold mach.take_label at htake
  obtain ⟨next, hadd, htake⟩ := (bind_eq_ok _ _ _).mp htake
  cases Result.ok_injective htake
  cases Result.ok_injective h
  have ha := UScalar.add_equiv s.next_label 1#u32
  rw [hadd] at ha
  simp at ha
  have hnext : j.val = s.next_label.val + 1 := by simpa using ha.2.1
  exact ⟨rfl, hnext, ⟨⟨[], by simp [emission]⟩, ⟨[], by simp [emission]⟩,
    by change s.next_label.val ≤ j.val; omega⟩⟩

theorem emit_hot_append {s s' : mach.Sel} {op : mach.MachOp}
    (hot : s.in_cold = false) (run : mach.emit s op = ok s') :
    s'.ops.val = s.ops.val ++ [op] ∧ s'.in_cold = false ∧
      Extends (emission s) (emission s') := by
  simp only [mach.emit, hot, Bool.false_eq_true, ite_false] at run
  obtain ⟨⟨ops, used⟩, hemit, heq⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective heq
  have rows := emit_with_propagation_append hemit
  exact ⟨rows, rfl, ⟨⟨[op], rows⟩, ⟨[], by simp [emission]⟩, Nat.le_refl _⟩⟩

/-- Source line markers leave the physical instruction streams and label supply unchanged. -/
theorem sel_instr_line (s : mach.Sel) (line : U32) :
    mach.sel_instr s (.Line line) = ok (.Ok (), s) := by
  simp only [mach.sel_instr]

/-- A successful edge-move prefix is followed by a jump to the exact SSA target. -/
theorem sel_term_jump {s moved : mach.Sel} {target : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId}
    (hmove : mach.edge_moves s target (alloc.vec.Vec.deref args) = ok (.Ok (), moved)) :
    mach.sel_term s (.Jump target args) = (do
      let out ← mach.emit moved (.Jmp target)
      ok (.Ok (), out)) := by
  rw [mach.sel_term, hmove, bind_ok]
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
  rw [bind_ok]

/-- The jump selected after the real edge moves takes the label for the SSA successor. -/
theorem sel_term_jump_hot_step {s moved out : mach.Sel} {target : ssa.BlockId}
    {args : alloc.vec.Vec ssa.ValId}
    (hmove : mach.edge_moves s target (alloc.vec.Vec.deref args) = ok (.Ok (), moved))
    (hmoved : Extends (emission s) (emission moved))
    (hot : moved.in_cold = false)
    (run : mach.sel_term s (.Jump target args) = ok (.Ok (), out)) :
    Extends (emission s) (emission out) ∧
      ∀ (m : MState) k, m.pc = moved.ops.val.length → LabelAt out.ops.val target k →
        MachStep out.ops.val m (m.goto k) := by
  rw [sel_term_jump hmove, bind_eq_ok] at run
  obtain ⟨next, hem, heq⟩ := run
  have same := (Prod.mk.inj (Result.ok_injective heq)).2
  subst next
  obtain ⟨rows, _, hext⟩ := emit_hot_append hot hem
  refine ⟨hmoved.trans hext, fun m k atJump label => MachStep.jmp ?_ label⟩
  rw [atJump, rows]
  simp

/-- After validating the return row and moving its live values into ABI locations,
    the production return appends its frame exit and return opcode in order. -/
theorem sel_term_return {s moved : mach.Sel} {vals : alloc.vec.Vec ssa.ValId}
    {rets : alloc.vec.Vec mach.MLoc}
    (types : mach.types_match (alloc.vec.Vec.deref s.f.val_types)
      (alloc.vec.Vec.deref vals) (alloc.vec.Vec.deref s.f.ret_types) = ok true)
    (abi : mach.abi_locs s.target vals.len true = ok (.Ok rets))
    (moves : mach.move_vals s (alloc.vec.Vec.deref vals) (alloc.vec.Vec.deref rets) =
      ok (.Ok (), moved)) :
    mach.sel_term s (.Return vals) = (do
      let exited ← mach.emit moved (.FrameExit moved.frame)
      let out ← mach.emit exited .Ret
      ok (.Ok (), out)) := by
  simp only [mach.sel_term, types, bind_ok, mach.require, ite_true, abi, moves,
    core.result.Result.Insts.CoreOpsTry.branch]
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
  rw [bind_ok]

/-- A hot return with a successful ABI move prefix appends both exit operations. -/
theorem sel_term_return_hot_suffix {s moved out : mach.Sel} {vals : alloc.vec.Vec ssa.ValId}
    {rets : alloc.vec.Vec mach.MLoc}
    (types : mach.types_match (alloc.vec.Vec.deref s.f.val_types)
      (alloc.vec.Vec.deref vals) (alloc.vec.Vec.deref s.f.ret_types) = ok true)
    (abi : mach.abi_locs s.target vals.len true = ok (.Ok rets))
    (moves : mach.move_vals s (alloc.vec.Vec.deref vals) (alloc.vec.Vec.deref rets) =
      ok (.Ok (), moved))
    (hot : moved.in_cold = false)
    (run : mach.sel_term s (.Return vals) = ok (.Ok (), out)) :
    out.ops.val = moved.ops.val ++ [.FrameExit moved.frame, .Ret] ∧
      Extends (emission moved) (emission out) := by
  rw [sel_term_return types abi moves, bind_eq_ok] at run
  obtain ⟨exited, firstEmit, run⟩ := run
  obtain ⟨returned, secondEmit, same⟩ := (bind_eq_ok _ _ _).mp run
  have heq := (Prod.mk.inj (Result.ok_injective same)).2
  subst returned
  obtain ⟨firstRows, stillHot, firstExt⟩ := emit_hot_append hot firstEmit
  obtain ⟨secondRows, _, secondExt⟩ := emit_hot_append stillHot secondEmit
  exact ⟨by rw [secondRows, firstRows, List.append_assoc]; rfl, firstExt.trans secondExt⟩

/-- An unfused branch outside the entry block with no edge arguments and a
    fallthrough false edge emits the comparison followed by the taken-edge jump. -/
theorem sel_term_branch_fallthrough {s read compared : mach.Sel} {cond : ssa.ValId}
    {yes no : ssa.BlockId} {reg : U8}
    (nonentry : s.cur_b ≠ 0#usize)
    (unfused : s.plan.fused.val[s.cur_b.val]? = some core.num.Usize.MAX)
    (get : mach.get s cond s.ri.s0 = ok (.Ok reg, read))
    (ty : mach.vtype read cond = ok .Bool)
    (cmp : mach.emit read (.CmpRI reg 0#i32) = ok compared)
    (yesJump : yes ≠ compared.next_block)
    (fallthrough : no = compared.next_block) :
    mach.sel_term s (.Branch cond yes (alloc.vec.Vec.new _) no (alloc.vec.Vec.new _)) =
      (do
        let out ← mach.emit compared (.Jcc .Ne yes)
        ok (.Ok (), out)) := by
  have hf := vec_index_at s.plan.fused s.cur_b core.num.Usize.MAX unfused
  have empty : core.slice.Slice.is_empty
      (alloc.vec.Vec.deref (alloc.vec.Vec.new ssa.ValId)) = ok true := rfl
  have test : mach.emit_branch_test s cond = ok (.Ok .Ne, compared) := by
    rw [mach.emit_branch_test, get, bind_ok]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue reg)) _ = _
    rw [bind_ok, ty]
    change Std.bind (ok ssa.ValType.Bool) _ = _
    rw [bind_ok]
    change Std.bind (mach.emit read (.CmpRI reg 0#i32)) _ = _
    rw [cmp, bind_ok]
  simp only [mach.sel_term, mach.sel_branch, nonentry, ite_false, hf, bind_ok, ite_true, test,
    core.result.Result.Insts.CoreOpsTry.branch]
  change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue mach.Cond.Ne)) _ = _
  rw [bind_ok]
  simp only [mach.emit_branch_edges, empty, bind_ok, ite_true, yesJump, ite_false, fallthrough]

theorem vtype_at {s : mach.Sel} {v : ssa.ValId} {ty : ssa.ValType}
    (h : s.f.val_types.val[v.val]? = some ty) : mach.vtype s v = ok ty := by
  unfold mach.vtype
  simp only [lift, bind_ok]
  apply vec_index_at
  simpa only [cast_usize] using h

theorem reg_loc_at {s : mach.Sel} {v : ssa.ValId} {reg : U8}
    (h : s.locs.val[v.val]? = some (some (.Reg reg))) :
    mach.vloc s v = ok (.Ok (.Reg reg)) := by
  have read := slice_index_ok' (alloc.vec.Vec.deref s.locs) (UScalar.cast .Usize v)
    (some (witness.PhysLoc.Reg reg)) (by simpa only [BeamcProofs.Ssa.deref_val, cast_usize])
  simp only [mach.vloc, mach.value_loc, lift, bind_ok, read, mach.physical_move_loc]

/-- A materialized register value read into a different hot register is
    copied with the production `get_into` operation. -/
theorem get_into_hot_reg_copy {s out : mach.Sel} {v : ssa.ValId} {src dst : U8}
    (loc : s.locs.val[v.val]? = some (some (.Reg src)))
    (keep : s.plan.skip_def.val[v.val]? = some false)
    (distinct : (src != dst) = true)
    (hot : s.in_cold = false)
    (run : mach.get_into s v dst = ok (.Ok (), out)) :
    out.ops.val = s.ops.val ++ [.MovRR dst src] ∧ Extends (emission s) (emission out) ∧
      ∀ m : MState, (effOp (.MovRR dst src) m).regs dst.val = m.regs src.val := by
  have skip := vec_index_at s.plan.skip_def (UScalar.cast .Usize v) false
    (by simpa only [cast_usize] using keep)
  simp only [mach.get_into, lift, bind_ok, skip, Bool.false_eq_true, ite_false,
    reg_loc_at loc, core.result.Result.Insts.CoreOpsTry.branch, distinct, ite_true] at run
  obtain ⟨next, emitted, same⟩ := (bind_eq_ok _ _ _).mp run
  have heq := (Prod.mk.inj (Result.ok_injective same)).2
  subst next
  obtain ⟨rows, _, hext⟩ := emit_hot_append hot emitted
  refine ⟨rows, hext, fun m => ?_⟩
  simp only [effOp, MState.set, Function.update_self]

/-- A materialized constant in a hot GPR emits exactly the supplied bit pattern. -/
theorem sel_const_hot_reg
    {s : mach.Sel} {dst : ssa.ValId} {bits : U64} {reg : U8}
    (loc : s.locs.val[dst.val]? = some (some (.Reg reg)))
    (keep : s.plan.skip_def.val[dst.val]? = some false)
    (hot : s.in_cold = false) (gpr : mach.is_fpr reg = ok false)
    (space : s.ops.val.length < Usize.max) :
    ∃ out, mach.sel_const s dst bits = ok (.Ok (), out) ∧
      out.ops.val = s.ops.val ++ [.MovRI reg bits] ∧
      Extends (emission s) (emission out) := by
  let op := mach.MachOp.MovRI reg bits
  obtain ⟨ops, pushed, rows⟩ := (spec_iff_ok _ _).mp (alloc.vec.Vec.push_spec s.ops op space)
  have skip := vec_index_at s.plan.skip_def (UScalar.cast .Usize dst) false
    (by simpa only [cast_usize] using keep)
  let out := { s with ops := ops }
  refine ⟨out, ?_, rows, ⟨⟨[op], rows⟩, ⟨[], by simp [emission, out]⟩, Nat.le_refl _⟩⟩
  have hloc := reg_loc_at loc
  have hloc' : mach.vloc out dst = ok (.Ok (.Reg reg)) := reg_loc_at loc
  have hconst : mach.emit_const_bits s reg bits = ok out := by
    simp only [mach.emit_const_bits, hot, ite_false, mach.emit_const_bits_into, gpr,
      bind_ok, Bool.false_eq_true, pushed, op, out]
  have same : (reg != reg) = false := by simp
  simp only [mach.sel_const, bind_ok, lift, skip, Bool.false_eq_true, ite_false,
    mach.dst_reg, hloc, core.result.Result.Insts.CoreOpsTry.branch, hconst, mach.put, hloc',
    show out.in_cold = false from hot, mach.put_location_into, same]
  change ok (core.result.Result.Ok (), { out with in_cold := false }) =
    ok (core.result.Result.Ok (), out)
  simp only [out, hot]

/-- A non-rematerialized I64 literal assigned a hot GPR preserves its 64-bit value. -/
theorem sel_instr_const_i64_hot_reg
    {s : mach.Sel} {dst : ssa.ValId} {val : I64} {reg : U8}
    (ty : s.f.val_types.val[dst.val]? = some .I64)
    (loc : s.locs.val[dst.val]? = some (some (.Reg reg)))
    (keep : s.plan.skip_def.val[dst.val]? = some false)
    (hot : s.in_cold = false) (gpr : mach.is_fpr reg = ok false)
    (space : s.ops.val.length < Usize.max) :
    ∃ out, mach.sel_instr s (.ConstSmall dst val) = ok (.Ok (), out) ∧
      out.ops.val = s.ops.val ++ [.MovRI reg (IScalar.hcast .U64 val)] ∧
      Extends (emission s) (emission out) ∧
      ∀ m : MState,
        (effOp (.MovRI reg (IScalar.hcast .U64 val)) m).regs reg.val = val.bv := by
  obtain ⟨out, run, ops, ext⟩ := sel_const_hot_reg
    (bits := IScalar.hcast .U64 val) loc keep hot gpr space
  refine ⟨out, ?_, ops, ext, fun m => ?_⟩
  · simp only [mach.sel_instr, vtype_at ty, lift, bind_ok, run]
  · change Function.update m.regs reg.val _ reg.val = val.bv
    rw [Function.update_self]
    exact (IScalar.hcast_bv_eq .U64 val).trans (BitVec.signExtend_eq val.bv)

/-- I64 addition can reuse the right operand's register after inspecting the
    production locations, because wrapping addition is commutative. -/
theorem sel_instr_add_i64_in_place_rhs {s read out : mach.Sel}
    {dst lhs rhs : ssa.ValId} {left right : U8}
    (td : mach.vtype s dst = ok .I64)
    (tl : mach.vtype s lhs = ok .I64)
    (tr : mach.vtype s rhs = ok .I64)
    (ld : mach.vloc s dst = ok (.Ok (.Reg right)))
    (ll : mach.vloc s lhs = ok (.Ok (.Reg left)))
    (lr : mach.vloc s rhs = ok (.Ok (.Reg right)))
    (nonconst : mach.folded_arith_operand s.f (alloc.vec.Vec.deref s.plan.consts)
      (.Add dst lhs rhs none) .Add = ok none)
    (distinct : core.cmp.PartialEq.ne.trait_default ssa.ValId.Insts.CoreCmpPartialEqValId
      lhs rhs = ok true)
    (get : mach.get s lhs s.ri.s0 = ok (.Ok left, read))
    (hot : read.in_cold = false)
    (emit : mach.emit read (.AluRR .Add right left) = ok out) :
    mach.sel_instr s (.Add dst lhs rhs none) = ok (.Ok (), out) ∧
      out.ops.val = read.ops.val ++ [.AluRR .Add right left] ∧
      ∀ m : MState, (effOp (.AluRR .Add right left) m).regs right.val =
        m.regs left.val + m.regs right.val := by
  have reuse : mach.add_in_place_rhs .Add (.Reg right) (.Reg right) true = ok (some right) := by
    simp [mach.add_in_place_rhs, mach.MLoc.Insts.CoreCmpPartialEqMLoc.eq, lift]
  refine ⟨?_, (emit_hot_append hot emit).1, ?_⟩
  · simp only [mach.sel_instr, td, bind_ok, mach.sel_arith_i64, tl, tr,
      ssa.ValType.Insts.CoreCmpPartialEqValType.eq, mach.require, decide_true, ite_true,
      core.result.Result.Insts.CoreOpsTry.branch, ld, ll, lr, nonconst, distinct, reuse, get,
      mach.emit_i64_overflow]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue left)) _ = _
    rw [bind_ok]
    change Std.bind (mach.emit read (.AluRR .Add right left)) _ = _
    rw [emit, bind_ok]
  · intro m
    simp only [effOp, effAluRR, effAluRR3, MState.alu, aluVal, MState.setFlags, MState.set,
      Function.update_self]
    exact BitVec.add_comm _ _

end BeamcProofs.Mach.SelectRefinement
