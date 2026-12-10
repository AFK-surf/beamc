import BeamcProofs.Mach.SelectRefinement

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState aluVal cmpCond effOp)
open BeamcProofs.Ssa (bind_eq_ok)

theorem sel_instr_const_term_hot_reg
    {s : mach.Sel} {dst : ssa.ValId} {val : I64} {bits : U64} {reg : U8}
    (ty : s.f.val_types.val[dst.val]? = some .Term)
    (encoded : beamc_core.abi.encode_small val = ok (some bits))
    (loc : s.locs.val[dst.val]? = some (some (.Reg reg)))
    (keep : s.plan.skip_def.val[dst.val]? = some false)
    (hot : s.in_cold = false) (gpr : mach.is_fpr reg = ok false)
    (space : s.ops.val.length < Usize.max) :
    ∃ out, mach.sel_instr s (.ConstSmall dst val) = ok (.Ok (), out) ∧
      out.ops.val = s.ops.val ++ [.MovRI reg bits] ∧
      Extends (emission s) (emission out) ∧
      ∀ m : MState, (effOp (.MovRI reg bits) m).regs reg.val = bits.bv := by
  obtain ⟨out, run, ops, ext⟩ := sel_const_hot_reg (bits := bits) loc keep hot gpr space
  refine ⟨out, ?_, ops, ext, fun m => ?_⟩
  · simp only [mach.sel_instr, vtype_at ty, encoded, bind_ok, run]
  · simp only [effOp, MState.set, Function.update_self]

/-- The production register copy emits an instruction only when its operands differ. -/
theorem emit_reg_copy_if_needed_hot {s out : mach.Sel} {src dst : U8}
    (hot : s.in_cold = false) (run : mach.emit_reg_copy_if_needed s src dst = ok out) :
    let copies := if src = dst then [] else [mach.MachOp.MovRR dst src]
    out.ops.val = s.ops.val ++ copies ∧ Extends (emission s) (emission out) ∧
      ∀ m : MState, (copies.foldl (fun st op => effOp op st) m).regs dst.val = m.regs src.val := by
  by_cases same : src = dst
  · subst dst
    have check : (src != src) = false := by simp
    simp only [mach.emit_reg_copy_if_needed, check, Bool.false_eq_true, ite_false] at run
    cases Result.ok_injective run
    simp only [eq_self, ite_true, List.append_nil, List.foldl_nil, true_and]
    exact ⟨⟨⟨[], by simp⟩, ⟨[], by simp⟩, Nat.le_refl _⟩, fun _ => trivial⟩
  · have check : (src != dst) = true := by
      simpa using (fun h : src.val = dst.val => same (UScalar.eq_of_val_eq h))
    simp only [mach.emit_reg_copy_if_needed, check, ite_true] at run
    obtain ⟨ops, _, extended⟩ := emit_hot_append hot run
    refine ⟨?_, extended, fun m => ?_⟩
    · simpa only [same, ite_false] using ops
    · simp only [same, ite_false, List.foldl_cons, List.foldl_nil, effOp, MState.set, Function.update_self]

/-- The register arithmetic path uses the selected work register and preserves operand order.
    The work register may alias the left operand, or be a separate destination or scratch. -/
theorem sel_arith_i64_reg
    {s leftRead bothRead computed : mach.Sel} {ins : ssa.SsaInstr} {op : mach.AluOp}
    {dst lhs rhs : ssa.ValId} {d l r : mach.MLoc} {work right : U8} {distinct same : Bool}
    (td : mach.vtype s dst = ok .I64)
    (tl : mach.vtype s lhs = ok .I64)
    (tr : mach.vtype s rhs = ok .I64)
    (ld : mach.vloc s dst = ok (.Ok d))
    (ll : mach.vloc s lhs = ok (.Ok l))
    (lr : mach.vloc s rhs = ok (.Ok r))
    (nonconst : mach.folded_arith_operand s.f s.plan.consts.deref ins op = ok none)
    (ne : core.cmp.PartialEq.ne.trait_default ssa.ValId.Insts.CoreCmpPartialEqValId lhs rhs = ok distinct)
    (noRhsReuse : mach.add_in_place_rhs op d r distinct = ok none)
    (eq : ssa.ValId.Insts.CoreCmpPartialEqValId.eq lhs rhs = ok same)
    (workReg : mach.arithmetic_work_reg d r same s.ri.s1 = ok work)
    (getLeft : mach.get_into s lhs work = ok (.Ok (), leftRead))
    (getRight : mach.get leftRead rhs s.ri.s0 = ok (.Ok right, bothRead))
    (hot : bothRead.in_cold = false)
    (emit : mach.emit bothRead (.AluRR op work right) = ok computed) :
    mach.sel_arith_i64 s ins op dst lhs rhs none = mach.put computed dst work ∧
      computed.ops.val = bothRead.ops.val ++ [.AluRR op work right] ∧
      ∀ m : MState, (effOp (.AluRR op work right) m).regs work.val =
        aluVal op (m.regs work.val) (m.regs right.val) := by
  refine ⟨?_, (emit_hot_append hot emit).1, ?_⟩
  · have alu : mach.i64_register_arithmetic op work right false = ok (.AluRR op work right) := by
      cases op <;> rfl
    simp only [mach.sel_arith_i64, td, tl, tr, bind_ok, mach.require, decide_true, ite_true,
      ssa.ValType.Insts.CoreCmpPartialEqValType.eq, core.result.Result.Insts.CoreOpsTry.branch,
      ld, ll, lr, nonconst, ne, noRhsReuse, eq, workReg, getLeft, mach.emit_i64_overflow]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
    rw [bind_ok]
    change Std.bind (mach.get leftRead rhs s.ri.s0) _ = _
    rw [getRight, bind_ok]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue right)) _ = _
    rw [bind_ok]
    change Std.bind (mach.i64_register_arithmetic op work right false) _ = _
    rw [alu, bind_ok, emit, bind_ok]
  · intro m
    simp only [effOp, BeamcProofs.Sim.effAluRR, BeamcProofs.Sim.effAluRR3, MState.alu_regs, MState.alu_mem,
      MState.setFlags, MState.set, Function.update_self]

/-- The I64 sub and mul constructors enter the wrapping integer selector. -/
theorem sel_instr_sub_mul_i64 {s : mach.Sel} {dst lhs rhs : ssa.ValId} (mul : Bool)
    (td : mach.vtype s dst = ok .I64) :
    let ins := if mul then ssa.SsaInstr.Mul dst lhs rhs none else .Sub dst lhs rhs none
    let op := if mul then mach.AluOp.Mul else .Sub
    mach.sel_instr s ins = mach.sel_arith_i64 s ins op dst lhs rhs none := by
  cases mul <;> simp only [Bool.false_eq_true, ite_false, ite_true, mach.sel_instr, td, bind_ok]

/-- An unfused register comparison leaves the two inputs in the flags used by SetCC. -/
theorem emit_compare_reg {s leftRead bothRead compared : mach.Sel}
    {dst lhs rhs : ssa.ValId} {left right : U8} {context : U32} (lt : Bool)
    (noWeb : mach.bs_test_ctx s.webs (if lt then .CmpLt dst lhs rhs else .CmpEq dst lhs rhs) =
      ok (core.num.U32.MAX, context))
    (nonconst : mach.folded_operand s.f s.plan.consts.deref
      (if lt then .CmpLt dst lhs rhs else .CmpEq dst lhs rhs) = ok none)
    (readLeft : mach.get s lhs s.ri.s1 = ok (.Ok left, leftRead))
    (readRight : mach.get leftRead rhs s.ri.s0 = ok (.Ok right, bothRead))
    (hot : bothRead.in_cold = false)
    (emit : mach.emit bothRead (.CmpRR left right) = ok compared) :
    mach.emit_compare s (if lt then .CmpLt dst lhs rhs else .CmpEq dst lhs rhs) =
      ok (.Ok (if lt then .Lt else .Eq), compared) ∧
      compared.ops.val = bothRead.ops.val ++ [.CmpRR left right] ∧
      ∀ m : MState, (effOp (.CmpRR left right) m).condition (if lt then .Lt else .Eq) =
        cmpCond (if lt then .Lt else .Eq) (m.regs left.val) (m.regs right.val) := by
  refine ⟨?_, (emit_hot_append hot emit).1, ?_⟩
  · cases lt <;> simp only [Bool.false_eq_true, ite_false, ite_true] at noWeb nonconst ⊢
    all_goals
      simp only [mach.emit_compare, noWeb, bind_ok, nonconst, readLeft, core.result.Result.Insts.CoreOpsTry.branch]
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue left)) _ = _
      rw [bind_ok]
      change Std.bind (mach.get leftRead rhs s.ri.s0) _ = _
      rw [readRight, bind_ok]
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue right)) _ = _
      rw [bind_ok]
      change Std.bind (mach.emit bothRead (.CmpRR left right)) _ = _
      rw [emit, bind_ok]
  · intro m
    cases lt <;> rfl

/-- A raw I64 comparison takes the production flag-setting path. -/
theorem sel_instr_cmp_i64 {s compared out : mach.Sel} {dst lhs rhs : ssa.ValId}
    {cc : mach.Cond} (lt : Bool)
    (tl : mach.vtype s lhs = ok .I64)
    (tr : mach.vtype s rhs = ok .I64)
    (compare : mach.emit_compare s (if lt then .CmpLt dst lhs rhs else .CmpEq dst lhs rhs) =
      ok (.Ok cc, compared))
    (hot : compared.in_cold = false)
    (emit : mach.emit compared (.SetCC cc s.ri.s0) = ok out) :
    mach.sel_instr s (if lt then .CmpLt dst lhs rhs else .CmpEq dst lhs rhs) =
      mach.finish_bool out dst s.ri.s0 ∧
      out.ops.val = compared.ops.val ++ [.SetCC cc s.ri.s0] := by
  refine ⟨?_, (emit_hot_append hot emit).1⟩
  have notFloat : ssa.ValType.Insts.CoreCmpPartialEqValType.eq .I64 .F64 = ok false := by
    simp [ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant]
  have notTerm : ssa.ValType.Insts.CoreCmpPartialEqValType.eq .I64 .Term = ok false := by
    simp [ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant]
  cases lt <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, mach.sel_instr, mach.sel_cmp, tl, tr,
      notFloat, notTerm, bind_ok, Bool.false_eq_true, ite_false,
      mach.emit_bool_cmp] at compare ⊢
  all_goals
    rw [compare, bind_ok]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue cc)) _ = _
    rw [bind_ok]
    change Std.bind (mach.emit compared (.SetCC cc s.ri.s0)) _ = _
    rw [emit, bind_ok]

end BeamcProofs.Mach.SelectRefinement
