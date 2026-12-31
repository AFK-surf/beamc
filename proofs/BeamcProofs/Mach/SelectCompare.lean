import BeamcProofs.Mach.SelectFragments

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState machLTS effOp)
open BeamcProofs.Spec.Mach (Star)

/-- The unfused scalar comparison tests two loaded I64 words, writes a
    Boolean result, and reaches the exact end of the emitted suffix. -/
theorem sel_instr_cmp_eq_i64
    {s leftRead read flags tested out : mach.Sel} {dst lhs rhs : ssa.ValId}
    {a b : U8} {place : mach.MLoc}
    (lhsType : mach.vtype s lhs = ok .I64) (rhsType : mach.vtype s rhs = ok .I64)
    (bitstring : mach.bs_test_ctx s.webs (.CmpEq dst lhs rhs) = ok (core.num.U32.MAX, 0#u32))
    (unfolded : mach.folded_operand s.f s.plan.consts.deref (.CmpEq dst lhs rhs) = ok none)
    (getLeft : mach.get s lhs s.ri.s1 = ok (.Ok a, leftRead))
    (getRight : mach.get leftRead rhs s.ri.s0 = ok (.Ok b, read))
    (compare : mach.emit read (.CmpRR a b) = ok flags)
    (condition : mach.emit flags (.SetCC .Eq s.ri.s0) = ok tested)
    (output : mach.vtype tested dst = ok .Bool)
    (location : mach.vloc tested dst = ok (.Ok place))
    (write : mach.put tested dst s.ri.s0 = ok (.Ok (), out)) (hot : read.in_cold = false) :
    let ops := [.CmpRR a b, .SetCC .Eq s.ri.s0] ++ putOps place tested.ri.sp s.ri.s0
    mach.sel_instr s (.CmpEq dst lhs rhs) = ok (.Ok (), out) ∧
      out.ops.val = read.ops.val ++ ops ∧ out.in_cold = false ∧
      ∀ m : MState, m.pc = read.ops.val.length → FragmentFallsThrough m ops →
        Star (machLTS out.ops.val) m [] (fragmentState m ops) ∧
          (fragmentState m ops).pc = out.ops.val.length := by
  obtain ⟨cmpRows, cmpHot, _⟩ := emit_hot_append hot compare
  obtain ⟨setRows, setHot, _⟩ := emit_hot_append cmpHot condition
  have rows := put_hot_append setHot location write
  rw [setRows, cmpRows] at rows
  have exactRows : out.ops.val = read.ops.val ++
      ([.CmpRR a b, .SetCC .Eq s.ri.s0] ++ putOps place tested.ri.sp s.ri.s0) := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using rows
  refine ⟨?_, exactRows, put_hot_mode setHot location write, fun _ pc valid =>
    fallthrough_emitted_suffix exactRows pc valid⟩
  simp [mach.sel_instr, mach.sel_cmp, lhsType, rhsType, mach.emit_bool_cmp, mach.emit_compare,
    bitstring, unfolded, getLeft, getRight, compare, condition, mach.finish_bool, output, write,
    ssa.ValType.Insts.CoreCmpPartialEqValType.eq, ssa.ValType.read_discriminant, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

theorem cmp_eq_register_value (m : MState) (a b dst : U8) :
    (fragmentState m [.CmpRR a b, .SetCC .Eq dst]).regs dst.val =
      BeamcProofs.Sim.boolWord (decide (m.regs a.val = m.regs b.val)) := by
  simp [fragmentState, effOp, MState.condition, MState.adv, MState.setFlags,
    MState.set, BeamcProofs.Sim.effCmp, BeamcProofs.Sim.cmpCond]

end BeamcProofs.Mach.SelectRefinement
