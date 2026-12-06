import BeamcProofs.Mach.SelectArith

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState effOp effAluRR effAluRR3 effAluRI effAluRI3 aluVal)

/-- A primitive BIF with no bitstring web enters the real BIF selector. -/
theorem sel_instr_bif {s : mach.Sel} {dsts args : alloc.vec.Vec ssa.ValId}
    {operation : ssa.InlineBif} {modAtom funAtom : U32} {fail : Option ssa.BlockId}
    (noWeb : mach.bs_inline_web s (.Bif operation modAtom funAtom) args.deref dsts.deref =
      ok lower_rt.BS_WEB_NONE) :
    mach.sel_instr s (.Prim dsts (.Bif operation modAtom funAtom) args fail) =
      mach.sel_bif s dsts.deref operation modAtom funAtom args.deref fail := by
  have same : (lower_rt.BS_WEB_NONE != lower_rt.BS_WEB_NONE) = false := by simp
  simp only [mach.sel_instr, mach.sel_prim, noWeb, bind_ok, same, Bool.false_eq_true, ite_false]

/-- Successful bitwise fast paths are used by the production noncompact BIF selector.
    The dynamic path retains its original labels and exception edge. -/
theorem sel_bif_bitwise_fast {s fresh labels fast joined : mach.Sel}
    {dsts args : Slice ssa.ValId} {operation : ssa.InlineBif} {modAtom funAtom slow done : U32}
    {fail : Option ssa.BlockId} {dst : ssa.ValId}
    (bitwise : operation = .Band ∨ operation = .Bor ∨ operation = .Bxor)
    (flatten : s.compact_cold = false)
    (types : mach.inline_bif_types s.f.val_types.deref dsts args 2#usize = ok true)
    (slowLabel : mach.new_label s = ok (slow, fresh))
    (joinLabel : mach.new_label fresh = ok (done, labels))
    (output : dsts.index_usize 0#usize = ok dst)
    (body : mach.emit_bif_bitwise labels operation args dst slow = ok (.Ok (), fast))
    (join : mach.emit fast (.Label done) = ok joined) :
    mach.sel_bif s dsts operation modAtom funAtom args fail =
      mach.sel_bif_dynamic joined modAtom funAtom args dst fail (some (slow, done)) := by
  have fastRun : mach.bif_fast_path labels operation args dst slow = ok (.Ok true, fast) := by
    rcases bitwise with rfl | rfl | rfl <;>
      simp only [mach.bif_fast_path, body, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    all_goals
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
      rw [bind_ok]
  rcases bitwise with rfl | rfl | rfl <;>
    simp only [mach.sel_bif, types, bind_ok, mach.require, ite_true, flatten, Bool.false_eq_true,
      ite_false, slowLabel, core.result.Result.Insts.CoreOpsTry.branch]
  all_goals
    change Std.bind (mach.new_label fresh) _ = _
    rw [joinLabel, bind_ok]
    change Std.bind (dsts.index_usize 0#usize) _ = _
    rw [output, bind_ok, fastRun, bind_ok]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue true)) _ = _
    rw [bind_ok]
    simp only [ite_true, bind_ok, join]

/-- The tag repair after XOR sets the low tag bits in the same result register. -/
theorem emit_bif_xor_tag_hot {s out : mach.Sel} {reg : U8}
    (hot : s.in_cold = false) (run : mach.emit_bif_xor_tag s reg true = ok out) :
    out.ops.val = s.ops.val ++ [.AluRI .Or reg 15#i32] ∧
      ∀ m : MState, (effOp (.AluRI .Or reg 15#i32) m).regs reg.val = m.regs reg.val ||| 15 := by
  have emit : mach.emit s (.AluRI .Or reg 15#i32) = ok out := by
    simpa only [mach.emit_bif_xor_tag, ite_true] using run
  refine ⟨(emit_hot_append hot emit).1, fun m => ?_⟩
  simp only [effOp, effAluRI, effAluRI3, aluVal, MState.setFlags, MState.set, Function.update_self]
  rfl

/-- The production BAND path keeps the computed AND value while checking its low tag. -/
theorem emit_bif_band {s left both value snapshot masked checked guarded copied out : mach.Sel}
    {args : Slice ssa.ValId} {lhs rhs dst : ssa.ValId} {right result : U8} {slow : U32}
    (lhsAt : args.index_usize 0#usize = ok lhs) (rhsAt : args.index_usize 1#usize = ok rhs)
    (readLhs : mach.get_into s lhs s.ri.s0 = ok (.Ok (), left))
    (readRhs : mach.get left rhs s.ri.s1 = ok (.Ok right, both))
    (combine : mach.emit both (.AluRR .And s.ri.s0 right) = ok value)
    (copy : mach.emit value (.MovRR s.ri.s1 s.ri.s0) = ok snapshot)
    (mask : mach.emit snapshot (.AluRI .And s.ri.s1 15#i32) = ok masked)
    (compare : mach.emit masked (.CmpRI s.ri.s1 15#i32) = ok checked)
    (guard : mach.emit checked (.Jcc .Ne slow) = ok guarded)
    (register : mach.dst_reg guarded dst s.ri.s0 = ok (.Ok result))
    (putCopy : mach.emit_reg_copy_if_needed guarded s.ri.s0 result = ok copied)
    (put : mach.put copied dst result = ok (.Ok (), out))
    (hot : both.in_cold = false) :
    mach.emit_bif_bitwise s .Band args dst slow = ok (.Ok (), out) ∧
      value.ops.val = both.ops.val ++ [.AluRR .And s.ri.s0 right] ∧
      ∀ m : MState, (effOp (.AluRR .And s.ri.s0 right) m).regs s.ri.s0.val =
        m.regs s.ri.s0.val &&& m.regs right.val := by
  refine ⟨?_, (emit_hot_append hot combine).1, fun m => ?_⟩
  · have isBand : ssa.InlineBif.Insts.CoreCmpPartialEqInlineBif.eq .Band .Band = ok true := by
      simp [ssa.InlineBif.Insts.CoreCmpPartialEqInlineBif.eq]
    simp only [mach.emit_bif_bitwise, lhsAt, bind_ok, readLhs, core.result.Result.Insts.CoreOpsTry.branch]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
    rw [bind_ok]
    simp only [rhsAt, bind_ok, readRhs]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue right)) _ = _
    rw [bind_ok]
    simp only [combine, isBand, bind_ok, ite_true, copy, mask, compare, guard, register]
    rw [putCopy, bind_ok]
    rw [put, bind_ok]
    change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
    rw [bind_ok]
  · simp only [effOp, effAluRR, effAluRR3, aluVal, MState.setFlags, MState.set, Function.update_self]

/-- BOR and BXOR check the shared tag, then reload the operands for the data operation. -/
theorem emit_bif_or_xor
    {s left both tested masked checked guarded reread ready computed tagged copied out : mach.Sel}
    {args : Slice ssa.ValId} {lhs rhs dst : ssa.ValId} {right right' result : U8} {slow : U32}
    (xor : Bool)
    (lhsAt : args.index_usize 0#usize = ok lhs) (rhsAt : args.index_usize 1#usize = ok rhs)
    (readLhs : mach.get_into s lhs s.ri.s0 = ok (.Ok (), left))
    (readRhs : mach.get left rhs s.ri.s1 = ok (.Ok right, both))
    (shared : mach.emit both (.AluRR .And s.ri.s0 right) = ok tested)
    (mask : mach.emit tested (.AluRI .And s.ri.s0 15#i32) = ok masked)
    (compare : mach.emit masked (.CmpRI s.ri.s0 15#i32) = ok checked)
    (guard : mach.emit checked (.Jcc .Ne slow) = ok guarded)
    (reloadLhs : mach.get_into guarded lhs s.ri.s0 = ok (.Ok (), reread))
    (reloadRhs : mach.get reread rhs s.ri.s1 = ok (.Ok right', ready))
    (combine : mach.emit ready (.AluRR (if xor then .Xor else .Or) s.ri.s0 right') = ok computed)
    (tag : mach.emit_bif_xor_tag computed s.ri.s0 xor = ok tagged)
    (register : mach.dst_reg tagged dst s.ri.s0 = ok (.Ok result))
    (copy : mach.emit_reg_copy_if_needed tagged s.ri.s0 result = ok copied)
    (put : mach.put copied dst result = ok (.Ok (), out))
    (hot : ready.in_cold = false) :
    mach.emit_bif_bitwise s (if xor then .Bxor else .Bor) args dst slow = ok (.Ok (), out) ∧
      computed.ops.val = ready.ops.val ++ [.AluRR (if xor then .Xor else .Or) s.ri.s0 right'] ∧
      ∀ m : MState,
        (effOp (.AluRR (if xor then .Xor else .Or) s.ri.s0 right') m).regs s.ri.s0.val =
          if xor then m.regs s.ri.s0.val ^^^ m.regs right'.val
          else m.regs s.ri.s0.val ||| m.regs right'.val := by
  refine ⟨?_, (emit_hot_append hot combine).1, ?_⟩
  · have notBand : ssa.InlineBif.Insts.CoreCmpPartialEqInlineBif.eq
        (if xor then .Bxor else .Bor) .Band = ok false := by
      cases xor <;> simp [ssa.InlineBif.Insts.CoreCmpPartialEqInlineBif.eq, read_discriminant,
        ssa.InlineBif.read_discriminant]
    have isXor : ssa.InlineBif.Insts.CoreCmpPartialEqInlineBif.eq
        (if xor then .Bxor else .Bor) .Bxor = ok xor := by
      cases xor <;> simp [ssa.InlineBif.Insts.CoreCmpPartialEqInlineBif.eq, read_discriminant,
        ssa.InlineBif.read_discriminant]
    cases xor <;> simp only [Bool.false_eq_true, ite_false, ite_true] at combine notBand isXor ⊢
    all_goals
      simp only [mach.emit_bif_bitwise, lhsAt, bind_ok, readLhs, core.result.Result.Insts.CoreOpsTry.branch]
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
      rw [bind_ok]
      simp only [rhsAt, bind_ok, readRhs]
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue right)) _ = _
      rw [bind_ok]
      simp only [shared, notBand, bind_ok, Bool.false_eq_true, ite_false,
        mask, compare, guard, reloadLhs]
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
      rw [bind_ok]
      rw [reloadRhs, bind_ok]
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue right')) _ = _
      rw [bind_ok]
      simp only [combine, isXor, bind_ok, tag, register]
      rw [copy, bind_ok, put, bind_ok]
      change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue ())) _ = _
      rw [bind_ok]
  · intro m
    cases xor <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, effOp, effAluRR, effAluRR3,
        aluVal, MState.setFlags, MState.set, Function.update_self]

end BeamcProofs.Mach.SelectRefinement
