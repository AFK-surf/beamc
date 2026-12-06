import BeamcProofs.Mach.SelectArith
import BeamcProofs.Mach.SelectFragments
import BeamcProofs.Sim.SsaToMach.Fixnum

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState machLTS effOp effAluRI effAluRI3 aluVal)
open BeamcProofs.Spec.Mach (Star)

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

private theorem copy_hot
    {s out : mach.Sel} {src dst : U8} (hot : s.in_cold = false)
    (run : mach.emit_reg_copy_if_needed s src dst = ok out) :
    out.ops.val = s.ops.val ++ registerCopyOps src dst ∧ out.in_cold = false := by
  obtain ⟨rows, _, _⟩ := emit_reg_copy_if_needed_hot hot run
  refine ⟨rows, ?_⟩
  unfold mach.emit_reg_copy_if_needed at run
  split at run
  · exact (emit_hot_append hot run).2.1
  · cases Result.ok_injective run
    exact hot

private def tagRepair (xor : Bool) (reg : U8) : List mach.MachOp :=
  if xor then [.AluRI .Or reg 15#i32] else []

private theorem tag_hot {s out : mach.Sel} {xor : Bool} {reg : U8}
    (hot : s.in_cold = false) (run : mach.emit_bif_xor_tag s reg xor = ok out) :
    out.ops.val = s.ops.val ++ tagRepair xor reg ∧ out.in_cold = false := by
  cases xor
  · simp only [mach.emit_bif_xor_tag, Bool.false_eq_true, ite_false] at run
    cases Result.ok_injective run
    exact ⟨by simp [tagRepair], hot⟩
  · simp only [mach.emit_bif_xor_tag, ite_true] at run
    exact ⟨(emit_hot_append hot run).1, (emit_hot_append hot run).2.1⟩

def bandSuffix (s0 s1 right result : U8) (slow : U32) (write : List mach.MachOp) :
    List mach.MachOp :=
  [.AluRR .And s0 right, .MovRR s1 s0, .AluRI .And s1 15#i32,
    .CmpRI s1 15#i32, .Jcc .Ne slow] ++ registerCopyOps s0 result ++ write

def orXorSuffix (xor : Bool) (s0 right right' result : U8) (slow : U32)
    (reload write : List mach.MachOp) : List mach.MachOp :=
  [.AluRR .And s0 right, .AluRI .And s0 15#i32, .CmpRI s0 15#i32, .Jcc .Ne slow] ++
    reload ++ [.AluRR (if xor then .Xor else .Or) s0 right'] ++
    tagRepair xor s0 ++ registerCopyOps s0 result ++ write

/-- The production BAND path keeps the computed AND value while checking its low tag. -/
theorem emit_bif_band {s left both value snapshot masked checked guarded copied out : mach.Sel}
    {args : Slice ssa.ValId} {lhs rhs dst : ssa.ValId} {right result : U8} {slow : U32}
    {place : mach.MLoc}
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
    (loc : mach.vloc copied dst = ok (.Ok place))
    (put : mach.put copied dst result = ok (.Ok (), out))
    (hot : both.in_cold = false) :
    let suffix := bandSuffix s.ri.s0 s.ri.s1 right result slow (putOps place copied.ri.sp result)
    mach.emit_bif_bitwise s .Band args dst slow = ok (.Ok (), out) ∧
      out.ops.val = both.ops.val ++ suffix ∧
      ∀ m : MState, m.pc = both.ops.val.length → FragmentFallsThrough m suffix →
        Star (machLTS out.ops.val) m [] (fragmentState m suffix) ∧
          (fragmentState m suffix).pc = out.ops.val.length := by
  obtain ⟨valOps, valHot, _⟩ := emit_hot_append hot combine
  obtain ⟨saveOps, saveHot, _⟩ := emit_hot_append valHot copy
  obtain ⟨maskOps, maskHot, _⟩ := emit_hot_append saveHot mask
  obtain ⟨cmpOps, cmpHot, _⟩ := emit_hot_append maskHot compare
  obtain ⟨guardOps, guardHot, _⟩ := emit_hot_append cmpHot guard
  obtain ⟨copyOps, copyHot⟩ := copy_hot guardHot putCopy
  have rows : out.ops.val = both.ops.val ++
      bandSuffix s.ri.s0 s.ri.s1 right result slow (putOps place copied.ri.sp result) := by
    rw [put_hot_append copyHot loc put, copyOps, guardOps, cmpOps, maskOps, saveOps, valOps]
    simp [bandSuffix, List.append_assoc]
  refine ⟨?_, rows, ?_⟩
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
  · intro m pc valid
    obtain ⟨steps, atEnd⟩ := fallthrough_fragment (rest := []) (by simpa using rows) pc valid
    exact ⟨steps, by simpa [rows] using atEnd⟩

/-- BOR and BXOR check the shared tag, then reload the operands for the data operation. -/
theorem emit_bif_or_xor
    {s left both tested masked checked guarded reread ready computed tagged copied out : mach.Sel}
    {args : Slice ssa.ValId} {lhs rhs dst : ssa.ValId} {right right' result : U8} {slow : U32}
    {place : mach.MLoc} {reload : List mach.MachOp}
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
    (loc : mach.vloc copied dst = ok (.Ok place))
    (put : mach.put copied dst result = ok (.Ok (), out))
    (reloadOps : ready.ops.val = guarded.ops.val ++ reload)
    (hot : both.in_cold = false) (readyHot : ready.in_cold = false) :
    let suffix := orXorSuffix xor s.ri.s0 right right' result slow reload
      (putOps place copied.ri.sp result)
    mach.emit_bif_bitwise s (if xor then .Bxor else .Bor) args dst slow = ok (.Ok (), out) ∧
      out.ops.val = both.ops.val ++ suffix ∧
      ∀ m : MState, m.pc = both.ops.val.length → FragmentFallsThrough m suffix →
        Star (machLTS out.ops.val) m [] (fragmentState m suffix) ∧
          (fragmentState m suffix).pc = out.ops.val.length := by
  obtain ⟨andOps, andHot, _⟩ := emit_hot_append hot shared
  obtain ⟨maskOps, maskHot, _⟩ := emit_hot_append andHot mask
  obtain ⟨cmpOps, cmpHot, _⟩ := emit_hot_append maskHot compare
  obtain ⟨guardOps, _, _⟩ := emit_hot_append cmpHot guard
  obtain ⟨resultOps, resultHot, _⟩ := emit_hot_append readyHot combine
  obtain ⟨tagOps, tagHot⟩ := tag_hot resultHot tag
  obtain ⟨copyOps, copyHot⟩ := copy_hot tagHot copy
  have rows : out.ops.val = both.ops.val ++ orXorSuffix xor s.ri.s0 right right' result slow reload
      (putOps place copied.ri.sp result) := by
    rw [put_hot_append copyHot loc put, copyOps, tagOps, resultOps, reloadOps, guardOps, cmpOps, maskOps, andOps]
    simp [orXorSuffix, List.append_assoc]
  refine ⟨?_, rows, ?_⟩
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
  · intro m pc valid
    obtain ⟨steps, atEnd⟩ := fallthrough_fragment (rest := []) (by simpa using rows) pc valid
    exact ⟨steps, by simpa [rows] using atEnd⟩

open BeamcProofs.Sim (MState effOp effAluRI effAluRI3 effAluRR effAluRR3 effCmp aluVal aluFlags cmpCond)
open BeamcProofs.Sim.SsaToMach (taggedSmall tagged_small_band tagged_small_bor tagged_small_bxor)

private theorem small_tag_mask (x : BitVec 60) : taggedSmall x &&& 15#64 = 15#64 := by
  change (x ++ 15#4) &&& (0#60 ++ 15#4) = 0#60 ++ 15#4
  rw [BitVec.and_append, BitVec.and_zero, BitVec.and_self]

/-- Both production bitwise tag checks fall through on two tagged small
    operands. BAND checks a scratch copy and preserves the AND result. -/
theorem tagged_bitwise_guard (s0 s1 right result : U8) (slow : U32) (m : MState) (a b : BitVec 60)
    (lhsValue : m.regs s0.val = taggedSmall a) (rhsValue : m.regs right.val = taggedSmall b) :
    (fragmentState m ((bandSuffix s0 s1 right result slow []).take 4)).condition .Ne = some false ∧
    (fragmentState m ((orXorSuffix false s0 right right result slow [] []).take 3)).condition .Ne = some false := by
  constructor <;>
    simp [bandSuffix, orXorSuffix, fragmentState, effOp, effAluRI, effAluRI3, effAluRR, effAluRR3,
      effCmp, aluVal, MState.condition, MState.set, MState.setFlags, MState.adv, cmpCond,
      lhsValue, rhsValue, tagged_small_band, small_tag_mask]

/-- For the non-reloading BAND path the actual register copy leaves the
    selected result register holding the tagged AND value. -/
theorem tagged_band_result (s0 s1 right result : U8) (slow : U32) (m : MState) (a b : BitVec 60)
    (scratch : s1.val ≠ s0.val)
    (lhsValue : m.regs s0.val = taggedSmall a) (rhsValue : m.regs right.val = taggedSmall b) :
    (fragmentState m (bandSuffix s0 s1 right result slow [])).regs result.val =
      taggedSmall (a &&& b) := by
  by_cases same : s0 = result
  · subst result
    simp [bandSuffix, registerCopyOps, fragmentState, effOp, effAluRI, effAluRI3, effAluRR,
      effAluRR3, effCmp, aluVal, MState.set, MState.setFlags, MState.adv, Ne.symm scratch,
      lhsValue, rhsValue, tagged_small_band, Function.update]
  · simp [bandSuffix, registerCopyOps, fragmentState, effOp, effAluRI, effAluRI3, effAluRR,
      effAluRR3, effCmp, aluVal, MState.set, MState.setFlags, MState.adv, same, Ne.symm scratch,
      lhsValue, rhsValue, tagged_small_band, Function.update]

/-- The production OR/XOR data operation on reloaded tagged operands computes
    the tagged result, with the explicit low-tag repair after XOR. -/
theorem tagged_or_xor_result (xor : Bool) (s0 right : U8) (m : MState) (a b : BitVec 60)
    (lhsValue : m.regs s0.val = taggedSmall a) (rhsValue : m.regs right.val = taggedSmall b) :
    (fragmentState m ([.AluRR (if xor then .Xor else .Or) s0 right] ++
      if xor then [.AluRI .Or s0 15#i32] else [])).regs s0.val =
      taggedSmall (if xor then a ^^^ b else a ||| b) := by
  cases xor <;>
    simp [fragmentState, effOp, effAluRI, effAluRI3, effAluRR, effAluRR3, aluVal, MState.set,
      MState.setFlags, MState.adv, lhsValue, rhsValue, tagged_small_bor, tagged_small_bxor]

end BeamcProofs.Mach.SelectRefinement
