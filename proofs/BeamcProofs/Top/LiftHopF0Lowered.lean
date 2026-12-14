/-
**What the eight F0 opcodes lower to (C3, narrow closure; `test_heap` P2).** `f0_lowered` classifies
`LiftGuard.lowerSource` on an F0 instruction: under the allowlist every module projects through the
reference front end (`f0_extended_none`: the extended decoders never decode an F0 opcode), and each
opcode lowers to exactly one reference instruction. One helper per opcode.
-/
import BeamcProofs.Top.LiftHopF0

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open private lowerSingle inert callExt arguments from BeamcProofs.Frontend.DecodeInstructions
open private decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-- The extended decoders (`.guard` / `.data` / `.select` / `.raise` / `.trim`) never decode an
F0 opcode. -/
theorem f0_extended_none {ctx : Frontend.Context} {ins : beamc_core.beam.BeamInstr}
    (member : ins.opcode.val ∈ LiftF0Rows.F0Opcodes) :
    LiftGuard.decodeTypeGuard ctx ins = none ∧ LiftGuard.decodeData ctx ins = none ∧
      LiftGuard.decodeSelect ctx ins = none ∧ LiftGuard.decodeRaise ctx ins = none ∧
      LiftGuard.decodeTrim ins = none := by
  simp only [LiftF0Rows.F0Opcodes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [LiftGuard.decodeTypeGuard, decodeTypeGuardKind, LiftGuard.decodeData, LiftGuard.decodeSelect,
      LiftGuard.decodeRaise, LiftGuard.decodeTrim, h]

/-- `lowerSource` of an instruction whose reference lowering succeeds. -/
theorem lowerSource_of_reference {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    LiftGuard.lowerSource ctx pc ins = some (is.map .reference) := by
  simp [LiftGuard.lowerSource, ref]

/-- On an F0 opcode, `lowerSource` succeeds only through the reference lowering. -/
theorem f0_lowered_reference {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {l : List LiftGuard.SourceInstruction} (member : ins.opcode.val ∈ LiftF0Rows.F0Opcodes)
    (lowered : LiftGuard.lowerSource ctx pc ins = some l) :
    ∃ is, Frontend.lowerInstruction ctx pc ins = some is ∧ l = is.map .reference := by
  obtain ⟨g, d, sel, r, t⟩ := f0_extended_none (ctx := ctx) member
  cases hl : Frontend.lowerInstruction ctx pc ins with
  | none => simp [LiftGuard.lowerSource, hl, g, d, sel, r, t] at lowered
  | some is =>
    simp only [LiftGuard.lowerSource, hl, Option.some.injEq] at lowered
    exact ⟨is, rfl, lowered.symm⟩

theorem lowered_label {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 1 ∨ ins.opcode.val = 3 ∨ ins.opcode.val = 153)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) : is = [.jump (pc + 1)] := by
  rcases op with op | op | op <;>
  · simp only [Frontend.lowerInstruction, op] at ref
    generalize ins.args.val = args at ref
    simp only [lowerSingle, inert] at ref
    split at ref <;> simp_all

theorem lowered_func_info {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 2)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    is = [.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil)] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref
  simp only [lowerSingle] at ref
  split at ref <;> simp_all

theorem lowered_return {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 19)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ins.args.val = [] ∧ is = [.ret (.reg 0)] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref ⊢
  simp only [lowerSingle] at ref
  split at ref <;> simp_all

theorem lowered_move {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 64)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ a b src dst, ins.args.val = [a, b] ∧ ctx.src a = some src ∧
      Frontend.register b = some dst ∧ is = [.exec .move [src] [dst]] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref ⊢
  simp only [lowerSingle] at ref
  split at ref
  · rename_i a b
    cases hs : ctx.src a <;> cases hr : Frontend.register b <;> simp_all
  · simp at ref

theorem lowered_call_ext_only {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 78)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ n i m f, ins.args.val = [.Unsigned n, .Unsigned i] ∧ ctx.import i.val = some (m, f, n.val) ∧
      n.val ≤ 255 ∧ is = [.callExt m f ((List.range n.val).map FullBeam.Src.reg) .tail] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref ⊢
  simp only [lowerSingle, callExt, arguments] at ref
  split at ref
  · rename_i n i
    cases hi : ctx.import i.val with
    | none => simp_all
    | some e =>
      obtain ⟨m, f, k⟩ := e
      by_cases hk : n.val = k <;> by_cases hb : k ≤ 255 <;> simp_all
  · simp at ref

theorem lowered_test_heap {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {is : List FullBeam.Instr} (op : ins.opcode.val = 16)
    (ref : Frontend.lowerInstruction ctx pc ins = some is) :
    ∃ heap live w, ins.args.val = [heap, .Unsigned live] ∧ Frontend.heapNeed heap = some w ∧
      is = [.exec (.gcSafepoint w) [] []] := by
  simp only [Frontend.lowerInstruction, op] at ref
  generalize ins.args.val = args at ref ⊢
  simp only [lowerSingle] at ref
  split at ref
  · rename_i heap live
    cases hn : Frontend.heapNeed heap <;> simp_all
  · simp at ref

/-- **What an F0 instruction lowers to (C3's classification).** -/
theorem f0_lowered {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {l : List LiftGuard.SourceInstruction}
    (f0 : LiftF0Rows.F0Instr ins) (lowered : LiftGuard.lowerSource ctx pc ins = some l) :
    (ins.opcode.val ∈ [1, 3, 153] ∧ l = [.reference (.jump (pc + 1))]) ∨
    (ins.opcode.val = 2 ∧ l = [.reference (.raise .error (.lit (.atom atomFunctionClause)) (.lit .nil))]) ∨
    (ins.opcode.val = 19 ∧ ins.args.val = [] ∧ l = [.reference (.ret (.reg 0))]) ∨
    (ins.opcode.val = 64 ∧ ∃ a b src dst, ins.args.val = [a, b] ∧ ctx.src a = some src ∧
      Frontend.register b = some dst ∧ l = [.reference (.exec .move [src] [dst])]) ∨
    (ins.opcode.val = 78 ∧ ∃ n i m f, ins.args.val = [.Unsigned n, .Unsigned i] ∧
      ctx.import i.val = some (m, f, n.val) ∧ n.val ≤ 255 ∧
      l = [.reference (.callExt m f ((List.range n.val).map FullBeam.Src.reg) .tail)]) ∨
    (ins.opcode.val = 16 ∧ ∃ heap live w, ins.args.val = [heap, .Unsigned live] ∧
      Frontend.heapNeed heap = some w ∧ l = [.reference (.exec (.gcSafepoint w) [] [])]) := by
  obtain ⟨is, ref, rfl⟩ := f0_lowered_reference f0.1 lowered
  have member := f0.1
  simp only [LiftF0Rows.F0Opcodes, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h
  · exact .inl ⟨by simp [h], by rw [lowered_label (.inl h) ref]; rfl⟩
  · exact .inr (.inl ⟨h, by rw [lowered_func_info h ref]; rfl⟩)
  · exact .inl ⟨by simp [h], by rw [lowered_label (.inr (.inl h)) ref]; rfl⟩
  · obtain ⟨args, rfl⟩ := lowered_return h ref
    exact .inr (.inr (.inl ⟨h, args, rfl⟩))
  · obtain ⟨a, b, src, dst, args, hs, hd, rfl⟩ := lowered_move h ref
    exact .inr (.inr (.inr (.inl ⟨h, a, b, src, dst, args, hs, hd, rfl⟩)))
  · obtain ⟨n, i, m, f, args, hi, hn, rfl⟩ := lowered_call_ext_only h ref
    exact .inr (.inr (.inr (.inr (.inl ⟨h, n, i, m, f, args, hi, hn, rfl⟩))))
  · exact .inl ⟨by simp [h], by rw [lowered_label (.inr (.inr h)) ref]; rfl⟩
  · obtain ⟨heap, live, w, args, need, rfl⟩ := lowered_test_heap h ref
    exact .inr (.inr (.inr (.inr (.inr ⟨h, heap, live, w, args, need, rfl⟩))))

open FullMachine in
/-- The source image of a GC safepoint is the safepoint itself: record resolution, closure-name
canonicalization and the closure tail fold leave it unchanged. -/
theorem image_gcSafepoint {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {real : RealLift core}
    {point : Point} {w : Nat} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real point (.reference (.exec (.gcSafepoint w) [] [])) instruction) :
    instruction = .reference (.exec (.gcSafepoint w) [] []) := by
  rw [image]
  simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
    LiftSourceNames.canonicalPrimitive, LiftSourceNames.resolveRecords]

end BeamcProofs.Top.LiftHopGeneric
