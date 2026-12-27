import BeamcProofs.Opt.Extracted.CoreToFullSsaExtRows

/-!
# Rows of `programExt`: receive

These lemmas cover the rows of `RecvPeek`, `RecvWait` and `CheckTimeout`. A
wait resumes along the edge of the `Jump` that ends its block. `bodyExt` passes
that edge only to the last instruction of the block, so a wait in any other
position is not translated (`instrExt_recvWait_noResume`).
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa

/-! ## Peek -/

theorem instrExt_recvPeek {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {msg flag : ssa.ValId}
    (term : f.val_types.val[msg.val]? = some .Term) (bool : f.val_types.val[flag.val]? = some .Bool) :
    instrExt names f base entry (.RecvPeek msg flag) link resume =
      some (.ext (.recvPeek (slot entry msg) (slot entry flag))) := by
  simp [instrExt, callEdge, instr, term, bool]

/-- A peek takes in what the runtime has fetched, then writes the current message, if any, and whether there is one. -/
theorem exec_recvPeek (runtime : Runtime World) (p : Program) (s : State World) (message flag : Nat) :
    exec runtime p s (.ext (.recvPeek message flag)) =
      let process := runtime.lookIn s.process
      let peeked := process.mailbox.peek
      let regs : RegFile := fun slot =>
        if message = slot then peeked.map (·.value) else s.frame.regs slot
      .next [] { s.advance.withRegs (regs.write flag (.bool peeked.isSome)) with
        process := { process with mailbox := process.mailbox.setPeeked peeked } } := rfl

/-! ## Wait -/

theorem instrExt_recvWait {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {duration : ssa.ValId} {timedOut : ssa.BlockId}
    {expired resume : Edge} (timeoutEdge : edge f base entry timedOut [] = some expired) :
    instrExt names f base entry (.RecvWait (some duration) (some timedOut)) link (some resume) =
      some (.ext (.recvWait (operand entry duration) expired.target resume)) := by
  simp [instrExt, callEdge, instr, timeoutEdge]

theorem instrExt_recvWaitForever {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Edge} :
    instrExt names f base entry (.RecvWait none none) link (some resume) =
      some (.ext (.recvWaitForever resume)) := by
  simp [instrExt, callEdge, instr]

/-- A wait without a resume edge, one that does not end a block with a `Jump`,
is not translated. -/
theorem instrExt_recvWait_noResume {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {duration : Option ssa.ValId}
    {timedOut : Option ssa.BlockId} :
    instrExt names f base entry (.RecvWait duration timedOut) link none = none := by
  cases duration <;> cases timedOut <;> simp [instrExt, callEdge, instr]

/-- Only the last instruction of a body sees the resume edge. -/
theorem bodyExt_cons {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {i : ssa.SsaInstr}
    {rest : List ssa.SsaInstr} (nonempty : rest ≠ []) :
    bodyExt names f base entry link resume (i :: rest) = (do
      let row ← instrExt names f base entry i link none
      let rows ← bodyExt names f base entry link resume rest
      return row :: rows) := by
  cases rest with
  | nil => exact absurd rfl nonempty
  | cons => rfl

/-- A bounded wait reads its duration and runs the shared wait step. -/
theorem exec_recvWait (runtime : Runtime World) (p : Program) (s : State World)
    (duration : Operand) (timedOut : Nat) (resume : Edge) (value : FullVal)
    (read : duration.read s.frame.regs = some value) :
    exec runtime p s (.ext (.recvWait duration timedOut resume)) =
      execWait runtime s (waitValue runtime value) (some timedOut) resume := by
  simp [exec, execExt, read]

theorem exec_recvWaitForever (runtime : Runtime World) (p : Program) (s : State World)
    (resume : Edge) :
    exec runtime p s (.ext (.recvWaitForever resume)) =
      execWait runtime s (.atom runtime.infinityAtom) none resume := rfl

/-! ## Timeout check -/

theorem primExt_checkTimeout {names : ExtCtx} :
    primExt names .CheckTimeout = some .checkTimeout := rfl

/-- An uncaught timeout check is an extended primitive row. -/
theorem instrExt_checkTimeout {names : ExtCtx} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge}
    {dsts args : alloc.vec.Vec ssa.ValId} :
    instrExt names f base entry (.Prim dsts .CheckTimeout args none) link resume =
      some (.ext (.primitive .checkTimeout (args.val.map (operand entry))
        (dsts.val.map (slot entry)) none)) := by
  simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands, CoreToFullSsa.Internal.continuation,
    primitiveBlock, lowerPrimitive]

/-- A valid timeout passes without writing a register. -/
theorem exec_checkTimeout_valid (runtime : Runtime World) (p : Program) (s : State World)
    (arg : Operand) (failure : Option Nat) (value : FullVal)
    (read : arg.read s.frame.regs = some value) (valid : (timeoutValue runtime value).isSome) :
    exec runtime p s (.ext (.primitive .checkTimeout [arg] [] failure)) =
      .next [] { s.advance.withRegs s.frame.regs with process := s.process } := by
  simp [exec, execExt, execExtPrimitive, read, ExtPrim.eval, valid, bindResults]

/-- An invalid timeout ends the scan and raises the atom `timeout_value` when there is no failure edge. -/
theorem exec_checkTimeout_invalid (runtime : Runtime World) (p : Program) (s : State World)
    (arg : Operand) (value : FullVal)
    (read : arg.read s.frame.regs = some value) (invalid : timeoutValue runtime value = none) :
    exec runtime p s (.ext (.primitive .checkTimeout [arg] [] none)) =
      { s with process := { s.process with mailbox := s.process.mailbox.reset } }.raise
        ⟨.error, .atom runtime.timeoutValueAtom, .nil⟩ := by
  simp [exec, execExt, execExtPrimitive, read, ExtPrim.eval, invalid, TracedStep.prepend]
  cases { s with process := { s.process with mailbox := s.process.mailbox.reset } }.raise
    ⟨.error, .atom runtime.timeoutValueAtom, .nil⟩ <;> rfl

end BeamcProofs.Opt.Extracted.CoreToFullSsa
