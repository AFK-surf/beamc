import BeamcProofs.Opt.Extracted.CoreToFullSsaExtRows

/-!
# Rows of `programExt`: receive

These lemmas cover the rows of `RecvPeek`, `RecvWait`, `CheckTimeout` and `RecvTimeout`. A
wait resumes along the edge of the `Jump` that ends its block. `bodyExt` passes
that edge only to the last instruction of the block, so a wait in any other
position is not translated (`instrExt_recvWait_noResume`).
-/

namespace BeamcProofs.Opt.Extracted.CoreToFullSsa

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open Spec FullMachine FullSsa

/-! ## Peek -/

theorem instrExt_recvPeek {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge} {msg flag : ssa.ValId}
    (term : f.val_types.val[msg.val]? = some .Term) (bool : f.val_types.val[flag.val]? = some .Bool) :
    instrExt names f base entry (.RecvPeek msg flag) link resume =
      some (.ext (.recvPeek (slot entry msg) (slot entry flag))) := by
  simp [instrExt, callEdge, instr, term, bool]

/-- A peek fetches the arrived messages, then writes the current message, if
any, and whether there is one. -/
theorem exec_recvPeek (runtime : Runtime World) (p : Program) (s : State World) (message flag : Nat) :
    exec runtime p s (.ext (.recvPeek message flag)) =
      peekFetched (s.fetchSignals runtime) message flag := rfl

/-! ## Wait -/

theorem instrExt_recvWait {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {duration : ssa.ValId} {timedOut : ssa.BlockId}
    {expired resume : Edge} (timeoutEdge : edge f base entry timedOut [] = some expired) :
    instrExt names f base entry (.RecvWait (some duration) (some timedOut)) link (some resume) =
      some (.ext (.recvWait (operand entry duration) expired.target resume)) := by
  simp [instrExt, callEdge, instr, timeoutEdge]

theorem instrExt_recvWaitForever {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Edge} :
    instrExt names f base entry (.RecvWait none none) link (some resume) =
      some (.ext (.recvWaitForever resume)) := by
  simp [instrExt, callEdge, instr]

/-- A wait without a resume edge, one that does not end a block with a `Jump`,
is not translated. -/
theorem instrExt_recvWait_noResume {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {duration : Option ssa.ValId}
    {timedOut : Option ssa.BlockId} :
    instrExt names f base entry (.RecvWait duration timedOut) link none = none := by
  cases duration <;> cases timedOut <;> simp [instrExt, callEdge, instr]

/-- Only the last instruction of a body sees the resume edge. -/
theorem bodyExt_cons {names : List String} {f : ssa.SsaFunction} {base : Nat}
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
      execWait runtime s value (some timedOut) resume := by
  simp [exec, execExt, read]

theorem exec_recvWaitForever (runtime : Runtime World) (p : Program) (s : State World)
    (resume : Edge) :
    exec runtime p s (.ext (.recvWaitForever resume)) =
      execWait runtime s (.atom runtime.infinityAtom) none resume := rfl

/-! ## Timeout check -/

theorem primExt_checkTimeout {names : List String} :
    primExt names .CheckTimeout = some .checkTimeout := rfl

/-- An uncaught timeout check is an extended primitive row. -/
theorem instrExt_checkTimeout {names : List String} {f : ssa.SsaFunction} {base : Nat}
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

/-- An invalid timeout raises `{timeout_value, Value}` when there is no failure edge. -/
theorem exec_checkTimeout_invalid (runtime : Runtime World) (p : Program) (s : State World)
    (arg : Operand) (value : FullVal)
    (read : arg.read s.frame.regs = some value) (invalid : timeoutValue runtime value = none) :
    exec runtime p s (.ext (.primitive .checkTimeout [arg] [] none)) =
      s.raise ⟨.error, .tuple [.atom runtime.timeoutValueAtom, value], .nil⟩ := by
  simp [exec, execExt, execExtPrimitive, read, ExtPrim.eval, invalid, TracedStep.prepend]
  cases s.raise ⟨.error, .tuple [.atom runtime.timeoutValueAtom, value], .nil⟩ <;> rfl

/-! ## Timeout -/

theorem primExt_recvTimeout {names : List String} :
    primExt names .RecvTimeout = some (.reference .recvTimeout) := rfl

/-- A receive timeout is the reference primitive `recvTimeout`, which resets the scan. -/
theorem instrExt_recvTimeout {names : List String} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Link} {resume : Option Edge}
    {dsts args : alloc.vec.Vec ssa.ValId} :
    instrExt names f base entry (.Prim dsts .RecvTimeout args none) link resume =
      some (.prim ⟨.recvTimeout, args.val.map (operand entry), dsts.val.map (slot entry), none⟩) := by
  simp [instrExt, callEdge, instr, prim, primExt, primitiveWithOperands, CoreToFullSsa.Internal.continuation,
    primitiveBlock, lowerPrimitive]

end BeamcProofs.Opt.Extracted.CoreToFullSsa
