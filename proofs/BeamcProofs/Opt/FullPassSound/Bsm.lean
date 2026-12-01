import BeamcProofs.Opt.FullPassSound.ReachingDefs

namespace BeamcProofs.Opt.FullPassSound.Bsm

open Spec FullMachine FullSsa

/-- A context carried around a loop already has a match cursor.
Restarting it yields the same reference and leaves the heap unchanged. -/
theorem start_reuses_context (runtime : Runtime World) (caller : Nat)
    (process : Process World) (address : Nat) (live : process.heap[address]?.isSome = true) :
    Prim.eval runtime caller process .bsStartMatch [.matchCtx address] =
      .values [.matchCtx address] process [] := by
  cases lookup : process.heap[address]? with
  | none => simp [lookup] at live
  | some ctx =>
    simp [Prim.eval]
    change (process.heap[address]?.map (address, ·)) ≠ none
    simp [lookup]

/-- The initial binary edge creates exactly one cursor, starting at bit
zero. Loop-carried contexts use the first lemma and need no allocation. -/
theorem start_on_bitstring (runtime : Runtime World) (caller : Nat)
    (process : Process World) (slice : BitSlice) :
    Prim.eval runtime caller process .bsStartMatch [.bitstring slice] =
      .values [.matchCtx process.heap.size] { process with heap := process.heap.push ⟨slice, 0⟩ } [] :=
  rfl

theorem reuse_header_context (runtime : Runtime World) (state : State World)
    (operand : Operand) (destination : Nat) (failure : Option Nat)
    (reads : operand.read state.frame.regs = some (.matchCtx address))
    (live : state.process.heap[address]?.isSome = true) :
    execPrim runtime state ⟨.bsStartMatch, [operand], [destination], failure⟩ =
      execPrim runtime state ⟨.move, [operand], [destination], none⟩ := by
  have start := start_reuses_context runtime state.currentModule state.process address live
  have arguments : [operand].mapM (Operand.read state.frame.regs) = some [.matchCtx address] := by
    simp [reads]
  simp only [execPrim, arguments, start]
  rfl

end BeamcProofs.Opt.FullPassSound.Bsm
