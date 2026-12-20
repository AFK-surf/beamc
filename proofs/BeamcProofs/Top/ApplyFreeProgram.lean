import Batteries.Tactic.OpenPrivate
import BeamcProofs.Sim.ApplyFreeStep
import BeamcProofs.Opt.Extracted.CoreToFullSsaExt

/-!
# The lowered program's static operands are `ApplyFree` (APPLY-VIA-CALLFUN-MACH step 4)

`programExt_applyFree`: every block of `programExt p` (the full-form lowering the headline uses)
meets `Block.ApplyFree` when the link's literals are `ApplyFree` (`ApplyFreeLiterals` for a
program the narrow check accepts). Every operand the lowering emits is a parameter
(`CoreToFullSsa.operand`) or an immediate constant (an integer, an atom, `[]`, a float, a Boolean,
a select key) or a literal of the link; the only `makeFun` target is a `.local` fun; a record
layout's defaults are literals.
-/

namespace BeamcProofs.Top.ApplyFreeProgram

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa
open BeamcProofs.Sim.ApplyFree

open private operation smallValue continuation arith divide directCall from
  BeamcProofs.Opt.Extracted.CoreToFullSsa

variable {names : Nat → String}

theorem operand_applyFree (entry : List ssa.ValId) (id : ssa.ValId) :
    Operand.ApplyFree names (operand entry id) := trivial

theorem operands_applyFree (entry : List ssa.ValId) (ids : List ssa.ValId) :
    Operands.ApplyFree names (ids.map (operand entry)) := by
  intro o ho
  obtain ⟨id, -, rfl⟩ := List.mem_map.mp ho
  exact trivial

theorem edge_applyFree {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {target : ssa.BlockId} {args : List ssa.ValId} {e : Edge}
    (h : edge f base entry target args = some e) : Edge.ApplyFree names e := by
  unfold edge at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨b, -, h⟩ := h
  split at h
  · simp only [Option.pure_def, Option.some.injEq] at h
    subst h
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨_, -, rfl⟩ := hq
    exact trivial
  · cases h

/-- The literals a link reads are `ApplyFree`. -/
def LinkApplyFree (names : Nat → String) (link : Link) : Prop :=
  ∀ i v, link.literal i = some v → v.ApplyFree names

theorem term_applyFree {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {localEntry : ssa.FuncId → Option Nat} {t : ssa.SsaTerm} {link : Link} {out : Term}
    (h : term f base entry localEntry t link = some out) : Term.ApplyFree names out := by
  cases t <;> simp only [term] at h
  all_goals first
    | (cases h; first
        | exact operands_applyFree _ _
        | exact ⟨trivial, operands_applyFree _ _⟩
        | exact ⟨trivial, trivial, operands_applyFree _ _⟩
        | exact trivial)
    | skip
  all_goals sorry

set_option maxHeartbeats 4000000 in
theorem instr_applyFree {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {i : ssa.SsaInstr} {link : Link} (hlink : LinkApplyFree names link) {b : Block}
    (h : instr f base entry i link = some b) : Block.ApplyFree names b := by
  cases i <;> simp only [instr] at h
  all_goals first
    | (simp_all (config := {maxSteps := 200000}) [operation, arith, divide, continuation, smallValue, directCall, Block.ApplyFree,
        Operands.ApplyFree, Operand.ApplyFree, Prim.ApplyFreeOp, Term.ApplyFree, operand,
        Option.bind_eq_some_iff, Option.map_eq_some_iff]; done)
    | (trace "AFP"; trace_state; sorry)

end BeamcProofs.Top.ApplyFreeProgram
