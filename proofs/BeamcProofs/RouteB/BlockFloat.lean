import BeamcProofs.RouteB.BlockRuns
import BeamcProofs.SsaSym.ArenaInstr
import BeamcProofs.Opt.FullPassSound.Gvn.VerifierReads

/-!
# Route B: one floating row of one side

A floating row of a `SideRun` is one `instrSym` call on a prefix of the block's final arena.
`SsaSym.instrSym_sound` says what its lowered `CoreToFullSsa` row does at a state whose operand
registers the operand symbols denote; this file restates that against the block's final arena
(`float_step`): a pure row writes the denotation of its symbol, a fallible row does so when its
failure predicate denotes `false` and jumps to its exit block when it denotes `true`.
-/

namespace BeamcProofs.RouteB

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.SsaSym
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc instr instrOperands Link)

variable {World : Type}

/-- A prefix of a well-formed arena is well formed. -/
theorem wf_of_prefix {pre ar : Arena} (h : pre <+: ar) (wf : ar.WF) : pre.WF := by
  intro j o a b hj
  have hlt : j < pre.length := by
    rcases hj with hj | hj <;> exact (List.getElem?_eq_some_iff.mp hj).1
  rw [← getElem?_of_prefix h hlt] at hj
  exact wf j o a b hj

/-- Operand denotations carry over to a prefix holding the operand symbols. -/
theorem argsDenote_prefix {pre ar : Arena} (h : pre <+: ar) {E : Env} {entry : List ssa.ValId}
    {regs : RegFile} {uses : List ssa.ValId} {syms : List Nat}
    (inPre : ∀ a ∈ syms, a < pre.length) (d : ArgsDenote ar E entry regs uses syms) :
    ArgsDenote pre E entry regs uses syms := by
  induction d with
  | nil => exact .nil
  | @cons u a us syms' hd _ ih =>
    refine .cons ?_ (ih fun x m => inPre x (List.mem_cons_of_mem _ m))
    rw [← denote_prefix E h a (inPre a List.mem_cons_self)]
    exact hd

/-- The verifier's operand list of a floating row is the one `CoreToFullSsa` reads. -/
theorem floating_operands {f : ssa.SsaFunction} {ins : ssa.SsaInstr} {us : alloc.vec.Vec ssa.ValId}
    (fl : isFloating f ins = true)
    (h : ssa.verify.instr_uses ins (alloc.vec.Vec.new _) = ok us) : us.val = instrOperands ins := by
  rw [Opt.FullPassSound.Gvn.verifierInstructionUses_eq h]
  cases ins <;> simp_all [isFloating, isConst, isI64Arith,
    Opt.FullPassSound.Gvn.verifierInstructionUses, instrOperands]

/-- **One floating row.** At a state whose operand registers the row's operand symbols denote,
the lowered row of a floating row of a `SideRun` either is pure and writes the denotation of
its symbol, or is fallible: it writes that denotation when its failure predicate denotes
`false` and jumps to its exit block when it denotes `true`. Everything is read against the
block's final arena. -/
theorem float_step (runtime : Runtime World) (code : Program) (s : State World)
    {ar : Arena} {f : ssa.SsaFunction} {rows : List ssa.SsaInstr} {term : ssa.SsaTerm}
    (run : SideRun ar f rows term) {base : Nat} {entry : List ssa.ValId} {link : Link}
    {E : Env} (wf : ar.WF) (bound : ar.length < NONE)
    (k : Nat) (hk : k < rows.length) (fl : isFloating f rows[k] = true)
    {row : Block} (lowered : instr f base entry rows[k] link = some row)
    (placed : (code.blocks s.currentModule)[s.frame.point.pc]? = some row)
    (operands : ArgsDenote ar E entry s.frame.regs (instrOperands rows[k]) (run.args k))
    (literals : E.literal = link.literal) :
    ∃ d sy, (run.res k).defs = [(d, sy)] ∧
      (((run.res k).kind = .pure ∧
          step runtime code s =
            match denote ar E sy with
            | some v => .next [] (s.advance.withRegs (s.frame.regs.write (slot entry d) v))
            | none => .stuck) ∨
        ((run.res k).kind = .fallible ∧ ∃ target, (run.res k).exit = some target ∧
          step runtime code s =
            match denoteFails ar E (run.res k).fails, denote ar E sy with
            | some false, some v => .next [] (s.advance.withRegs (s.frame.regs.write (slot entry d) v))
            | some true, _ => jump runtime s (blockPc f base target.val)
            | _, _ => .stuck)) := by
  obtain ⟨⟨pre, hpre, hin, hpost, hres⟩, shape, d, sy, hdefs, hsy, _⟩ := run.float k hk fl
  have wfpre := wf_of_prefix hpre wf
  have boundpre : pre.length < NONE := lt_of_le_of_lt hpre.length_le bound
  have hlen : (run.args k).length = (instrOperands rows[k]).length := operands.length_eq.symm
  have sound := instrSym_sound runtime code s wfpre boundpre hin lowered
    (argsDenote_prefix hpre hin operands) literals
  have arena := instrSym_arena (f := f) wfpre hin hlen
  have stepEq : step runtime code s = exec runtime code s row := by
    simp [step, placed]
  rw [stepEq]
  obtain ⟨_, _, defsIn, failsIn⟩ := arena
  generalize hpost' : (instrSym pre f rows[k] (run.args k)).1 = post at sound defsIn failsIn hpost
  rw [hres] at sound defsIn failsIn
  have sylt : sy < post.length := by
    rcases defsIn (d, sy) (by rw [hdefs]; exact List.mem_singleton_self _) with h | h
    · exact absurd h hsy
    · exact h
  have dsy : denote post E sy = denote ar E sy := (denote_prefix E hpost sy sylt).symm
  refine ⟨d, sy, hdefs, ?_⟩
  rcases shape with ⟨hk', _, _⟩ | ⟨hk', _, hf⟩
  · left
    refine ⟨hk', ?_⟩
    simp only [InstrSound, hdefs, hk'] at sound
    rw [sound, dsy]
    rfl
  · right
    refine ⟨hk', ?_⟩
    simp only [InstrSound, hdefs, hk'] at sound
    obtain ⟨target, hexit, sound⟩ := sound
    refine ⟨target, hexit, ?_⟩
    have flt : (run.res k).fails < post.length := by
      rcases failsIn with h | h
      · exact absurd h hf
      · exact h
    have dfl : denoteFails post E (run.res k).fails = denoteFails ar E (run.res k).fails :=
      (denoteFails_prefix E hpost flt).symm
    rw [sound, dsy, dfl]
    rfl

end BeamcProofs.RouteB
