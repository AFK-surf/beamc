import BeamcProofs.Opt.Extracted.SroaEditOutside
import BeamcProofs.Opt.Extracted.ProgramExtendStage
/-
  Where a frame with an edited caller runs, and where the caller begins.

  A frame whose caller was edited runs in a function without tail calls
  (`Flagged`): its blocks never tail call (`Flagged.tail_free`), and its
  successors stay in that function (`Flagged.stay`). A placed function other
  than the caller lies outside it, and a function entry inside the caller is
  its base, which the call never dominates (`CallEdit.outside_of_placed`,
  `CallEdit.entry_view`).
-/

namespace BeamcProofs.Opt.Extracted.Sroa

open Aeneas Aeneas.Std Result BeamcCore.Opt
open Specret (Values Blocks Functions)
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc programLink)
open BeamcProofs.Opt.Extracted.CoreToFullSsa.Internal
open BeamcProofs.Opt.Extracted.SroaLock (RegLe callMode)

/-- A function whose terminators never tail call: each is retained by the
return probe or returns. -/
def NoTail (h : ssa.SsaFunction) : Prop :=
  ∀ blk ∈ h.blocks.val, opt.sroa.return_value blk.term = ok (true, none) ∨ ∃ values, blk.term = .Return values

/-- A source point in a function without tail calls. -/
def Flagged (source : Program) (sp : Point) : Prop :=
  ∃ (h : ssa.SsaFunction) (b : Nat) (code : ReferenceFunctionCode source h b), NoTail h ∧
    sp.modAtom = h.mod_atom.val ∧ b ≤ sp.pc ∧ sp.pc < b + code.compiled.size

/-- **A block of a function without tail calls never tail calls.** -/
theorem tail_free {program : Program} {h : ssa.SsaFunction} {b pc : Nat} {code : ReferenceFunctionCode program h b}
    (noTail : NoTail h) {term : Term} (located : ReferenceInstructionAt code pc (.control term)) :
    callMode term ≠ some .tail := by
  cases located with
  | instruction row column blk ins actual rowAt colAt position lowered =>
    exact (instruction_control lowered).2.2.2
  | terminator row blk term rowAt position lowered =>
    rcases noTail blk (List.mem_of_getElem? rowAt) with retained | ⟨values, isReturn⟩
    · rcases retained_terminator retained lowered with rfl | ⟨c, yes, no, rfl⟩ <;> simp [callMode]
    · rw [isReturn] at lowered
      simp only [CoreToFullSsa.term, Option.some.injEq] at lowered
      subst lowered
      simp [callMode]

variable {source : Program}

/-- The block a flagged point reads lies in its function's code. -/
theorem Flagged.located {sp : Point} (flagged : Flagged source sp) {block : Block}
    (read : (source.blocks sp.modAtom)[sp.pc]? = some block) :
    ∃ (h : ssa.SsaFunction) (b : Nat) (code : ReferenceFunctionCode source h b), NoTail h ∧
      sp.modAtom = h.mod_atom.val ∧ b ≤ sp.pc ∧ sp.pc < b + code.compiled.size ∧
      ReferenceInstructionAt code sp.pc block := by
  obtain ⟨h, b, code, noTail, module, low, high⟩ := flagged
  obtain ⟨found, readH, located⟩ := code.instruction_location (pc := sp.pc) ⟨low, high⟩
  rw [← module, read] at readH
  cases readH
  exact ⟨h, b, code, noTail, module, low, high, located⟩

/-- **A flagged point never tail calls.** -/
theorem Flagged.tail_free {sp : Point} (flagged : Flagged source sp) {term : Term}
    (read : (source.blocks sp.modAtom)[sp.pc]? = some (.control term)) : callMode term ≠ some .tail := by
  obtain ⟨_, _, _, noTail, _, _, _, located⟩ := flagged.located read
  exact _root_.BeamcProofs.Opt.Extracted.Sroa.tail_free noTail located

/-- **The successors of a flagged point are flagged.** -/
theorem Flagged.stay {sp : Point} (flagged : Flagged source sp) {block : Block}
    (read : (source.blocks sp.modAtom)[sp.pc]? = some block) {next : Nat} {writes : List Nat}
    (member : (next, writes) ∈ referenceSuccessors sp.pc block) : Flagged source ⟨sp.modAtom, next⟩ := by
  obtain ⟨h, b, code, noTail, module, low, high⟩ := flagged
  have readH : (source.blocks h.mod_atom.val)[sp.pc]? = some block := by rw [← module]; exact read
  have range := successor_inside code ⟨low, high⟩ readH member
  exact ⟨h, b, code, noTail, module, range.1, range.2⟩

variable {before after : Functions} {gi fi wid : Usize} {arity : U32} {tuple : ssa.ValId}
  (edit : CallEdit before after gi fi wid arity tuple) (p0 : ssa.SsaProgram)

/-- The caller has a block. -/
theorem CallEdit.caller_nonempty : edit.caller.blocks.val ≠ [] := by
  intro empty
  have found := edit.oldAt
  rw [empty] at found
  cases found

/-- **A placed function other than the caller lies outside it.** -/
theorem CallEdit.outside_of_placed {h : ssa.SsaFunction} {m b x : Nat}
    (placed : (h, b) ∈ moduleLayout { p0 with functions := before } m)
    (other : (h, b) ≠ (edit.caller, edit.base p0)) (low : b ≤ x)
    (high : x < blockPc h b h.blocks.val.length) : ¬ edit.InCaller p0 ⟨m, x⟩ := by
  rintro ⟨inModule, lowC, highC⟩
  simp only at inModule lowC highC
  obtain ⟨tgt, _, paired⟩ := SinkLayout.forall₂_member ((edit.functionEdit p0).located_functions m) placed
  have hModule := (SinkLayout.moduleLayout_member placed).2
  cases paired with
  | selected => exact other rfl
  | otherModule otherM => exact otherM (hModule.trans inModule)
  | before prior =>
    change blockPc h b h.blocks.val.length ≤ edit.base p0 at prior
    omega
  | after _ later =>
    change edit.callerEnd p0 ≤ b at later
    omega

/-- A function entry inside the caller is its base. -/
theorem CallEdit.entry_base {h : ssa.SsaFunction} {m x : Nat}
    (placed : (h, x) ∈ moduleLayout { p0 with functions := before } m) (inside : edit.InCaller p0 ⟨m, x⟩) :
    x = edit.base p0 := by
  obtain ⟨inModule, low, high⟩ := inside
  simp only at inModule low high
  obtain ⟨tgt, _, paired⟩ := SinkLayout.forall₂_member ((edit.functionEdit p0).located_functions m) placed
  have hModule := (SinkLayout.moduleLayout_member placed).2
  cases paired with
  | selected => rfl
  | otherModule otherM => exact absurd (hModule.trans inModule) otherM
  | before prior =>
    change blockPc h x h.blocks.val.length ≤ edit.base p0 at prior
    have := blockPc_ge h x h.blocks.val.length
    omega
  | after _ later =>
    change edit.callerEnd p0 ≤ x at later
    omega

/-- The call never dominates the caller's base. -/
theorem CallEdit.not_callDom_base : ¬ edit.CallDom p0 (edit.base p0) := by
  rintro ⟨u, uValid, atPc, dom⟩
  have rootValid : Valid edit.caller (0, 0) := by
    refine ⟨List.length_pos_iff.mpr (edit.caller_nonempty), Nat.zero_le _⟩
  have zero : posPc edit.caller (edit.base p0) (0, 0) = edit.base p0 := by
    simp [posPc, blockPc]
  obtain rfl := pos_pc_inj uValid rootValid (atPc.trans zero.symm)
  rcases dom with root | blocked
  · simp at root
  · exact blocked .refl

/-- **The arguments of an entry are in the view.** -/
theorem CallEdit.entry_view (entry : List ssa.ValId) {h : ssa.SsaFunction} {m x : Nat}
    (placed : (h, x) ∈ moduleLayout { p0 with functions := before } m) (args : List FullVal) :
    edit.view p0 entry ⟨m, x⟩ (fun reg => args[reg]?) (fun reg => args[reg]?) := by
  refine ⟨fun inside => ⟨fun _ _ found _ _ _ => found, fun dom => ?_⟩, fun _ => RegLe.refl _⟩
  rw [edit.entry_base p0 placed inside] at dom
  exact absurd dom (edit.not_callDom_base p0)

end BeamcProofs.Opt.Extracted.Sroa
