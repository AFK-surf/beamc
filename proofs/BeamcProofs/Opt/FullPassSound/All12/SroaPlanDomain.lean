import BeamcProofs.Opt.FullPassSound.All12.SroaPlanFixture
import BeamcProofs.Opt.Extracted.SroaDualAbiStaticStage

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Opt.FullPassSound.SroaPlanExample

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa Extracted Sroa
open Specret (Functions)
open BeamcProofs.Ssa (add1_ok)

private theorem source_instruction {row : ssa.SsaBlock} {instr : ssa.SsaInstr}
    (rowMember : row ∈ sourceFunction.blocks.val) (member : instr ∈ row.instrs.val) :
    instr = .HeapCheck 2#u32 ∨ instr = .MakeTuple 1#u32 (vec [0#u32]) false ∨
      instr = .Send 2#u32 0#u32 1#u32 false := by
  have same : row = sourceFunction.blocks.val[0] := List.mem_singleton.mp rowMember
  subst row
  exact List.mem_cons.mp member |>.imp_right fun tail =>
    (List.mem_cons.mp tail).imp_right List.mem_singleton.mp

theorem plan_ready : PlanReady (PlanTargets plan.sroa_returns.deref) external input where
  lowers := lower_before
  exportsKnown := by
    intro m n a id found
    rw [CoreToFullSsa.programLink_exportId] at found
    simp only [show input.exports.val = [(25#u32, 26#u32, 1#u32, 0#u32)] from rfl,
      List.findSome?_cons, List.findSome?_nil] at found
    split at found
    · rename_i resolved
      split at resolved
      · have idIs := Option.some.inj (resolved.trans found)
        subst id
        decide
      · cases resolved
    · cases found
  functions := by
    intro f member
    have same : f = sourceFunction := List.mem_singleton.mp member
    subst f
    exact ⟨fun entry atEntry => by cases Option.some.inj atEntry; exact ⟨rfl, by decide⟩,
      ⟨_, rfl⟩⟩
  terms := by
    intro f member row rowMember dst src index present
    have same : f = sourceFunction := List.mem_singleton.mp member
    subst f
    rcases source_instruction rowMember present with h | h | h <;> cases h
  selected := by
    intro f member row rowMember dsts callee args fail present _
    have same : f = sourceFunction := List.mem_singleton.mp member
    subst f
    rcases source_instruction rowMember present with h | h | h <;> cases h

theorem function_ids : Gvn.FunctionIds input := by
  intro i f stored
  cases i with
  | zero => cases Option.some.inj stored; rfl
  | succ i => change [sourceFunction][i + 1]? = some f at stored; simp at stored

private theorem no_call_location {f : ssa.SsaFunction} {tuple : ssa.ValId} {pos : Usize × Usize}
    (none : ∀ row ∈ f.blocks.val, ∀ instr ∈ row.instrs.val,
      ∀ dsts args fail, instr ≠ .CallDirect dsts 0#u32 args fail)
    (location : Location f.blocks 0#usize tuple pos) : False := by
  obtain ⟨row, instr, rowAt, instrAt, selected⟩ := location
  obtain ⟨dsts, callee, args, fail, op, cast, _⟩ := direct_result_sound selected
  have val := congrArg UScalar.val cast
  rw [BeamcProofs.Ssa.cast_usize] at val
  have same : callee = 0#u32 := UScalar.eq_of_val_eq val
  subst callee
  exact none row (List.mem_of_getElem? rowAt) instr (List.mem_of_getElem? instrAt) dsts args fail op

private theorem no_calls (f : ssa.SsaFunction) (shape : f = sourceFunction)
    (row : ssa.SsaBlock) (present : row ∈ f.blocks.val)
    (instr : ssa.SsaInstr) (member : instr ∈ row.instrs.val) (dsts args fail) :
    instr ≠ .CallDirect dsts 0#u32 args fail := by
  subst f
  intro equal
  rw [equal] at member
  rcases source_instruction present member with h | h | h <;> cases h

private theorem call_chain_unchanged {start result : Functions} {workerIndex : Usize}
    (chain : CallChain 0#usize workerIndex 1#u32 start result)
    (noSite : ∀ f ∈ start.val, ∀ {tuple pos}, ¬ Location f.blocks 0#usize tuple pos) :
    result = start := by
  induction chain with
  | refl => rfl
  | tail _ step _ ih =>
    subst ih
    cases step with
    | skip same => exact same
    | replace edit => exact (noSite edit.caller (List.mem_of_getElem? edit.callerAt) edit.location).elim

private theorem applied_room {result : ssa.SsaProgram} (edit : AppliedOne input result 0#usize 1#u32) :
    Room result.functions ∧ result.functions.val.length < 2 ^ 32 := by
  have original : edit.original = sourceFunction := Option.some.inj edit.originalAt.symm
  have noSite : ∀ f ∈ edit.installed.val, ∀ {tuple pos}, ¬ Location f.blocks 0#usize tuple pos := by
    intro f member tuple pos location
    apply no_call_location (f := f) (tuple := tuple) (pos := pos) _ location
    intro row rowMember instr instrMember dsts args fail equal
    rcases edit.installed_member member with rfl | prior | rfl
    · rcases edit.wrapper_calls rowMember instrMember with op | ⟨notCall, _⟩
      · rw [equal] at op
        have target := (ssa.SsaInstr.CallDirect.inj op).2.1
        have value := congrArg UScalar.val target
        rw [UScalar.cast_val_eq] at value
        change 0 = 1 % 2 ^ 32 at value
        omega
      · exact notCall dsts 0#u32 args fail equal
    · exact no_calls f (List.mem_singleton.mp prior) row rowMember instr instrMember dsts args fail equal
    · obtain ⟨old, oldMember, instructions⟩ := edit.worker_row rowMember
      rw [instructions] at instrMember
      exact no_calls edit.original original old oldMember instr instrMember dsts args fail equal
  have same := call_chain_unchanged edit.calls noSite
  rw [same]
  constructor
  · intro f member
    rcases edit.installed_member member with rfl | prior | rfl
    · obtain ⟨entry, found, params⟩ := edit.wrapperCode.paramsCount
      rw [original] at found
      have entryIs : entry = sourceFunction.blocks.val[0] := Option.some.inj found.symm
      subst entry
      have paramsOne : edit.wrapperCode.params.val.length = 1 := by
        rw [params, UScalar.cast_val_eq]
        change 1 % 2 ^ 32 = 1
        decide
      rw [edit.wrapperCode.typesLength, paramsOne, edit.wrapperCode.resultsCount]
      decide
    · have shape : f = sourceFunction := List.mem_singleton.mp prior
      subst f
      decide
    · rw [edit.workerHeader, original]
      change 3 ≤ 2 ^ 32
      decide
  · rw [edit.installed_val, List.length_set, edit.appended, List.length_append, List.length_singleton]
    change 1 + 1 < 2 ^ 32
    decide

private theorem at_zero {callers : Callers} {i : Usize} {p : ssa.SsaProgram}
    (steps : PlanSequence plan.sroa_returns.deref callers input i p) (zero : i = 0#usize) :
    p = input := by
  cases steps with
  | initial => rfl
  | advance _ _ next =>
    have value := add1_ok _ _ next
    rw [zero] at value
    change 0 = _ at value
    omega

theorem plan_room {callers : Callers} {i : Usize} {p : ssa.SsaProgram}
    (steps : PlanSequence plan.sroa_returns.deref callers input i p) :
    Room p.functions ∧ p.functions.val.length < 2 ^ 32 := by
  induction steps with
  | initial =>
    refine ⟨fun f seen => ?_, by decide⟩
    have same : f = sourceFunction := List.mem_singleton.mp seen
    subst f
    decide
  | @advance i j before after earlier step next ih =>
    cases step with
    | skip same => exact same.symm ▸ ih
    | @apply selected fi original facts updated count planAt toFi read positive accepted ran =>
      have inside := (List.getElem?_eq_some_iff.mp planAt).1
      change i.val < 1 at inside
      have zero : i = 0#usize := UScalar.eq_of_val_eq (by change i.val = 0; omega)
      have beforeIs := at_zero earlier zero
      subst before
      subst i
      have planIs : selected = ⟨0#u32, 1#u32⟩ := Option.some.inj planAt.symm
      subst selected
      have fiIs : fi = 0#usize := by
        rw [← toFi]
        exact UScalar.eq_of_val_eq (BeamcProofs.Ssa.cast_usize 0#u32)
      rw [fiIs] at read ran
      obtain ⟨candidate⟩ := candidate_sound accepted
      obtain ⟨edit⟩ := apply_one_production read candidate ran
      exact applied_room edit

end BeamcProofs.Opt.FullPassSound.SroaPlanExample
