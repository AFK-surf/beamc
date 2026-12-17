import BeamcProofs.Abi
import BeamcProofs.Mach.SelectSwitch
import BeamcProofs.Sim.BeamToSsa.LiftBranchSites
import BeamcProofs.Sim.BeamToSsa.LiftLinkedSelect

set_option Elab.async false
set_option maxHeartbeats 2000000

namespace BeamcProofs.Sim.EndToEnd

open Aeneas Aeneas.Std Result BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Mach.SelectRefinement (DirectSwitchArm switchDestination sel_term_switch_direct)
open BeamcProofs.Opt.Extracted
open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.Mach (Star)
open BeamcProofs.Sim (IsGpr LabelAt MState machLTS)
open BeamToSsa
open LiftSsaExt

/-- The integer case of the selector's linear immediate path. The encoded
key and its label come from the same production switch arm. -/
def DirectIntegerArm (arm : ssa.SwitchCase) (row : I32 × U32) : Prop :=
  DirectSwitchArm arm row ∧ ∃ literal, arm.key = .Small literal

private theorem exact_small_key {input literal : I64} {subject bits : U64}
    (encoded : beamc_core.abi.encode_small input = ok (some subject))
    (key : mach.switch_key_bits .Exact (.Small literal) = ok (.Ok bits)) :
    subject.bv = bits.bv ↔ input = literal := by
  have actual : beamc_core.abi.encode_small literal = ok (some bits) := by
    obtain ⟨result, encodedLiteral⟩ := BeamcProofs.Abi.encode_small_total literal
    cases result with
    | none =>
      simp only [mach.switch_key_bits, encodedLiteral, bind_ok] at key
      obtain ⟨_, _, contradiction⟩ := (bind_eq_ok _ _ _).mp key
      cases ok_injective contradiction
    | some word =>
      simp only [mach.switch_key_bits, encodedLiteral, bind_ok] at key
      have same := core.result.Result.Ok.inj (ok_injective key)
      exact same ▸ encodedLiteral
  constructor
  · intro equal
    have same : subject = bits := UScalar.eq_of_val_eq (congrArg BitVec.toNat equal)
    exact BeamcProofs.Abi.encode_small_injective input literal subject encoded (same ▸ actual)
  · rintro rfl
    rw [encoded] at actual
    exact congrArg UScalar.bv (Option.some.inj (ok_injective actual))

private theorem paired_arm_at {arms : List ssa.SwitchCase} {rows : List (I32 × U32)}
    (paired : List.Forall₂ DirectIntegerArm arms rows) (i : Nat)
    {arm : ssa.SwitchCase} {row : I32 × U32}
    (atArm : arms[i]? = some arm) (atRow : rows[i]? = some row) :
    DirectSwitchArm arm row := by
  induction paired generalizing i with
  | nil => simp at atArm
  | cons same _ ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at atArm atRow
      cases atArm
      cases atRow
      exact same.1
    | succ i =>
      exact ih i (by simpa using atArm) (by simpa using atRow)

/-- Dispatch on the production table before converting its block ids
into linked PCs. Only the representation of the edges changes. -/
def exactBlockChoice (input : I64) (arms : List ssa.SwitchCase) (fallback : U32) : U32 :=
  selectDestination .Exact (.int input.val) (arms.map fun arm => (switchKey arm.key, arm.target)) fallback

/-- Two source literals give two ordered hits and the default. This also
states the behavior for duplicate keys, where the first arm takes precedence. -/
theorem exactBlockChoice_two (input : I64) {first second : ssa.SwitchCase}
    {left right : I64} (fallback : U32)
    (firstKey : first.key = .Small left) (secondKey : second.key = .Small right) :
    exactBlockChoice input [first, second] fallback =
      if input.val = left.val then first.target
      else if input.val = right.val then second.target else fallback := by
  by_cases leftHit : input.val = left.val
  · simp [exactBlockChoice, selectDestination, selectMatches, switchKey, FullVal.exactEq, firstKey, leftHit]
  · by_cases rightHit : input.val = right.val
    · have leftMiss : right.val ≠ left.val := fun hit => leftHit (rightHit.trans hit)
      simp [exactBlockChoice, selectDestination, selectMatches, switchKey, FullVal.exactEq,
        firstKey, secondKey, leftMiss, rightHit]
    · simp [exactBlockChoice, selectDestination, selectMatches, switchKey, FullVal.exactEq,
        firstKey, secondKey, leftHit, rightHit]

/-- The selector compares encoded small integers in the same order as the
extended SSA's exact test, including the first-hit and default rules. -/
theorem exact_select_native_label {arms : List ssa.SwitchCase} {rows : List (I32 × U32)}
    {input : I64} {subject : U64} {fallback : U32}
    (encoded : beamc_core.abi.encode_small input = ok (some subject))
    (paired : List.Forall₂ DirectIntegerArm arms rows) :
    switchDestination subject.bv fallback rows = exactBlockChoice input arms fallback := by
  induction paired with
  | nil => rfl
  | @cons arm row arms rows armRelation _ ih =>
    obtain ⟨⟨label, _, bits, key, _, imm⟩, literal, small⟩ := armRelation
    rw [small] at key
    have condition := exact_small_key encoded key
    have sameMatch :
        selectMatches .Exact (.int input.val) (switchKey arm.key) = true ↔
          subject.bv = row.1.bv.signExtend 64 := by
      rw [imm, condition, small]
      simp only [selectMatches, switchKey, FullVal.exactEq, beq_iff_eq]
      exact ⟨IScalar.eq_of_val_eq, fun h => congrArg IScalar.val h⟩
    by_cases hit : subject.bv = row.1.bv.signExtend 64
    · simpa only [switchDestination, ite_eq_left hit, exactBlockChoice, List.map_cons,
        selectDestination, List.find?_cons, sameMatch.mpr hit, ↓reduceIte, Option.map_some,
        Option.getD_some] using label.symm
    · have missed : selectMatches .Exact (.int input.val) (switchKey arm.key) = false :=
        Bool.eq_false_of_not_eq_true (mt sameMatch.mp hit)
      simpa only [switchDestination, ite_eq_right hit, exactBlockChoice, List.map_cons,
        selectDestination, List.find?_cons, missed, Bool.false_eq_true, ↓reduceIte] using ih

/-- Linking keeps the selected production block id and builds its edge
at the corresponding block PC. -/
theorem exact_select_linked_edge {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {arms : List ssa.SwitchCase} {linked : List (FullVal × FullSsa.Edge)}
    {fallback : U32} {otherwise : FullSsa.Edge} (input : I64)
    (emptyArgs : ∀ arm ∈ arms, arm.args.val = [])
    (lowered : List.Forall₂ (LiftBranchSites.LinkedCase f base entry) arms linked)
    (defaultEdge : CoreToFullSsa.edge f base entry fallback [] = some otherwise) :
    CoreToFullSsa.edge f base entry (exactBlockChoice input arms fallback) [] =
      some (selectDestination .Exact (.int input.val) linked otherwise) := by
  induction lowered with
  | nil => exact defaultEdge
  | @cons arm pair rest edges one _ ih =>
    obtain ⟨key, edge⟩ := one
    have empty := emptyArgs arm (by simp)
    simp only [exactBlockChoice, List.map_cons, selectDestination, List.find?_cons, key]
    split
    · simpa only [Option.map_some, Option.getD_some, empty] using edge
    · exact ih fun c member => emptyArgs c (List.mem_cons_of_mem _ member)

theorem exactBlockChoice_mem (input : I64) (arms : List ssa.SwitchCase) (fallback : U32) :
    exactBlockChoice input arms fallback = fallback ∨
      exactBlockChoice input arms fallback ∈ arms.map ssa.SwitchCase.target := by
  induction arms with
  | nil => exact .inl rfl
  | cons arm rest ih =>
    simp only [exactBlockChoice, List.map_cons, selectDestination, List.find?_cons]
    split
    · exact .inr (by simp)
    · exact ih.imp id (List.mem_cons_of_mem _)

private theorem no_binding_edge {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {target : ssa.BlockId} {edge : FullSsa.Edge}
    (linked : CoreToFullSsa.edge f base entry target [] = some edge) :
    edge = ⟨CoreToFullSsa.blockPc f base target.val, []⟩ := by
  unfold CoreToFullSsa.edge at linked
  obtain ⟨block, _, linked⟩ := Option.bind_eq_some_iff.mp linked
  split at linked
  · simpa using (Option.some.inj linked).symm
  · simp at linked

/-- Fetch the production switch and follow its chosen forward edge.
Compaction and native selection can use this same block-id coordinate. -/
theorem linked_exact_switch_step {World : Type} (runtime : Runtime World)
    {core : ssa.SsaProgram} {external : Exports} {program : Program}
    {f : ssa.SsaFunction} {base row : Nat} {block entry : ssa.SsaBlock}
    {selector : ssa.ValId} {arms : alloc.vec.Vec ssa.SwitchCase} {fallback : U32}
    {fallbackArgs : alloc.vec.Vec ssa.ValId} {targetState : State World} {input : I64}
    (linked : LiftSsaExt.program (funIndex := none) core external = some program)
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (head : f.blocks.val.head? = some entry) (atBlock : f.blocks.val[row]? = some block)
    (control : block.term = .Switch selector .Exact arms fallback fallbackArgs)
    (point : targetState.frame.point =
      ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + block.instrs.val.length⟩)
    (read : (CoreToFullSsa.operand entry.params.val selector).read targetState.frame.regs = some (.int input.val))
    (emptyArgs : ∀ arm ∈ arms.val, arm.args.val = []) (noDefaultArgs : fallbackArgs.val = [])
    (forward : targetState.frame.point.pc <
      CoreToFullSsa.blockPc f base (exactBlockChoice input arms.val fallback).val) :
    step runtime program targetState =
      .next [] (targetState.atPc (CoreToFullSsa.blockPc f base (exactBlockChoice input arms.val fallback).val)) := by
  obtain ⟨entry', _, _, entryAt, edgeRows, defaultLink, fetched⟩ :=
    LiftBranchSites.linked_switch member placed linked atBlock control
  obtain rfl := Option.some.inj (head.symm.trans entryAt)
  rw [← point] at fetched
  rw [noDefaultArgs] at defaultLink
  have chosen := no_binding_edge (exact_select_linked_edge input emptyArgs edgeRows defaultLink)
  have stepping := select_step_of_fetch runtime program targetState fetched read
  rw [chosen] at stepping
  have unchanged : targetState.withRegs targetState.frame.regs = targetState := by
    cases targetState with
    | mk frame stack process => cases frame; rfl
  simpa [FullSsa.execEdge, jump, unchanged, Nat.not_le.mpr forward] using stepping

private theorem directIntegerArm_labels {arms : List ssa.SwitchCase} {rows : List (I32 × U32)}
    (paired : List.Forall₂ DirectIntegerArm arms rows) :
    arms.map ssa.SwitchCase.target = rows.map Prod.snd := by
  induction paired with
  | nil => rfl
  | cons relation _ ih => simp only [List.map_cons, relation.1.1, ih]

private theorem directIntegerArm_empty {arms : List ssa.SwitchCase} {rows : List (I32 × U32)}
    (paired : List.Forall₂ DirectIntegerArm arms rows) :
    ∀ arm ∈ arms, arm.args.val = [] := by
  induction paired with
  | nil => simp
  | cons relation _ ih =>
    intro arm member
    rcases List.mem_cons.mp member with rfl | member
    · exact relation.1.2.1
    · exact ih _ member

/-- At the linear switch site both states read the same value. This relates
the actual extended-SSA edge to the label reached in the emitted hot stream.
All candidate edges are forward, so the switch step itself charges no reds. -/
theorem linked_exact_switch_selects {World : Type} (runtime : Runtime World)
    {core : ssa.SsaProgram} {external : Exports} {program : Program}
    {f : ssa.SsaFunction} {base row : Nat} {block entry : ssa.SsaBlock}
    {selector : ssa.ValId} {arms : alloc.vec.Vec ssa.SwitchCase} {fallback : U32}
    {fallbackArgs : alloc.vec.Vec ssa.ValId} {rows : List (I32 × U32)}
    {s linear out : mach.Sel} {key : U8} {tail : List mach.MachOp}
    {targetState : State World} {native : MState} {input : I64} {word : U64}
    (linked : LiftSsaExt.program (funIndex := none) core external = some program)
    (member : f ∈ core.functions.val) (placed : CoreToFullSsa.ModuleFunctionAt core f base)
    (head : f.blocks.val.head? = some entry) (atBlock : f.blocks.val[row]? = some block)
    (control : block.term = .Switch selector .Exact arms fallback fallbackArgs)
    (ssaPoint : targetState.frame.point =
      ⟨f.mod_atom.val, CoreToFullSsa.blockPc f base row + block.instrs.val.length⟩)
    (read : (CoreToFullSsa.operand entry.params.val selector).read targetState.frame.regs = some (.int input.val))
    (nativeWord : native.regs key.val = word.bv)
    (encoded : beamc_core.abi.encode_small input = ok (some word))
    (paired : List.Forall₂ DirectIntegerArm arms.val rows) (noDefaultArgs : fallbackArgs.val = [])
    (forward : ∀ label, label = fallback ∨ label ∈ rows.map Prod.snd →
      targetState.frame.point.pc < CoreToFullSsa.blockPc f base label.val)
    (hot : s.in_cold = false) (term : mach.vtype s selector = ok .Term)
    (loaded : mach.get s selector s.ri.s1 = ok (.Ok key, s))
    (linearPath : mach.switch_opt.select s key .Exact arms.deref fallback fallbackArgs.deref =
      ok (.Ok false, s))
    (lowered : mach.switch_opt.emit_linear_cases s .Exact key s.ri.s0 arms.deref = ok (.Ok (), linear))
    (defaultMoves : mach.edge_moves linear fallback fallbackArgs.deref = ok (.Ok (), linear))
    (selected : mach.sel_term s (.Switch selector .Exact arms fallback fallbackArgs) = ok (.Ok (), out))
    (nativePC : native.pc = s.ops.val.length) (gpr : IsGpr key)
    (labels : ∀ label, label = fallback ∨ label ∈ rows.map Prod.snd →
      ∃ pc, LabelAt (out.ops.val ++ tail) label pc) :
    let label := exactBlockChoice input arms.val fallback
    ∃ (finish : MState),
      step runtime program targetState =
        .next [] (targetState.atPc (CoreToFullSsa.blockPc f base label.val)) ∧
      Star (machLTS (out.ops.val ++ tail)) native [] finish ∧
      finish.regs = native.regs ∧ finish.mem = native.mem ∧
      LabelAt (out.ops.val ++ tail) label finish.pc := by
  let destination := exactBlockChoice input arms.val fallback
  have sameLabel := exact_select_native_label (fallback := fallback) encoded paired
  have valid : destination = fallback ∨ destination ∈ rows.map Prod.snd := by
    rw [← directIntegerArm_labels paired]
    exact exactBlockChoice_mem input arms.val fallback
  have ssaRun := linked_exact_switch_step runtime linked member placed head atBlock control ssaPoint read
    (directIntegerArm_empty paired) noDefaultArgs (forward destination valid)
  obtain ⟨finish, executed, registers, memory, label⟩ :=
    sel_term_switch_direct hot term loaded linearPath lowered defaultMoves selected paired.length_eq
      (fun i _ _ atArm atRow => paired_arm_at paired i atArm atRow) nativePC gpr labels
  rw [nativeWord, sameLabel] at label
  exact ⟨finish, ssaRun, executed, registers, memory, label⟩

end BeamcProofs.Sim.EndToEnd
