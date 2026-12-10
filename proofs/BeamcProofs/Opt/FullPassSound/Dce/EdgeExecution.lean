import BeamcProofs.Opt.Preserve.Facts
import BeamcProofs.Opt.FullPassSound.Dce.ReferenceCode
import BeamcProofs.Opt.FullPassSound.Dce.OperandFacts
import BeamcProofs.Opt.FullPassSound.Gvn.WholeExecution
import BeamcProofs.Opt.Extracted.InstDceFull
import BeamcProofs.Opt.FullPassSound.Gvn.DefinedReads

namespace BeamcProofs.Opt.FullPassSound.Dce

open Spec FullMachine FullSsa
open Gvn (StateAgreement StepAgreement)
open Extracted.InstDceFull (Agree filtered_writes readArguments writeArguments)

def RetainedArguments (live : Nat → Bool) (source target : RegFile) (edge : Edge) : Prop :=
  ∀ slot arg, (slot, arg) ∈ edge.arguments → live slot = true →
    arg.read source = arg.read target

/-- Reading a discarded argument must succeed on an actual selected edge. -/
def DroppedArgumentsReadable (live : Nat → Bool) (regs : RegFile) (edge : Edge) : Prop :=
  ∀ slot arg, (slot, arg) ∈ edge.arguments → live slot = false →
    ∃ value, arg.read regs = some value

private theorem readArguments_cons (regs : RegFile) (slot : Nat) (arg : Operand)
    (rest : List (Nat × Operand)) :
    readArguments regs ((slot, arg) :: rest) =
      (arg.read regs).bind (fun value => (readArguments regs rest).map ((slot, value) :: ·)) := by
  simp only [readArguments, List.mapM_cons, Option.bind_eq_bind]
  generalize rest.mapM (fun (dest, operand) => (operand.read regs).map (dest, ·)) = values
  cases arg.read regs <;> cases values <;> rfl

private theorem read_filtered_arguments (live : Nat → Bool) {source target : RegFile}
    {args : List (Nat × Operand)}
    (kept : ∀ slot arg, (slot, arg) ∈ args → live slot = true → arg.read source = arg.read target)
    (dropped : ∀ slot arg, (slot, arg) ∈ args → live slot = false → ∃ value, arg.read source = some value) :
    readArguments target (args.filter (fun pair => live pair.1)) =
      (readArguments source args).map (List.filter (fun pair => live pair.1)) := by
  induction args with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨slot, arg⟩
    have tail := ih
      (fun d a member => kept d a (List.mem_cons_of_mem _ member))
      (fun d a member => dropped d a (List.mem_cons_of_mem _ member))
    cases keep : live slot
    · obtain ⟨value, read⟩ := dropped slot arg (List.mem_cons_self ..) keep
      simp only [List.filter_cons, keep, Bool.false_eq_true, ite_false, tail, readArguments_cons, read]
      cases readArguments source rest <;> simp [keep]
    · have same := kept slot arg (List.mem_cons_self ..) keep
      simp only [List.filter_cons, keep, ite_true, readArguments_cons, tail, ← same]
      cases arg.read source <;> cases readArguments source rest <;> simp [keep]

theorem filtered_edge_match {layout : PcLayout} {live : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World}
    (states : StateAgreement layout (fun slot => !live slot) masks source target)
    (runtime : Runtime World) (edge : Edge)
    (kept : RetainedArguments live source.frame.regs target.frame.regs edge)
    (dropped : DroppedArgumentsReadable live source.frame.regs edge)
    (direction : layout source.currentModule edge.target ≤ target.frame.point.pc ↔
      edge.target ≤ source.frame.point.pc) :
    StepAgreement layout (fun slot => !live slot) masks
      (execEdge runtime source edge)
      (execEdge runtime target (filterEdge (layout source.currentModule) live edge)) := by
  have reads := read_filtered_arguments live kept dropped
  unfold execEdge
  change StepAgreement layout (fun slot => !live slot) masks
    (match readArguments source.frame.regs edge.arguments with
     | none => .stuck
     | some values => jump runtime (source.withRegs (writeArguments source.frame.regs values)) edge.target)
    (match readArguments target.frame.regs (edge.arguments.filter (fun pair => live pair.1)) with
     | none => .stuck
     | some values => jump runtime (target.withRegs (writeArguments target.frame.regs values))
        (layout source.currentModule edge.target))
  rw [reads]
  cases readArguments source.frame.regs edge.arguments with
  | none => exact .stuck
  | some values =>
    have agree : Agree live source.frame.regs target.frame.regs := by
      intro slot needed
      exact states.frame.registers slot (by simp [needed])
    have updated := filtered_writes agree values
    exact (states.withRegs (fun slot needed => updated slot (by simpa using needed))).jump
      runtime edge.target direction

theorem filtered_conditional_match {layout : PcLayout} {live : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World}
    (states : StateAgreement layout (fun slot => !live slot) masks source target)
    (runtime : Runtime World) (before after : Program) (condition : Operand) (yes no : Edge)
    (sameCondition : condition.read source.frame.regs = condition.read target.frame.regs)
    (kept : ∀ flag : Bool, RetainedArguments live source.frame.regs target.frame.regs
      (if flag then yes else no))
    (dropped : ∀ flag : Bool, condition.read source.frame.regs = some (.bool flag) →
      DroppedArgumentsReadable live source.frame.regs (if flag then yes else no))
    (direction : ∀ flag : Bool, let point := (if flag then yes else no).target
      layout source.currentModule point ≤ target.frame.point.pc ↔ point ≤ source.frame.point.pc) :
    StepAgreement layout (fun slot => !live slot) masks
      (execTerm runtime before source (.condBr condition yes no))
      (execTerm runtime after target (.condBr condition (filterEdge (layout source.currentModule) live yes)
        (filterEdge (layout source.currentModule) live no))) := by
  simp only [execTerm, ← sameCondition]
  cases conditionValue : condition.read source.frame.regs with
  | none => exact .stuck
  | some value =>
    cases value <;> try exact .stuck
    rename_i flag
    have matched := filtered_edge_match states runtime _ (kept flag)
      (dropped flag conditionValue) (direction flag)
    cases flag <;> exact matched

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Ssa (termTargets)
open BeamcCore.Opt.InterfProofs (bmem)
open Extracted.CoreToFullSsa (Link edge operand slot)
open Gvn (RegistersAgree instructionCount)

private theorem arm_arguments_agree {original optimized : ssa.SsaFunction}
    (selection : Selection original optimized) (definitions : ProductionDefinitions original selection.defs)
    (fit : original.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ original.blocks.val, noSwitch block.term)
    (widths : ∀ block ∈ original.blocks.val, block.params.val.length ≤ 2 ^ 32)
    {row base : Nat} {block : ssa.SsaBlock} {entry : List ssa.ValId} {arm : U32}
    {dest : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId} {actual : Edge}
    (atRow : original.blocks.val[row]? = some block)
    (listed : (arm, dest, args) ∈ referenceArms block.term)
    (lowered : edge original base entry dest args.val = some actual)
    {source target : RegFile}
    (regs : RegistersAgree (fun slot => !liveSlot selection.live entry slot) source target) :
    RetainedArguments (liveSlot selection.live entry) source target actual := by
  cases atDest : original.blocks.val[dest.val]? with
  | none => simp [edge, atDest] at lowered
  | some destination =>
    obtain ⟨_, rfl⟩ := lower_edge_at atDest lowered
    intro d arg member kept
    obtain ⟨⟨parameter, input⟩, raw, equal⟩ := List.mem_map.mp member
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj equal
    rw [liveSlot_value] at kept
    obtain ⟨position, atParam, atArg⟩ := zip_coordinates raw
    have predFit : row < 2 ^ UScalarTy.U32.numBits :=
      (List.getElem?_eq_some_iff.mp atRow).1.trans_le fit
    have paramFit : position < 2 ^ UScalarTy.U32.numBits :=
      (List.getElem?_eq_some_iff.mp atParam).1.trans_le
        (widths _ (List.mem_of_getElem? atDest))
    let pred : U32 := UScalar.ofNatCore row predFit
    let index : U32 := UScalar.ofNatCore position paramFit
    have predValue : pred.val = row := UScalar.ofNatCore_val_eq ..
    have indexValue : index.val = position := UScalar.ofNatCore_val_eq ..
    have inputLive := selection.edge_input_live definitions fit supported (pred := pred) (index := index)
      (by rwa [predValue]) atDest listed (by rwa [indexValue]) (by rwa [indexValue]) kept
    apply regs (slot entry input)
    change (!liveSlot selection.live entry (slot entry input)) = false
    change bmem selection.live input.val = true at inputLive
    rw [liveSlot_value, inputLive]
    rfl

/-- This premise is demanded only when the condition actually selects the
normal edge in the source machine. -/
def ConditionalArgumentsReadable (live : Nat → Bool) (regs : RegFile) (body : Term) : Prop :=
  match body with
  | .condBr condition yes no => ∀ flag : Bool, condition.read regs = some (.bool flag) →
      DroppedArgumentsReadable live regs (if flag then yes else no)
  | _ => True

theorem normal_terminator_match {original optimized : ssa.SsaFunction}
    (selection : Selection original optimized) (definitions : ProductionDefinitions original selection.defs)
    (fit : original.blocks.val.length ≤ 2 ^ 32)
    (supported : ∀ block ∈ original.blocks.val, noSwitch block.term)
    (widths : ∀ block ∈ original.blocks.val, block.params.val.length ≤ 2 ^ 32)
    {row base : Nat} {block : ssa.SsaBlock} {entry : List ssa.ValId} {link : Link} {body : Term}
    (atRow : original.blocks.val[row]? = some block)
    (normal : termTargets block.term ≠ [])
    (lowered : Extracted.CoreToFullSsa.term original base entry (fun _ => none) block.term link = some body)
    {layout : PcLayout} {masks : List (Nat → Bool)} {source target : State World}
    (states : StateAgreement layout (fun slot => !liveSlot selection.live entry slot) masks source target)
    (dropped : ConditionalArgumentsReadable (liveSlot selection.live entry) source.frame.regs body)
    (direction : ∀ pc, layout source.currentModule pc ≤ target.frame.point.pc ↔ pc ≤ source.frame.point.pc)
    (runtime : Runtime World) (before after : Program) :
    StepAgreement layout (fun slot => !liveSlot selection.live entry slot) masks
      (execTerm runtime before source body)
      (exec runtime after target (loweredExit (layout source.currentModule)
        (liveSlot selection.live entry) block.term body)) := by
  have hasNormal := supported _ (List.mem_of_getElem? atRow)
  cases shape : block.term <;> simp [shape, termTargets, noSwitch] at normal hasNormal
  all_goals rw [shape] at lowered
  case Jump dest args =>
    obtain ⟨jump, lowerEdge, rfl⟩ := normal_jump_lowering lowered
    have same := arm_arguments_agree selection definitions fit supported widths atRow
      (arm := opt.ir.ARM_JUMP) (by simp [shape, referenceArms]) lowerEdge states.frame.registers
    have kept (flag : Bool) : RetainedArguments (liveSlot selection.live entry)
        source.frame.regs target.frame.regs (if flag then jump else jump) := by
      cases flag <;> exact same
    simp only [loweredExit, termTargets, List.cons_ne_nil, ite_false, filterBlock, exec]
    exact filtered_conditional_match states runtime before after _ jump jump rfl kept dropped
      (fun flag => direction (if flag then jump else jump).target)
  case Branch cond yes ys no ns =>
    obtain ⟨yesEdge, noEdge, yesAt, noAt, rfl⟩ := normal_branch_lowering lowered
    have yesReads := arm_arguments_agree selection definitions fit supported widths atRow
      (arm := opt.ir.ARM_THEN) (by simp [shape, referenceArms]) yesAt states.frame.registers
    have noReads := arm_arguments_agree selection definitions fit supported widths atRow
      (arm := opt.ir.ARM_ELSE) (by simp [shape, referenceArms]) noAt states.frame.registers
    have kept (flag : Bool) : RetainedArguments (liveSlot selection.live entry)
        source.frame.regs target.frame.regs (if flag then yesEdge else noEdge) := by
      cases flag
      · exact noReads
      · exact yesReads
    have condLive : bmem selection.live cond.val = true := by
      apply selection.terminator_root_live (List.mem_of_getElem? atRow)
      rw [shape]
      rfl
    have same : (operand entry cond).read source.frame.regs = (operand entry cond).read target.frame.regs :=
      states.frame.registers (slot entry cond) (by rw [liveSlot_value, condLive]; rfl)
    simp only [loweredExit, termTargets, List.cons_ne_nil, ite_false, filterBlock, exec]
    exact filtered_conditional_match states runtime before after _ yesEdge noEdge same kept dropped
      (fun flag => direction (if flag then yesEdge else noEdge).target)

theorem normal_terminator_shape {original : ssa.SsaFunction}
    {base : Nat} {term : ssa.SsaTerm} {entry : List ssa.ValId} {link : Link} {body : Term}
    (normal : termTargets term ≠ []) (supported : noSwitch term)
    (lowered : Extracted.CoreToFullSsa.term original base entry (fun _ => none) term link = some body) :
    ∃ cond yes no, body = .condBr cond yes no := by
  cases term <;> simp [termTargets, noSwitch] at normal supported
  case Jump =>
    obtain ⟨edge, _, rfl⟩ := normal_jump_lowering lowered
    exact ⟨_, edge, edge, rfl⟩
  case Branch =>
    obtain ⟨yes, no, _, _, rfl⟩ := normal_branch_lowering lowered
    exact ⟨_, yes, no, rfl⟩

/-- **The dropped arguments are defined.** At a normal terminator of a
verified function, in an activation that received its entry arguments,
every argument of the edge the condition selects reads a value. -/
theorem normal_terminator_readable {program : Program} {original : ssa.SsaFunction} {base : Nat}
    (code : Gvn.ReferenceFunctionCode program original base) (resolve : code.resolve = fun _ => none)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts original)
    (fits : Gvn.instructionCount original.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, BeamcCore.Opt.ssa.verify.build_segments original = .ok graph →
      graph.slist.val.length < 2 ^ 32)
    {row : Nat} {block : BeamcCore.Opt.ssa.SsaBlock} (rowAt : original.blocks.val[row]? = some block)
    (normal : termTargets block.term ≠ []) (supported : noSwitch block.term) {body : Term}
    (lowered : Extracted.CoreToFullSsa.term original base code.entry.params.val (fun _ => none) block.term
      code.link = some body)
    {runtime : Runtime World} {process : Process World} {args : List FullVal}
    {callers : List Continuation} {state : State World}
    (run : Gvn.ReferenceRun code.cfg runtime program process args callers state)
    (filled : code.entry.params.val.length ≤ args.length)
    (located : state.frame.point.pc = Extracted.CoreToFullSsa.blockPc original base row + block.instrs.val.length)
    (live : Nat → Bool) : ConditionalArgumentsReadable live state.frame.regs body := by
  have resolved := lowered
  rw [← resolve] at resolved
  cases term : block.term <;> simp [termTargets, noSwitch, term] at normal supported
  case Jump =>
    rw [term] at lowered resolved
    obtain ⟨edge, edgeAt, rfl⟩ := normal_jump_lowering lowered
    intro flag _ slot arg member _
    have member' : (slot, arg) ∈ edge.arguments := by cases flag <;> simpa using member
    exact code.edge_argument_defined accepted fits edgesFit rowAt (term ▸ resolved) run filled located
      (.inl rfl) ⟨_, _, edgeAt⟩ member'
  case Branch =>
    rw [term] at lowered resolved
    obtain ⟨yes, no, yesAt, noAt, rfl⟩ := normal_branch_lowering lowered
    intro flag _ slot arg member _
    cases flag
    · exact code.edge_argument_defined accepted fits edgesFit rowAt (term ▸ resolved) run filled located
        (.inr rfl) ⟨_, _, noAt⟩ member
    · exact code.edge_argument_defined accepted fits edgesFit rowAt (term ▸ resolved) run filled located
        (.inl rfl) ⟨_, _, yesAt⟩ member

end BeamcProofs.Opt.FullPassSound.Dce
