import BeamcProofs.Opt.Extracted.ForwardCode
import BeamcProofs.Opt.Extracted.MergeBlocksReplay
/-
  The code of `f_F` at each PC of `f`.

  Every instruction of `f_F` is the lowered instruction of `f` with its
  operands resolved. A lowered conditional also drops the bindings of the
  parameters of chosen blocks; every other terminator is resolved only.
-/

namespace BeamcProofs.Opt.Extracted.ForwardAlias

open Aeneas Aeneas.Std Result BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Opt.FullPassSound
open BeamcProofs.Opt.FullPassSound.Gvn
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc slot operand)
open BeamcProofs.Ssa (bind_eq_ok)
open MergeBlocksPreds
open MergeBlocksEntry

/-- Chosen blocks as merge chains: a chosen block has an empty chain. -/
def dropChains (drop : Nat → Bool) (c : Nat) : List Nat := if drop c then [] else [c]

theorem absorbed_param_iff {f : ssa.SsaFunction} {drop : Nat → Bool} {w : ssa.ValId} :
    AbsorbedParam f (dropChains drop) w ↔ ForwardedParam f (fun c => drop c = true) w := by
  constructor
  · rintro ⟨b, k, blkB, empty, inside, atB, param⟩
    refine ⟨b, k, blkB, ?_, inside, atB, param⟩
    unfold dropChains at empty
    cases h : drop b <;> simp [h] at empty ⊢
  · rintro ⟨b, k, blkB, gone, inside, atB, param⟩
    exact ⟨b, k, blkB, by simp [dropChains, gone], inside, atB, param⟩

/-- An edge with its operands read through `read`. -/
def readEdge (read : Operand → Operand) (e : Edge) : Edge :=
  ⟨e.target, e.arguments.map fun (slot, value) => (slot, read value)⟩

/-- The block that replaces a lowered terminator of `f` in `f_F`. -/
def filteredBlock (read : Operand → Operand) (live : Nat → Bool) : Term → Block
  | .condBr cond yes no =>
    .control (.condBr (read cond) (Dce.filterEdge id live (readEdge read yes)) (Dce.filterEdge id live (readEdge read no)))
  | other => rewriteBlock id read (.control other)


/-- Only `Jump` and `Branch` lower to a conditional. -/
theorem lowered_cond_arm {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {resolve : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {term : ssa.SsaTerm}
    {c : Operand} {y n : Edge}
    (lowered : CoreToFullSsa.term f base entry resolve term link = some (.condBr c y n)) :
    (∃ d args, term = .Jump d args) ∨ ∃ cond yes ys no ns, term = .Branch cond yes ys no ns := by
  cases term with
  | Jump d args => exact .inl ⟨d, args, rfl⟩
  | Branch cond yes ys no ns => exact .inr ⟨cond, yes, ys, no, ns, rfl⟩
  | TailCallDirect callee args =>
    exfalso
    simp only [CoreToFullSsa.term] at lowered
    split at lowered
    · rcases CoreToFullSsa.directCall_relocate_info (Rel := fun _ _ _ _ => True) lowered lowered
        (fun id fS pcS found => ⟨fS, pcS, found, rfl, rfl, rfl, rfl, rfl, fun _ => trivial⟩)
        (fun _ _ _ => rfl) with ⟨_, _, reps, shape, _, _⟩ | ⟨_, _, shape, _⟩
      · cases reps <;> cases shape
      · cases shape
    · cases h : resolve callee <;> simp [h] at lowered
  | _ => exfalso; simp [CoreToFullSsa.term] at lowered

/-! ### A resolved conditional with filtered bindings -/

private theorem readArguments_cons (regs : RegFile) (slot : Nat) (arg : Operand)
    (rest : List (Nat × Operand)) :
    InstDceFull.readArguments regs ((slot, arg) :: rest) =
      (arg.read regs).bind (fun value => (InstDceFull.readArguments regs rest).map ((slot, value) :: ·)) := by
  simp only [InstDceFull.readArguments, List.mapM_cons, Option.bind_eq_bind]
  generalize rest.mapM (fun (dest, operand) => (operand.read regs).map (dest, ·)) = values
  cases arg.read regs <;> cases values <;> rfl

private theorem read_resolved_filtered (live : Nat → Bool) (read : Operand → Operand) {source target : RegFile}
    {args : List (Nat × Operand)}
    (kept : ∀ slot arg, (slot, arg) ∈ args → live slot = true → (read arg).read target = arg.read source)
    (dropped : ∀ slot arg, (slot, arg) ∈ args → live slot = false → ∃ value, arg.read source = some value) :
    InstDceFull.readArguments target ((args.map fun (slot, value) => (slot, read value)).filter (fun pair => live pair.1)) =
      (InstDceFull.readArguments source args).map (List.filter (fun pair => live pair.1)) := by
  induction args with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨slot, arg⟩
    have tail := ih
      (fun d a member => kept d a (List.mem_cons_of_mem _ member))
      (fun d a member => dropped d a (List.mem_cons_of_mem _ member))
    cases keep : live slot
    · obtain ⟨value, readValue⟩ := dropped slot arg (List.mem_cons_self ..) keep
      simp only [List.map_cons, List.filter_cons, keep, Bool.false_eq_true, ite_false, tail, readArguments_cons,
        readValue]
      cases InstDceFull.readArguments source rest <;> simp [keep]
    · have same := kept slot arg (List.mem_cons_self ..) keep
      simp only [List.map_cons, List.filter_cons, keep, ite_true, readArguments_cons, tail, same]
      cases arg.read source <;> cases InstDceFull.readArguments source rest <;> simp [keep]

theorem resolved_filtered_edge_match {World : Type} {layout : PcLayout} {live : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World}
    (states : StateAgreement layout (fun slot => !live slot) masks source target)
    (runtime : Runtime World) (read : Operand → Operand) (edge : Edge)
    (kept : ∀ slot arg, (slot, arg) ∈ edge.arguments → live slot = true →
      (read arg).read target.frame.regs = arg.read source.frame.regs)
    (dropped : Dce.DroppedArgumentsReadable live source.frame.regs edge)
    (direction : layout source.currentModule edge.target ≤ target.frame.point.pc ↔
      edge.target ≤ source.frame.point.pc) :
    StepAgreement layout (fun slot => !live slot) masks
      (execEdge runtime source edge)
      (execEdge runtime target (Dce.filterEdge (layout source.currentModule) live (readEdge read edge))) := by
  have reads := read_resolved_filtered live read kept dropped
  unfold execEdge
  change StepAgreement layout (fun slot => !live slot) masks
    (match InstDceFull.readArguments source.frame.regs edge.arguments with
     | none => .stuck
     | some values => jump runtime (source.withRegs (InstDceFull.writeArguments source.frame.regs values)) edge.target)
    (match InstDceFull.readArguments target.frame.regs
        ((edge.arguments.map fun (slot, value) => (slot, read value)).filter (fun pair => live pair.1)) with
     | none => .stuck
     | some values => jump runtime (target.withRegs (InstDceFull.writeArguments target.frame.regs values))
        (layout source.currentModule edge.target))
  rw [reads]
  cases InstDceFull.readArguments source.frame.regs edge.arguments with
  | none => exact .stuck
  | some values =>
    have agree : InstDceFull.Agree live source.frame.regs target.frame.regs := by
      intro slot needed
      exact states.frame.registers slot (by simp [needed])
    have updated := InstDceFull.filtered_writes agree values
    exact (states.withRegs (fun slot needed => updated slot (by simpa using needed))).jump
      runtime edge.target direction

theorem resolved_filtered_conditional_match {World : Type} {layout : PcLayout} {live : Nat → Bool}
    {masks : List (Nat → Bool)} {source target : State World}
    (states : StateAgreement layout (fun slot => !live slot) masks source target)
    (runtime : Runtime World) (before after : Program) (read : Operand → Operand) (condition : Operand)
    (yes no : Edge)
    (sameCondition : (read condition).read target.frame.regs = condition.read source.frame.regs)
    (kept : ∀ flag : Bool, ∀ slot arg, (slot, arg) ∈ (if flag then yes else no).arguments → live slot = true →
      (read arg).read target.frame.regs = arg.read source.frame.regs)
    (dropped : ∀ flag : Bool, condition.read source.frame.regs = some (.bool flag) →
      Dce.DroppedArgumentsReadable live source.frame.regs (if flag then yes else no))
    (direction : ∀ flag : Bool, let point := (if flag then yes else no).target
      layout source.currentModule point ≤ target.frame.point.pc ↔ point ≤ source.frame.point.pc) :
    StepAgreement layout (fun slot => !live slot) masks
      (execTerm runtime before source (.condBr condition yes no))
      (execTerm runtime after target (.condBr (read condition)
        (Dce.filterEdge (layout source.currentModule) live (readEdge read yes))
        (Dce.filterEdge (layout source.currentModule) live (readEdge read no)))) := by
  simp only [execTerm, sameCondition]
  cases conditionValue : condition.read source.frame.regs with
  | none => exact .stuck
  | some value =>
    cases value <;> try exact .stuck
    rename_i flag
    have matched := resolved_filtered_edge_match states runtime read _ (kept flag)
      (dropped flag conditionValue) (direction flag)
    cases flag <;> exact matched

/-- The edges of a lowered conditional are lowered edges of the function. -/
theorem cond_edges_lowered {f : ssa.SsaFunction} {base : Nat} {entry : List ssa.ValId}
    {resolve : ssa.FuncId → Option Nat} {link : CoreToFullSsa.Link} {term : ssa.SsaTerm}
    {c : Operand} {y n : Edge}
    (lowered : CoreToFullSsa.term f base entry resolve term link = some (.condBr c y n)) {e : Edge}
    (which : e = y ∨ e = n) : ∃ d targetArgs, CoreToFullSsa.edge f base entry d targetArgs = some e := by
  rcases lowered_cond_arm lowered with ⟨d, args, rfl⟩ | ⟨cond, yes, ys, no, ns, rfl⟩
  · simp only [CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at lowered
    obtain ⟨e', built, same⟩ := lowered
    injection same with _ first second
    rcases which with rfl | rfl
    · exact ⟨d, args.val, first ▸ built⟩
    · exact ⟨d, args.val, second ▸ built⟩
  · simp only [CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at lowered
    obtain ⟨ey, builtY, en, builtN, same⟩ := lowered
    injection same with _ first second
    rcases which with rfl | rfl
    · exact ⟨yes, ys.val, first ▸ builtY⟩
    · exact ⟨no, ns.val, second ▸ builtN⟩

section Code

variable {input : ssa.SsaProgram} {fi : Usize} {f fs : ssa.SsaFunction} {drop : Nat → Bool}
  {resolved : Slice ssa.ValId} {preds : alloc.vec.Vec U32}
  {sourceAt : input.functions.val[fi.val]? = some f} {sameHeader : fs = { f with blocks := fs.blocks }}
  {rewritten : RewrittenBlocks resolved f.blocks fs.blocks} {source target : Program}

local notation "fwdEdit" => forwardEdit (drop := drop) sourceAt sameHeader rewritten

/-- An instruction of `f_A` is the lowered instruction of `f` with its
operands resolved. -/
theorem forward_code_instruction (shape : DropShape f preds drop)
    (typed : ∀ {old new : ssa.ValId}, opt.ir.r old resolved = ok new →
      f.val_types.val[old.val]? = f.val_types.val[new.val]?)
    (code : ReferenceEditCode fwdEdit source target)
    {row column : Nat} {blk : ssa.SsaBlock} {i : ssa.SsaInstr} {body : Block}
    (atRow : f.blocks.val[row]? = some blk) (atInstr : blk.instrs.val[column]? = some i)
    (lowered : CoreToFullSsa.instr f (fwdEdit).referenceBase code.original.entry.params.val i
      code.original.link = some body) :
    (target.blocks f.mod_atom.val)[(fwdEdit).pcLayout f.mod_atom.val
        (blockPc f (fwdEdit).referenceBase row + column)]? =
      some (rewriteBlock ((fwdEdit).pcLayout f.mod_atom.val)
        (rewriteReferenceOperand code.original.entry.params.val resolved) body) := by
  obtain ⟨out, _, same, atA⟩ := forward_row (drop := drop) rewritten atRow
  have outInstr : (dropRow drop row out).instrs.val[column]? = some (substInstr resolved i) := by
    simp only [dropRow, RewrittenInstructions.map_eq same.code, List.getElem?_map, atInstr, Option.map_some]
  obtain ⟨actual, read, compiled⟩ := code.updated.instruction_at atA outInstr
  rw [code.entryParams, code.updatedLink] at compiled
  rw [code.originalLink] at lowered
  have moved := forward_link_relocation (drop := drop) sourceAt sameHeader rewritten
  have identity : (fwdEdit).pcLayout f.mod_atom.val = id := funext (FunctionEdit.pcLayout_all fwdEdit rfl _)
  have types : (forwardFunction drop fs).val_types = f.val_types := by
    change fs.val_types = f.val_types
    rw [sameHeader]
  have relocated := forward_instruction_lowering shape rewritten types moved identity atRow atInstr
    (substInstr_spec resolved i) (fwdEdit).referenceBase code.original.entry.params.val
  rw [lower_instruction_substitution (substInstr_spec resolved i) typed, lowered, Option.map_some,
    Option.map_some] at relocated
  have correct := Option.some.inj (compiled.symm.trans relocated)
  rw [rewriteBlock_comp] at correct
  have shaped : actual = rewriteBlock ((fwdEdit).pcLayout f.mod_atom.val)
      (rewriteReferenceOperand code.original.entry.params.val resolved) body := correct
  have place : (fwdEdit).pcLayout f.mod_atom.val (blockPc f (fwdEdit).referenceBase row + column) =
      blockPc (forwardFunction drop fs) (fwdEdit).referenceBase row + column := by
    rw [identity, forward_blockPc rewritten]
    rfl
  rw [place, ← shaped]
  have moduleAt : (forwardFunction drop fs).mod_atom = f.mod_atom := (fwdEdit).header.modAtom
  rw [← moduleAt]
  exact read


/-- A slot of a parameter of a block that is not chosen is live. -/
theorem kept_param_live (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup) (entry : List ssa.ValId)
    {d : Nat} {blkD : ssa.SsaBlock} (atD : f.blocks.val[d]? = some blkD) (kept : drop d = false)
    {p : ssa.ValId} (param : p ∈ blkD.params.val) :
    absorbedMask f (dropChains drop) entry (slot entry p) = false :=
  absorbedMask_false fun ⟨b, _, blkB, empty, _, atB, paramB⟩ => by
    have same := params_owner unique atB atD (List.mem_of_getElem? paramB) param
    subst same
    simp [dropChains, kept] at empty

/-- A slot of a parameter of a chosen block is masked. -/
theorem dropped_param_masked (entry : List ssa.ValId) {d : Nat} {blkD : ssa.SsaBlock}
    (inside : d < f.blocks.val.length) (atD : f.blocks.val[d]? = some blkD) (gone : drop d = true)
    {k : Nat} {p : ssa.ValId} (param : blkD.params.val[k]? = some p) :
    absorbedMask f (dropChains drop) entry (slot entry p) = true := by
  unfold absorbedMask
  simp only [decide_eq_true_eq]
  exact ⟨p, ⟨d, k, blkD, by simp [dropChains, gone], inside, atD, param⟩, rfl⟩

/-- The lowered edge into block `d` of `f_F` with the arm arguments it passes. -/
private theorem arm_edge_code (unique : (f.blocks.val.flatMap verifierBlockDefinitions).Nodup)
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) {base : Nat} {entry : List ssa.ValId}
    (read : Operand → Operand) (d : ssa.BlockId) (args args' : alloc.vec.Vec ssa.ValId) {e e' : Edge}
    (oldEdge : CoreToFullSsa.edge f base entry d args.val = some e)
    (midEdge : CoreToFullSsa.edge f base entry d args'.val = some e')
    (resolvedEdge : e' = readEdge read e)
    {e'' : Edge}
    (newEdge : CoreToFullSsa.edge (forwardFunction drop fs) base entry d
      (if drop d.val then alloc.vec.Vec.new ssa.ValId else args').val = some e'') :
    e'' = Dce.filterEdge id (fun s => !absorbedMask f (dropChains drop) entry s) (readEdge read e) := by
  obtain ⟨blkD, atD, eTarget, eArguments⟩ := jump_edge_arguments oldEdge
  have inside := (List.getElem?_eq_some_iff.mp atD).1
  obtain ⟨out, _, same, atF⟩ := forward_row (drop := drop) rewritten atD
  by_cases gone : drop d.val = true
  · simp only [gone, ite_true, alloc.vec.Vec.new, CoreToFullSsa.edge, atF, dropRow, Option.bind_eq_bind,
      Option.bind_some] at newEdge
    simp at newEdge
    subst newEdge
    simp only [Dce.filterEdge, readEdge, eTarget, id, forward_blockPc rewritten]
    congr 1
    rw [eArguments]
    apply Eq.symm
    apply List.filter_eq_nil_iff.mpr
    intro pair member
    simp only [List.map_map, List.mem_map] at member
    obtain ⟨⟨p, x⟩, inZip, rfl⟩ := member
    obtain ⟨k, atK, _⟩ := zip_member inZip
    simp [dropped_param_masked entry inside atD gone atK]
  · have keep : d.val < f.blocks.val.length → drop d.val = false := fun _ => by simpa using gone
    rw [if_neg gone, edge_congr (forward_params rewritten keep) (forward_blockPc rewritten base d.val),
      midEdge] at newEdge
    cases Option.some.inj newEdge
    rw [resolvedEdge]
    have kept : drop d.val = false := by simpa using gone
    simp only [Dce.filterEdge, readEdge, id]
    congr 1
    apply Eq.symm
    apply List.filter_eq_self.mpr
    intro pair member
    rw [eArguments] at member
    simp only [List.mem_map] at member
    obtain ⟨⟨slot', value⟩, inner, rfl⟩ := member
    obtain ⟨⟨p, x⟩, inZip, equal⟩ := inner
    cases equal
    simp [kept_param_live unique entry atD kept (List.of_mem_zip inZip).1]

/-- The terminator of `f_F` is the lowered terminator of `f` with its
operands resolved, and a conditional drops the bindings of chosen blocks. -/
theorem forward_code_terminator_facts (shape : DropShape f preds drop)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (code : ReferenceEditCode fwdEdit source target)
    {row : Nat} {blk : ssa.SsaBlock} {old : Term} (atRow : f.blocks.val[row]? = some blk)
    (lowered : CoreToFullSsa.term f (fwdEdit).referenceBase code.original.entry.params.val code.original.resolve
      blk.term code.original.link = some old) :
    (target.blocks f.mod_atom.val)[(fwdEdit).pcLayout f.mod_atom.val
        (blockPc f (fwdEdit).referenceBase row + blk.instrs.val.length)]? =
      some (filteredBlock (rewriteReferenceOperand code.original.entry.params.val resolved)
        (fun s => !absorbedMask f (dropChains drop) code.original.entry.params.val s) old) := by
  let entry := code.original.entry.params.val
  let base := (fwdEdit).referenceBase
  have unique := verified_unique_destinations accepted fits
  obtain ⟨out, _, same, atA⟩ := forward_row (drop := drop) rewritten atRow
  obtain ⟨actual, read, compiled⟩ := code.updated.terminator_at atA
  rw [code.entryParams, code.updatedLink, code.updatedResolve] at compiled
  rw [code.originalLink, code.originalResolve] at lowered
  have moved := forward_link_relocation (drop := drop) sourceAt sameHeader rewritten
  have identity : (fwdEdit).pcLayout f.mod_atom.val = id := funext (FunctionEdit.pcLayout_all fwdEdit rfl _)
  have widthSame : (dropRow drop row out).instrs.val.length = blk.instrs.val.length := same.code.1
  have place : (fwdEdit).pcLayout f.mod_atom.val (blockPc f base row + blk.instrs.val.length) =
      blockPc (forwardFunction drop fs) base row + (dropRow drop row out).instrs.val.length := by
    rw [identity, forward_blockPc rewritten, widthSame]
    rfl
  have moduleAt : (forwardFunction drop fs).mod_atom = f.mod_atom := (fwdEdit).header.modAtom
  have read' : (target.blocks (forwardFunction drop fs).mod_atom.val)[blockPc (forwardFunction drop fs)
      base row + (dropRow drop row out).instrs.val.length]? = some (Block.control actual) := read
  rw [place, ← moduleAt, read']
  congr 1
  have substituted := lower_terminator_substitution (f := f) (base := base) (entry := entry)
    (localEntry := fun _ => none) (link := CoreToFullSsa.programLink (funIndex := none) input) same.term
  rw [lowered] at substituted
  obtain ⟨mid, midLowered⟩ : ∃ mid, CoreToFullSsa.term f base entry (fun _ => none) out.term
      (CoreToFullSsa.programLink (funIndex := none) input) = some mid := by
    cases h : CoreToFullSsa.term f base entry (fun _ => none) out.term (CoreToFullSsa.programLink (funIndex := none) input) with
    | none => rw [h] at substituted; cases substituted
    | some mid => exact ⟨mid, rfl⟩
  simp only [midLowered, Option.map_some, Option.some.injEq] at substituted
  change CoreToFullSsa.term (forwardFunction drop fs) base entry (fun _ => none)
    (dropArms drop out.term) (CoreToFullSsa.programLink (funIndex := none) (forwardProgram input fi drop fs)) = some actual
    at compiled
  have sameTerm := same.term
  cases hT : blk.term with
  | Jump d args =>
    rw [hT] at sameTerm lowered
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at sameTerm
    obtain ⟨args', _, sameTerm⟩ := (bind_eq_ok _ _ _).mp sameTerm
    have outIs : out.term = .Jump d { slice := args' } := (Result.ok_injective sameTerm).symm
    obtain ⟨e, eLowered, rfl⟩ := Dce.normal_jump_lowering lowered
    rw [outIs] at compiled midLowered
    obtain ⟨e', e'Lowered, rfl⟩ := Dce.normal_jump_lowering midLowered
    have resolvedEdge : e' = readEdge (rewriteReferenceOperand entry resolved) e := by
      injection substituted with shape
      injection shape with _ yes
    simp only [dropArms, CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at compiled
    obtain ⟨e'', e''Lowered, rfl⟩ := compiled
    rw [arm_edge_code unique rewritten _ d args _ eLowered e'Lowered resolvedEdge e''Lowered]
    rfl
  | Branch cond yes ys no ns =>
    rw [hT] at sameTerm lowered
    simp only [opt.ir.term_subst_uses, lift, alloc.vec.Vec.deref_mut, bind_ok] at sameTerm
    obtain ⟨cond', _, sameTerm⟩ := (bind_eq_ok _ _ _).mp sameTerm
    obtain ⟨ys', _, sameTerm⟩ := (bind_eq_ok _ _ _).mp sameTerm
    obtain ⟨ns', _, sameTerm⟩ := (bind_eq_ok _ _ _).mp sameTerm
    have outIs := (Result.ok_injective sameTerm).symm
    rw [outIs] at compiled midLowered
    simp only [dropArms, CoreToFullSsa.term, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at lowered midLowered compiled
    obtain ⟨ey, eyLowered, en, enLowered, rfl⟩ := lowered
    obtain ⟨ey', ey'Lowered, en', en'Lowered, rfl⟩ := midLowered
    obtain ⟨ey'', ey''Lowered, en'', en''Lowered, rfl⟩ := compiled
    have resolvedYes : ey' = readEdge (rewriteReferenceOperand entry resolved) ey := by
      injection substituted with shape
      injection shape with _ yes _
    have resolvedNo : en' = readEdge (rewriteReferenceOperand entry resolved) en := by
      injection substituted with shape
      injection shape with _ _ no
    have resolvedCond : operand entry cond' = rewriteReferenceOperand entry resolved (operand entry cond) := by
      injection substituted with shape
      injection shape with condition _ _
    rw [arm_edge_code unique rewritten _ yes ys _ eyLowered ey'Lowered resolvedYes ey''Lowered,
      arm_edge_code unique rewritten _ no ns _ enLowered en'Lowered resolvedNo en''Lowered, resolvedCond]
    rfl
  | Switch => rw [hT] at lowered; simp [CoreToFullSsa.term] at lowered
  | Raise => rw [hT] at lowered; simp [CoreToFullSsa.term] at lowered
  | _ =>
    rw [hT] at sameTerm
    have noEdges : BeamcProofs.Ssa.termTargets out.term = [] := by
      rw [termTargets_substitution sameTerm (by intros; simp)]
      rfl
    have flat : dropArms drop out.term = out.term := by
      cases h : out.term <;> first | rfl | simp [h, BeamcProofs.Ssa.termTargets] at noEdges
    rw [flat] at compiled
    have relocated := moved.exit (base := base) (relocated := base) entry out.term noEdges
    simp only [compiled, midLowered, Option.map_some, Option.some.injEq] at relocated
    rw [← moduleAt] at relocated
    have plain : ∀ c y n, old ≠ .condBr c y n := by
      intro c y n same
      subst same
      rcases lowered_cond_arm lowered with ⟨_, _, jump⟩ | ⟨_, _, _, _, _, branch⟩
      · rw [hT] at jump; cases jump
      · rw [hT] at branch; cases branch
    cases hOld : old with
    | condBr c y n => exact (plain c y n hOld).elim
    | _ =>
      rw [hOld] at substituted
      simp only [filteredBlock]
      rw [relocated, substituted, rewriteBlock_comp, moduleAt, identity]
      rfl

end Code

/-! ### The in-place pass -/

/-- The linked edit `f → f_F`. -/
noncomputable def forwardLinked {input : ssa.SsaProgram} {fi : Usize} {f fs : ssa.SsaFunction}
    {drop : Nat → Bool} {resolved : Slice ssa.ValId} {source target : Program}
    (sourceAt : input.functions.val[fi.val]? = some f)
    (sameHeader : fs = { f with blocks := fs.blocks })
    (rewritten : RewrittenBlocks resolved f.blocks fs.blocks) (external : Exports)
    (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (forwardProgram input fi drop fs)
      ((forwardEdit (drop := drop) sourceAt sameHeader rewritten).pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries input external) :
    LinkedReference (forwardEdit (drop := drop) sourceAt sameHeader rewritten) source target :=
  ⟨external, before, after, entries, forward_closures sourceAt sameHeader rewritten,
    mergeMask f (dropChains drop) (forwardEdit (drop := drop) sourceAt sameHeader rewritten).referenceBase⟩

section Replay

variable {input : ssa.SsaProgram} {fi : Usize} {f fs : ssa.SsaFunction} {drop : Nat → Bool}
  {resolved : Slice ssa.ValId}
  {sourceAt : input.functions.val[fi.val]? = some f} {sameHeader : fs = { f with blocks := fs.blocks }}
  {rewritten : RewrittenBlocks resolved f.blocks fs.blocks} {source target : Program}
  {external : Exports}

local notation "fwdEdit" => forwardEdit (drop := drop) sourceAt sameHeader rewritten

theorem forward_keepPc (base modAtom pc : Nat) : (fwdEdit).keepPc base modAtom pc = true := by
  unfold FunctionEdit.keepPc
  split
  · exact keepRows_all _ _
  · rfl

variable {World : Type} {runtime : Runtime World} {preds : alloc.vec.Vec U32}

theorem forward_code_terminator (shape : DropShape f preds drop)
    (accepted : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (code : ReferenceEditCode fwdEdit source target)
    {row : Nat} {blk : ssa.SsaBlock} {old : Term} (atRow : f.blocks.val[row]? = some blk)
    (lowered : CoreToFullSsa.term f (fwdEdit).referenceBase code.original.entry.params.val code.original.resolve
      blk.term code.original.link = some old) :
    (target.blocks f.mod_atom.val)[(fwdEdit).pcLayout f.mod_atom.val
        (blockPc f (fwdEdit).referenceBase row + blk.instrs.val.length)]? =
      some (filteredBlock (rewriteReferenceOperand code.original.entry.params.val resolved)
        (fun s => !absorbedMask f (dropChains drop) code.original.entry.params.val s) old) :=
  forward_code_terminator_facts shape (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted)
    fits code atRow lowered

/-- **The in-place step.** Each source step of a related pair is matched by
exactly one target step. -/
theorem forward_kept_step_facts (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (forwardProgram input fi drop fs)
      ((fwdEdit).pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries input external) (shape : DropShape f preds drop)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (typed : ∀ {old new : ssa.ValId}, opt.ir.r old resolved = ok new →
      f.val_types.val[old.val]? = f.val_types.val[new.val]?)
    (code : ReferenceEditCode fwdEdit source target)
    (aliases : ScopedAliases code.original runtime resolved)
    (live : ∀ v, ReachableScope code.original v → ∀ w, opt.ir.r v resolved = ok w →
      ¬ AbsorbedParam f (dropChains drop) w)
    (entered : EntryReadable input source f)
    {state compared : State World}
    (related : RelatedExecution (forwardLinked sourceAt sameHeader rewritten external before after entries)
      runtime state compared) :
    MatchedMachineResult (ActivationAgreement (forwardLinked sourceAt sameHeader rewritten external before after
      entries) runtime) (step runtime source state) (step runtime target compared) := by
  obtain ⟨reachable, activation, masks, saved, relation⟩ := related
  have empty := empty_reference_handlers before reachable
  have targetModule := relation.moduleAtom
  have targetPc : compared.frame.point.pc = (fwdEdit).pcLayout state.currentModule state.frame.point.pc :=
    congrArg Point.pc relation.point
  have retained := forward_keepPc (drop := drop) (sourceAt := sourceAt) (sameHeader := sameHeader)
    (rewritten := rewritten) (fwdEdit).referenceBase state.currentModule state.frame.point.pc
  have generic (body : Block) (rewrite : Operand → Operand)
      (old : (source.blocks state.currentModule)[state.frame.point.pc]? = some body)
      (new : (target.blocks state.currentModule)[(fwdEdit).pcLayout state.currentModule state.frame.point.pc]? =
        some (rewriteBlock ((fwdEdit).pcLayout state.currentModule) rewrite body))
      (reads : ∀ arg ∈ Compaction.blockOperands body, (rewrite arg).read compared.frame.regs = arg.read state.frame.regs) :
      MatchedMachineResult (ActivationAgreement (forwardLinked sourceAt sameHeader rewritten external before after
        entries) runtime) (step runtime source state) (step runtime target compared) := by
    have adequacy := reference_code_shape before old
    obtain ⟨_, found, coordinate⟩ := activation.location
    cases Option.some.inj (old.symm.trans found)
    have direct := coordinate.direct_entry activation.originalLink activation.originalResolve
    have moduleAt : state.currentModule = activation.originalFunction.mod_atom.val :=
      activation.history.functionRun.inModule
    rw [← moduleAt] at direct
    rw [step, step, old, targetModule, targetPc, new]
    exact retained_exec_matches activation reachable saved relation empty old adequacy direct retained rewrite reads
  by_cases selected : activation.start = ⟨f.mod_atom.val, (fwdEdit).referenceBase⟩
  · obtain ⟨initial, actuals, history⟩ := activation.selected_reachable_run code.original code.originalResolve
      code.originalLink selected
    have run := history.run
    have moduleAt : state.currentModule = f.mod_atom.val := run.functionRun.inModule
    obtain ⟨body, read, coordinate⟩ : ∃ body, (source.blocks state.currentModule)[state.frame.point.pc]? =
        some body ∧ ReferenceInstructionAt code.original state.frame.point.pc body := by
      rw [moduleAt]
      exact code.original.instruction_location (run.functionRun.inFunction code.original.closed)
    have mask : activation.mask = absorbedMask f (dropChains drop) code.original.entry.params.val := by
      change mergeMask f (dropChains drop) _ activation.start = _
      rw [mergeMask, if_pos selected, entryParams_of_code code.original]
      rfl
    have agree : RegistersAgree (absorbedMask f (dropChains drop) code.original.entry.params.val)
        state.frame.regs compared.frame.regs := mask ▸ relation.frame.registers
    have identityF : (fwdEdit).pcLayout f.mod_atom.val = id := funext (FunctionEdit.pcLayout_all (fwdEdit) rfl _)
    cases coordinate with
    | instruction row column blk instruction body atRow atInstr pc lowered =>
      apply generic body (rewriteReferenceOperand code.original.entry.params.val resolved) read
      · rw [moduleAt, pc]
        exact forward_code_instruction shape typed code atRow atInstr lowered
      · intro arg member
        exact resolved_instruction_reads code.original accepted fits edgesFit aliases live atRow atInstr lowered
          run pc agree member
    | terminator row blk body atRow pc lowered =>
      have new := forward_code_terminator_facts shape accepted fits code atRow lowered
      have termReads (arg : Operand) (member : arg ∈ controlOperands body) :
          (rewriteReferenceOperand code.original.entry.params.val resolved arg).read compared.frame.regs =
            arg.read state.frame.regs :=
        resolved_terminator_reads code.original accepted fits edgesFit aliases live atRow lowered run pc agree member
      cases hBody : body with
      | condBr cond yes no =>
        subst hBody
        let liveSlot := fun s => !absorbedMask f (dropChains drop) code.original.entry.params.val s
        have flip : (fun s => !liveSlot s) = activation.mask := by
          funext s
          simp only [liveSlot, Bool.not_not, mask]
        have relation' : StateAgreement (fwdEdit).pcLayout (fun s => !liveSlot s) masks state compared := by
          rw [flip]
          exact relation
        have direction (pc : Nat) : (fwdEdit).pcLayout state.currentModule pc ≤ compared.frame.point.pc ↔
            pc ≤ state.frame.point.pc := by
          rw [targetPc]
          exact Compaction.jump_direction _ _ _ retained
        have edgeMember (flag : Bool) {pair : Nat × Operand}
            (member : pair ∈ (if flag then yes else no).arguments) :
            pair.2 ∈ controlOperands (.condBr cond yes no) := by
          simp only [controlOperands, List.mem_cons]
          refine .inr (List.mem_flatMap.mpr ⟨if flag then yes else no, by cases flag <;> simp,
            List.mem_map.mpr ⟨pair, member, rfl⟩⟩)
        have filled : code.original.entry.params.val.length ≤ actuals.length := by
          rw [code.original.entry_arity]
          exact history.filled reachable (entered _ (fwdEdit).selected_locations.1)
        have matchStep := resolved_filtered_conditional_match relation' runtime source target
          (rewriteReferenceOperand code.original.entry.params.val resolved) cond yes no
          (termReads cond (by simp [controlOperands]))
          (fun flag slot arg member _ => termReads arg (edgeMember flag member))
          (fun flag _ slot arg member _ => by
            exact code.original.edge_argument_defined accepted fits edgesFit atRow lowered run filled pc
              (by cases flag <;> simp) (cond_edges_lowered lowered (by cases flag <;> simp)) member)
          (fun flag => direction _)
        rw [flip] at matchStep
        have targetCode : (target.blocks state.currentModule)[(fwdEdit).pcLayout state.currentModule
            state.frame.point.pc]? = some (.control (.condBr
              (rewriteReferenceOperand code.original.entry.params.val resolved cond)
              (Dce.filterEdge ((fwdEdit).pcLayout state.currentModule) liveSlot
                (readEdge (rewriteReferenceOperand code.original.entry.params.val resolved) yes))
              (Dce.filterEdge ((fwdEdit).pcLayout state.currentModule) liveSlot
                (readEdge (rewriteReferenceOperand code.original.entry.params.val resolved) no)))) := by
          rw [moduleAt, pc, identityF]
          rw [identityF] at new
          exact new
        rw [step, step, read, targetModule, targetPc, targetCode]
        exact local_activation_match activation reachable saved empty.1 read rfl
          (local_conditional runtime source state cond yes no) matchStep
      | _ =>
        all_goals
          subst hBody
          apply generic _ (rewriteReferenceOperand code.original.entry.params.val resolved) read
          · rw [moduleAt, pc, identityF]
            rw [identityF] at new
            exact new
          · intro arg member
            exact termReads arg member
  · obtain ⟨body, read, coordinate⟩ := activation.location
    have allLive : activation.mask = fun _ => false := by
      change mergeMask f (dropChains drop) _ activation.start = _
      exact if_neg selected
    apply generic body id read (activation.unchanged_code selected coordinate).2
    intro operand _
    exact (relation.frame.registers.read (operand := operand) (fun slot _ => by rw [allLive])).symm

theorem forward_kept_step (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (forwardProgram input fi drop fs)
      ((fwdEdit).pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries input external) (shape : DropShape f preds drop)
    (accepted : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (typed : ∀ {old new : ssa.ValId}, opt.ir.r old resolved = ok new →
      f.val_types.val[old.val]? = f.val_types.val[new.val]?)
    (code : ReferenceEditCode fwdEdit source target)
    (aliases : ScopedAliases code.original runtime resolved)
    (live : ∀ v, ReachableScope code.original v → ∀ w, opt.ir.r v resolved = ok w →
      ¬ AbsorbedParam f (dropChains drop) w)
    (entered : EntryReadable input source f)
    {state compared : State World}
    (related : RelatedExecution (forwardLinked sourceAt sameHeader rewritten external before after entries)
      runtime state compared) :
    MatchedMachineResult (ActivationAgreement (forwardLinked sourceAt sameHeader rewritten external before after
      entries) runtime) (step runtime source state) (step runtime target compared) :=
  forward_kept_step_facts before after entries shape (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted)
    fits edgesFit typed code aliases live entered related

theorem forward_replay_facts (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (forwardProgram input fi drop fs)
      ((fwdEdit).pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries input external) (shape : DropShape f preds drop)
    (accepted : BeamcProofs.Opt.Preserve.VerifiedFacts f) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (typed : ∀ {old new : ssa.ValId}, opt.ir.r old resolved = ok new →
      f.val_types.val[old.val]? = f.val_types.val[new.val]?)
    (code : ReferenceEditCode fwdEdit source target)
    (aliases : ScopedAliases code.original runtime resolved)
    (live : ∀ v, ReachableScope code.original v → ∀ w, opt.ir.r v resolved = ok w →
      ¬ AbsorbedParam f (dropChains drop) w)
    (entered : EntryReadable input source f) :
    ReferenceReplay (forwardLinked sourceAt sameHeader rewritten external before after entries) runtime := by
  intro state compared related
  exact ⟨0, state, .nil state, related.1, forward_kept_step_facts before after entries shape accepted fits
    edgesFit typed code aliases live entered related⟩

theorem forward_replay (before : CoreToFullSsa.program (funIndex := none) input external = some source)
    (after : CoreToFullSsa.program (funIndex := none) (forwardProgram input fi drop fs)
      ((fwdEdit).pcLayout.exports external) = some target)
    (entries : ReferenceExternalEntries input external) (shape : DropShape f preds drop)
    (accepted : ssa.verify.verify_code f = ok 0#u8) (fits : instructionCount f.blocks.val < 2 ^ 32)
    (edgesFit : ∀ graph, ssa.verify.build_segments f = ok graph → graph.slist.val.length < 2 ^ 32)
    (typed : ∀ {old new : ssa.ValId}, opt.ir.r old resolved = ok new →
      f.val_types.val[old.val]? = f.val_types.val[new.val]?)
    (code : ReferenceEditCode fwdEdit source target)
    (aliases : ScopedAliases code.original runtime resolved)
    (live : ∀ v, ReachableScope code.original v → ∀ w, opt.ir.r v resolved = ok w →
      ¬ AbsorbedParam f (dropChains drop) w)
    (entered : EntryReadable input source f) :
    ReferenceReplay (forwardLinked sourceAt sameHeader rewritten external before after entries) runtime :=
  forward_replay_facts before after entries shape (BeamcProofs.Opt.Preserve.VerifiedFacts.of_verify accepted)
    fits edgesFit typed code aliases live entered

end Replay

end BeamcProofs.Opt.Extracted.ForwardAlias
