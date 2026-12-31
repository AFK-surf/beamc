import BeamcProofs.Opt.Extracted.InstDceLive
import BeamcProofs.Opt.Extracted.InstDce
import BeamcProofs.Opt.Extracted.CoreToFullSsa

namespace BeamcProofs.Opt.Extracted.InstDceFull

open Spec FullMachine FullSsa
open Aeneas Aeneas.Std Result
open BeamcCore.Opt

/-- Agreement is required at each live register. Compaction may remove all
definitions of any other register. -/
def Agree (live : Nat → Bool) (source target : RegFile) : Prop :=
  ∀ slot, live slot = true → source slot = target slot

private theorem agree_write {live source target}
    (related : Agree live source target) (dest : Nat) (value : FullVal) :
    Agree live (source.write dest value) (target.write dest value) := by
  intro slot needed
  by_cases eq : dest = slot
  · simp [RegFile.write, eq]
  · simpa [RegFile.write, eq] using related slot needed

private theorem agree_skip {live source target}
    (related : Agree live source target) {dest : Nat} (dead : live dest = false)
    (value : FullVal) : Agree live (source.write dest value) target := by
  intro slot needed
  have ne : dest ≠ slot := fun same => by simp [same, needed] at dead
  simpa [RegFile.write, ne] using related slot needed

def writeArguments (regs : RegFile) (pairs : List (Nat × FullVal)) : RegFile :=
  pairs.foldl (fun current (dest, value) => current.write dest value) regs

/-- Simultaneous bindings commit in the original order. A dropped parameter
write cannot change any register still read by the transformed program. -/
theorem filtered_writes {live source target} (related : Agree live source target)
    (pairs : List (Nat × FullVal)) :
    Agree live (writeArguments source pairs) (writeArguments target (pairs.filter (fun pair => live pair.1))) := by
  induction pairs generalizing source target with
  | nil => exact related
  | cons pair rest ih =>
    rcases pair with ⟨dest, value⟩
    cases kept : live dest
    · simpa [writeArguments, kept] using ih (agree_skip related kept value)
    · simpa [writeArguments, kept] using ih (agree_write related dest value)

def readArguments (regs : RegFile) (pairs : List (Nat × Operand)) :
    Option (List (Nat × FullVal)) :=
  pairs.mapM fun (dest, arg) => (arg.read regs).map (dest, ·)

/-- Edge argument reads use the old register file on both sides, even for
self edges and for arguments whose slots alias the destination slots. -/
theorem filtered_argument_reads (live : Nat → Bool) {source target : RegFile}
    {pairs : List (Nat × Operand)} {values : List (Nat × FullVal)}
    (read : readArguments source pairs = some values)
    (agree : ∀ dest operand, (dest, operand) ∈ pairs → live dest = true →
      operand.read source = operand.read target) :
    readArguments target (pairs.filter (fun pair => live pair.1)) =
      some (values.filter (fun pair => live pair.1)) := by
  induction pairs generalizing values with
  | nil =>
    have eq : [] = values := Option.some.inj read
    subst values
    rfl
  | cons pair rest ih =>
    rcases pair with ⟨dest, operand⟩
    have tailAgree := fun d a member kept => agree d a (List.mem_cons_of_mem _ member) kept
    simp only [readArguments, List.mapM_cons, Option.bind_eq_bind] at read
    cases src : operand.read source with
    | none => simp [src] at read
    | some value =>
      cases tail : readArguments source rest with
      | none =>
        have tailRead : rest.mapM (fun x => Option.map (fun v => (x.1, v)) (x.2.read source)) =
            none := tail
        simp [src, tailRead] at read
      | some suffix =>
        have tailRead : rest.mapM (fun x => Option.map (fun v => (x.1, v)) (x.2.read source)) =
            some suffix := tail
        have eq : (dest, value) :: suffix = values := by simpa [src, tailRead] using read
        subst values
        have targetTail := ih tail tailAgree
        cases kept : live dest
        · simpa [kept] using targetTail
        · have targetRead : operand.read target = some value :=
            (agree dest operand (List.mem_cons_self ..) kept).symm.trans src
          simp [kept, readArguments] at targetTail ⊢
          simp [targetRead, targetTail]

/-- Dropping a verified dead primitive changes only dead slots. The
successful execution premise is needed for the checked reference arithmetic. -/
theorem skipped_primitive (runtime : Runtime World) (s : State World) (body : PrimBlock)
    {live : Nat → Bool} {target : RegFile} {dest : Nat} {args : List FullVal} {value : FullVal}
    (related : Agree live s.frame.regs target) (dead : live dest = false)
    (resultSlot : body.replacements = [dest])
    (read : body.args.mapM (Operand.read s.frame.regs) = some args)
    (runs : body.op.eval runtime s.currentModule s.process args =
      .values [value] s.process []) :
    execPrim runtime s body = .next [] (s.advance.withRegs (s.frame.regs.write dest value)) ∧
      Agree live (s.frame.regs.write dest value) target := by
  refine ⟨?_, agree_skip related dead value⟩
  simp only [execPrim, read, runs, bindResults, resultSlot]
  rfl

private theorem jump_observation (runtime : Runtime World) (s : State World) (pc : Nat) :
    ∃ trace next, jump runtime s pc = .next trace next ∧
      FullPassSound.eraseInternalEvents trace = [] ∧
      next.frame.point.pc = pc ∧ next.frame.regs = s.frame.regs := by
  unfold jump
  split
  · refine ⟨(s.charge runtime 1).1, (s.charge runtime 1).2.atPc pc, rfl, ?_, rfl, rfl⟩
    have erased : FullPassSound.eraseInternalEvents
        (Spec.charge runtime.sliceReds s.process.reds 1).1 = [] := by
      unfold Spec.charge
      split <;> simp [Spec.yieldTrace, FullPassSound.eraseInternalEvents]
    cases run : Spec.charge runtime.sliceReds s.process.reds 1 with
    | mk trace reds => simpa only [State.charge, run] using erased
  · exact ⟨[], s.atPc pc, rfl, rfl, rfl, rfl⟩

/-- Jump targets may move when instructions are compacted. The original and
filtered edges preserve live registers and emit the same observations. -/
theorem filtered_edge_step (runtime : Runtime World) (s t : State World)
    (before after : Edge) (live : Nat → Bool) {values : List (Nat × FullVal)}
    (related : Agree live s.frame.regs t.frame.regs)
    (mask : after.arguments = before.arguments.filter (fun pair => live pair.1))
    (read : readArguments s.frame.regs before.arguments = some values)
    (arguments : ∀ dest operand, (dest, operand) ∈ before.arguments → live dest = true →
      operand.read s.frame.regs = operand.read t.frame.regs) :
    ∃ sourceTrace targetTrace sourceNext targetNext,
      execEdge runtime s before = .next sourceTrace sourceNext ∧
      execEdge runtime t after = .next targetTrace targetNext ∧
      FullPassSound.eraseInternalEvents sourceTrace =
        FullPassSound.eraseInternalEvents targetTrace ∧
      sourceNext.frame.point.pc = before.target ∧ targetNext.frame.point.pc = after.target ∧
      Agree live sourceNext.frame.regs targetNext.frame.regs := by
  have targetRead := filtered_argument_reads live read arguments
  rw [← mask] at targetRead
  have sourceExec : execEdge runtime s before =
      jump runtime (s.withRegs (writeArguments s.frame.regs values)) before.target := by
    unfold execEdge
    change (match readArguments s.frame.regs before.arguments with
      | none => TracedStep.stuck
      | some values => jump runtime (s.withRegs (writeArguments s.frame.regs values)) before.target) = _
    rw [read]
  have targetExec : execEdge runtime t after =
      jump runtime (t.withRegs (writeArguments t.frame.regs (values.filter (fun pair => live pair.1))))
        after.target := by
    unfold execEdge
    change (match readArguments t.frame.regs after.arguments with
      | none => TracedStep.stuck
      | some values => jump runtime (t.withRegs (writeArguments t.frame.regs values)) after.target) = _
    rw [targetRead]
  rw [sourceExec, targetExec]
  obtain ⟨st, sn, sourceStep, noSource, pcSource, regsSource⟩ :=
    jump_observation runtime (s.withRegs (writeArguments s.frame.regs values)) before.target
  obtain ⟨tt, tn, targetStep, noTarget, pcTarget, regsTarget⟩ :=
    jump_observation runtime
      (t.withRegs (writeArguments t.frame.regs (values.filter (fun pair => live pair.1)))) after.target
  refine ⟨st, tt, sn, tn, sourceStep, targetStep, noSource.trans noTarget.symm,
    pcSource, pcTarget, ?_⟩
  rw [regsSource, regsTarget]
  exact filtered_writes related values

/-- The argument filter on a selected Rust arm preserves execution and the
live registers on the two translated FullSsa edges. -/
theorem rust_arm_edge_step (runtime : Runtime World) (s t : State World)
    (before after : Edge) (live : opt.util.BitSet) (liveSlot : Nat → Bool)
    (entry params : List ssa.ValId) {args : alloc.vec.Vec ssa.ValId}
    {mask : Slice Bool} {rust out : ssa.SsaTerm} {arm : Std.U32}
    {put : Option (alloc.vec.Vec ssa.ValId) → ssa.SsaTerm}
    {values : List (Nat × FullVal)}
    (selected : opt.ir.arm_args_mut rust arm = ok (some args, put))
    (run : opt.rewrite.filter_edge_args rust arm mask = ok out)
    (arity : params.length = args.val.length)
    (maskBits : mask.val = params.map (fun id => InterfProofs.bmem live id.val))
    (marks : ∀ id, liveSlot (CoreToFullSsa.slot entry id) = InterfProofs.bmem live id.val)
    (sourceCode : before.arguments = (params.zip args.val).map
      (fun (dst, arg) => (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg)))
    (targetCode : ∀ kept, out = put (some kept) →
      after.arguments = ((params.filter (fun id => InterfProofs.bmem live id.val)).zip kept.val).map
        (fun (dst, arg) => (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg)))
    (related : Agree liveSlot s.frame.regs t.frame.regs)
    (read : readArguments s.frame.regs before.arguments = some values)
    (liveOperands : ∀ dst arg, (dst, arg) ∈ params.zip args.val →
      InterfProofs.bmem live dst.val = true → InterfProofs.bmem live arg.val = true) :
    ∃ sourceTrace targetTrace sourceNext targetNext,
      execEdge runtime s before = .next sourceTrace sourceNext ∧
      execEdge runtime t after = .next targetTrace targetNext ∧
      FullPassSound.eraseInternalEvents sourceTrace =
        FullPassSound.eraseInternalEvents targetTrace ∧
      sourceNext.frame.point.pc = before.target ∧ targetNext.frame.point.pc = after.target ∧
      Agree liveSlot sourceNext.frame.regs targetNext.frame.regs := by
  obtain ⟨kept, actual, pairs⟩ := InstDce.filter_arm_bindings live selected arity maskBits run
  refine filtered_edge_step runtime s t before after liveSlot related ?_ read ?_
  · rw [targetCode kept actual, pairs, sourceCode, List.filter_map]
    apply congrArg (List.map _)
    apply congrArg (fun test => List.filter test (params.zip args.val))
    funext pair
    exact (marks pair.1).symm
  · intro dst arg member needed
    rw [sourceCode, List.mem_map] at member
    rcases member with ⟨⟨param, input⟩, original, congruence⟩
    simp only [Prod.mk.injEq] at congruence
    obtain ⟨rfl, rfl⟩ := congruence
    have active := liveOperands param input original ((marks param).symm.trans needed)
    exact related _ ((marks input).trans active)

/-- Specialize the general edge theorem to the jump setter used by Rust. -/
theorem rust_jump_edge_step (runtime : Runtime World) (s t : State World)
    (before after : Edge) (live : opt.util.BitSet) (liveSlot : Nat → Bool)
    (entry params : List ssa.ValId) {args : alloc.vec.Vec ssa.ValId}
    {mask : Slice Bool} {destination : ssa.BlockId} {out : ssa.SsaTerm}
    {values : List (Nat × FullVal)}
    (run : opt.rewrite.filter_edge_args (.Jump destination args) opt.ir.ARM_JUMP mask = ok out)
    (arity : params.length = args.val.length)
    (maskBits : mask.val = params.map (fun id => InterfProofs.bmem live id.val))
    (marks : ∀ id, liveSlot (CoreToFullSsa.slot entry id) = InterfProofs.bmem live id.val)
    (sourceCode : before.arguments = (params.zip args.val).map
      (fun (dst, arg) => (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg)))
    (targetCode : ∀ kept, out = .Jump destination kept →
      after.arguments = ((params.filter (fun id => InterfProofs.bmem live id.val)).zip kept.val).map
        (fun (dst, arg) => (CoreToFullSsa.slot entry dst, CoreToFullSsa.operand entry arg)))
    (related : Agree liveSlot s.frame.regs t.frame.regs)
    (read : readArguments s.frame.regs before.arguments = some values)
    (liveOperands : ∀ dst arg, (dst, arg) ∈ params.zip args.val →
      InterfProofs.bmem live dst.val = true → InterfProofs.bmem live arg.val = true) :
    ∃ sourceTrace targetTrace sourceNext targetNext,
      execEdge runtime s before = .next sourceTrace sourceNext ∧
      execEdge runtime t after = .next targetTrace targetNext ∧
      FullPassSound.eraseInternalEvents sourceTrace =
        FullPassSound.eraseInternalEvents targetTrace ∧
      sourceNext.frame.point.pc = before.target ∧ targetNext.frame.point.pc = after.target ∧
      Agree liveSlot sourceNext.frame.regs targetNext.frame.regs := by
  have selected : opt.ir.arm_args_mut (.Jump destination args) opt.ir.ARM_JUMP =
      ok (some args, fun input => .Jump destination (input.getD args)) := by
    simp only [opt.ir.arm_args_mut, ↓reduceIte, Result.ok.injEq, Prod.mk.injEq, true_and]
    funext input
    cases input <;> rfl
  exact rust_arm_edge_step runtime s t before after live liveSlot entry params selected run
    arity maskBits marks sourceCode targetCode related read liveOperands

end BeamcProofs.Opt.Extracted.InstDceFull
