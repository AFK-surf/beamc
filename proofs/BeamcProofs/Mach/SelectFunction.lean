import BeamcProofs.Mach.SelectMerge
import BeamcProofs.Mach.SelectCfg
import BeamcProofs.Mach.SelectEdges
import BeamcProofs.Mach.SelectFragments

namespace BeamcProofs.Mach.SelectRefinement

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Opt beamc_core
open BeamcProofs.Sim (MState MachStep IsGpr LabelAt machLTS effOp effAluRI)
open BeamcProofs.Spec.Mach (LTS Star)
open BeamcProofs.Ssa (bind_eq_ok push_ok)
open BeamcProofs.Sim.SsaToMach.MachLowerMoves
open BeamcProofs.Sim.SsaToMach.MachLowerMoveEffects
open BeamcProofs.Sim.SsaToMach.MachLowerMoveValues (BatchLayout)
open BeamcProofs.Sim.SsaToMach.MachLowerParallel (SimultaneousMove parallel_move_into_sound)

/-- Frame entry and exit are the stack-pointer effects used by the x86-64
    encoder. On AArch64, frame 16 uses the paired zero and link-register
    store, and larger frames use the ordinary stack adjustment and save. -/
def frameEffect (target : Target) (sp : U8) (entering : Bool) (frame : U32) (m : MState) : MState :=
  if frame = 0#u32 then m
  else
    let bytes := frame.bv.zeroExtend 64
    let pointer := m.regs sp.val
    match target with
    | .LinuxX86_64 =>
      if entering then (m.set sp.val (pointer - bytes)).setFlags (some (pointer, bytes))
      else (m.set sp.val (pointer + bytes)).setFlags none
    | .LinuxAArch64 | .MacOSAArch64 =>
      if entering then
        let mem := if frame = 16#u32 then m.mem.write64 (pointer - 16#64) 0#64 else m.mem
        { m.set sp.val (pointer - bytes) with mem := mem.write64 (pointer - 8#64) (m.regs 30) }
      else
        (m.set 30 (m.mem.read64 (pointer + bytes - 8#64))).set sp.val (pointer + bytes)

theorem frameEffect_pc (target : Target) (sp : U8) (entering : Bool) (frame : U32) (m : MState) :
    (frameEffect target sp entering frame m).pc = m.pc := by
  unfold frameEffect
  split
  · rfl
  · cases target <;> cases entering <;> rfl

/-- Selector frames fit a positive signed displacement on either encoder. -/
theorem frame_i32_range {frame : U32} (bound : frame ≤ mach.MAX_FRAME_BYTES) :
    frame.val < 2 ^ 31 := by
  rw [mach.MAX_FRAME_BYTES] at bound
  change frame.val ≤ 32752 at bound
  omega

/-- Local function execution extends the existing Mach steps with the
    encoder's frame adjustments. The return and stack-grow invocation are
    boundaries for this local relation. -/
inductive FunctionStep (target : Target) (sp : U8) (code : List mach.MachOp) : MState → MState → Prop where
  | localStep {m next} : MachStep code m next → FunctionStep target sp code m next
  | enterFrame {m frame} : frame ≤ mach.MAX_FRAME_BYTES → code[m.pc]? = some (.FrameEnter frame) →
      FunctionStep target sp code m (frameEffect target sp true frame m).adv
  | exitFrame {m frame} : frame ≤ mach.MAX_FRAME_BYTES → code[m.pc]? = some (.FrameExit frame) →
      FunctionStep target sp code m (frameEffect target sp false frame m).adv

def functionLTS (target : Target) (sp : U8) (code : List mach.MachOp) : LTS where
  St := MState
  step m e m' := e = none ∧ FunctionStep target sp code m m'
  final _ _ := False

theorem local_function_trace {target : Target} {sp : U8} {code : List mach.MachOp}
    {m endState : MState} {trace} (run : Star (machLTS code) m trace endState) :
    Star (functionLTS target sp code) m trace endState := by
  exact Spec.Mach.Star.rec (L := machLTS code) (motive := fun start events finish _ =>
    Star (functionLTS target sp code) start events finish)
    (fun _ => .refl _) (fun hs _ ih => .step ⟨hs.1, .localStep hs.2⟩ ih) run

private theorem prologue_label_context {s out : mach.Sel} {label : U32}
    (run : mach.new_label s = ok (label, out)) :
    out.ops.val = s.ops.val ∧ out.in_cold = s.in_cold := by
  unfold mach.new_label at run
  obtain ⟨_, _, finish⟩ := (bind_eq_ok _ _ _).mp run
  cases Result.ok_injective finish
  exact ⟨rfl, rfl⟩

/-- Successful hot ABI shuffles perform the actual simultaneous assignment. -/
theorem prologue_parallel_move
    {s moved : mach.Sel} {src dst : Slice mach.MLoc}
    {regs : mach.MoveRegs} {base : MoveBases} {m : MState}
    (hot : s.in_cold = false) (regsAt : mach.MoveRegs.new s.ri = ok regs)
    (layout : BatchLayout regs base src.val dst.val) (bases : MoveBaseAgreement regs base m)
    (run : mach.parallel_move s src dst = ok moved) :
    SimultaneousMove regs base src.val dst.val m s.ops moved.ops := by
  simpa [hot] using BeamcProofs.Sim.SsaToMach.MachLowerParallel.parallel_move_sound
    regsAt layout bases run

def stackGrowCheck (ri : mach.RegInfo) (displacement : I32) (grow resume : U32) :
    List mach.MachOp :=
  [.Lea ri.s0 ri.sp displacement, .Load ri.s1 ri.ctx beamc_core.abi.CTX_OFF_STACK_LIMIT,
    .CmpRR ri.s0 ri.s1, .Jcc .Ult grow, .Label resume]

/-- The production stack check falls through when the candidate stack
    pointer is at or above the limit stored in the process context. -/
theorem stack_grow_check_falls_through (ri : mach.RegInfo) (disp : I32) (grow resume : U32)
    (m : MState) (stack : IsGpr ri.sp) (ctx : IsGpr ri.ctx)
    (scratch0 : IsGpr ri.s0) (scratch1 : IsGpr ri.s1)
    (scratchDistinct : ri.s0.val ≠ ri.s1.val) (ctxPreserved : ri.ctx.val ≠ ri.s0.val)
    (enoughStack : (m.addr ri.sp.val disp).ult
      (m.mem.read64 (m.addr ri.ctx.val abi.CTX_OFF_STACK_LIMIT)) = false) :
    FragmentFallsThrough m (stackGrowCheck ri disp grow resume) := by
  refine ⟨⟨scratch0, stack⟩, ⟨scratch1, ctx⟩, ⟨scratch0, scratch1⟩, ?_, trivial, trivial⟩
  simpa [FallsThrough, effOp, BeamcProofs.Sim.effCmp, BeamcProofs.Sim.cmpCond, MState.adv,
    MState.load64, MState.addr, MState.condition, MState.set, MState.setFlags,
    scratchDistinct, ctxPreserved] using congrArg some enoughStack

/-- Recover the real ABI move and the hot/cold growth paths from the
    production prologue, after any entry-fast-return fragment. -/
theorem emit_function_prologue_rows
    {s labelled entry out : mach.Sel} {growStart : Usize} {propagate : U32}
    (propagateLabel : mach.new_label s = ok (propagate, labelled))
    (entryReturn : mach.emit_entry_fast_return { labelled with propagate := propagate } = ok entry)
    (hotEntry : entry.in_cold = false)
    (run : mach.emit_function_prologue s = ok (.Ok growStart, out)) :
    ∃ (grow resume : U32) (displacement : I32) (framed : mach.Sel)
      (incoming destinations : Slice mach.MLoc) (params : alloc.vec.Vec ssa.ValId),
      growStart = entry.ops.len ∧
      (do
        let amount ← (UScalar.hcast .I32 s.frame + s.ri.stack_slack : Result I32)
        -.amount) = ok displacement ∧
      framed.ops.val = entry.ops.val ++ stackGrowCheck s.ri displacement grow resume ++ [.FrameEnter s.frame] ∧
      framed.in_cold = false ∧
      (∃ sb, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice ssa.SsaBlock) s.f.blocks 0#usize = ok sb ∧
        sb.params = params) ∧
      (∃ a b, mach.abi_locs s.target params.len false = ok (.Ok a) ∧ incoming = a.deref ∧
        mach.vals_locs framed.locs.deref params.deref = ok (.Ok b) ∧ destinations = b.deref) ∧
      (∃ moved, mach.parallel_move framed incoming destinations = ok moved ∧
        out.ops = moved.ops ∧ out.in_cold = false ∧
        out.cold.val = moved.cold.val ++ [.Label grow, .GrowStack s.frame, .Jmp resume]) := by
  simp [mach.emit_function_prologue, propagateLabel, entryReturn, bind_ok, lift] at run
  obtain ⟨⟨grow, growState⟩, growLabel, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨⟨resume, resumeState⟩, resumeLabel, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨amount, amountRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨displacement, negateRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨requested, hLea, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨limit, hLoad, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨compared, hCmp, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨checked, hBranch, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨ready, hResume, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨framed, hFrame, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨sb, hBlock, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨args, hArgs, run⟩ := (bind_eq_ok _ _ _).mp run
  cases args with
  | Err err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  | Ok incoming =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨locs, hLocs, run⟩ := (bind_eq_ok _ _ _).mp run
    cases locs with
    | Err err =>
      simp [bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok destinations =>
      simp [bind_ok] at run
      obtain ⟨moved, hMove, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨c0, c0Push, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨c1, c1Push, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨c2, c2Push, run⟩ := (bind_eq_ok _ _ _).mp run
      cases Result.ok_injective run
      obtain ⟨growRows, growHot⟩ := prologue_label_context growLabel
      obtain ⟨resumeRows, resumeHot⟩ := prologue_label_context resumeLabel
      obtain ⟨leaRows, leaHot, _⟩ := emit_hot_append (resumeHot.trans (growHot.trans hotEntry)) hLea
      obtain ⟨loadRows, loadHot, _⟩ := emit_hot_append leaHot hLoad
      obtain ⟨cmpRows, cmpHot, _⟩ := emit_hot_append loadHot hCmp
      obtain ⟨branchRows, branchHot, _⟩ := emit_hot_append cmpHot hBranch
      obtain ⟨resumeCode, readyHot, _⟩ := emit_hot_append branchHot hResume
      obtain ⟨frameRows, frameHot, _⟩ := emit_hot_append readyHot hFrame
      have stackRows : framed.ops.val =
          entry.ops.val ++ stackGrowCheck s.ri displacement grow resume ++ [.FrameEnter s.frame] := by
        rw [frameRows, resumeCode, branchRows, cmpRows, loadRows, leaRows, resumeRows, growRows]
        simp [stackGrowCheck, List.append_assoc]
      have moveRun := hMove
      unfold mach.parallel_move at moveRun
      obtain ⟨regs, _, moveRun⟩ := (bind_eq_ok _ _ _).mp moveRun
      simp only [frameHot, Bool.false_eq_true, ite_false] at moveRun
      obtain ⟨_, _, finishMove⟩ := (bind_eq_ok _ _ _).mp moveRun
      have moveHot : moved.in_cold = false := by
        cases Result.ok_injective finishMove
        rfl
      refine ⟨grow, resume, displacement, framed, incoming.deref, destinations.deref, sb.params,
        rfl, by rw [amountRun, bind_ok]; exact negateRun, stackRows, frameHot,
        ⟨sb, hBlock, rfl⟩, ⟨incoming, destinations, hArgs, rfl, hLocs, rfl⟩,
        moved, hMove, rfl, moveHot, ?_⟩
      rw [push_ok _ _ _ c2Push, push_ok _ _ _ c1Push, push_ok _ _ _ c0Push]
      simp [List.append_assoc]

/-- The successful production prologue emits this exact hot layout. The
    preceding receipt exposes the actual ABI locations if they are needed. -/
theorem emit_function_prologue_hot
    {s labelled entry out : mach.Sel} {growStart : Usize} {propagate : U32}
    (propagateLabel : mach.new_label s = ok (propagate, labelled))
    (entryReturn : mach.emit_entry_fast_return { labelled with propagate := propagate } = ok entry)
    (hotEntry : entry.in_cold = false)
    (run : mach.emit_function_prologue s = ok (.Ok growStart, out)) :
    ∃ (check moves : List mach.MachOp), growStart.val = entry.ops.val.length ∧
      check.length = 5 ∧ (∀ op ∈ moves, MoveOp op) ∧
      out.ops.val = entry.ops.val ++ check ++ [mach.MachOp.FrameEnter s.frame] ++ moves := by
  obtain ⟨grow, resume, displacement, framed, src, dst, params, growAt, _, frameAt,
    frameHot, _, _, moved, moveRun, movedOps, _, _⟩ :=
    emit_function_prologue_rows propagateLabel entryReturn hotEntry run
  have ext := parallel_move_extension moveRun
  rw [frameHot] at ext
  obtain ⟨moves, rows, valid⟩ := ext.2
  refine ⟨stackGrowCheck s.ri displacement grow resume, moves, ?_, rfl, valid, ?_⟩
  · rw [growAt]
    rfl
  · rw [movedOps, rows, frameAt]

/-- Execute the retained prefix, frame entry, and the actual ABI shuffle. -/
theorem function_prologue_trace {target : Target} {sp : U8} {frame : U32}
    {code prelude moves body : List mach.MachOp} {m : MState}
    (rows : code = prelude ++ [mach.MachOp.FrameEnter frame] ++ moves ++ body)
    (entry : m.pc = 0) (frameBound : frame ≤ mach.MAX_FRAME_BYTES) (prefixRuns : FragmentFallsThrough m prelude)
    (executable : ∀ op ∈ moves, MoveExecutable op) :
    let framed := (frameEffect target sp true frame (fragmentState m prelude)).adv
    let stop := (applyMoveOps framed moves).goto (prelude.length + 1 + moves.length)
    Star (functionLTS target sp code) m [] stop ∧
      stop.pc = prelude.length + 1 + moves.length := by
  let preFrame := fragmentState m prelude
  obtain ⟨prefixRun, prefixPC⟩ := fallthrough_fragment
    (first := []) (rest := [mach.MachOp.FrameEnter frame] ++ moves ++ body)
    (by simpa [List.append_assoc] using rows) entry prefixRuns
  have atFrame : code[preFrame.pc]? = some (.FrameEnter frame) := by
    change code[(fragmentState m prelude).pc]? = _
    rw [prefixPC, rows]
    simp [List.append_assoc]
  let framed := (frameEffect target sp true frame preFrame).adv
  have framePC := frameEffect_pc target sp true frame preFrame
  have atMoves : framed.pc = (prelude ++ [mach.MachOp.FrameEnter frame]).length := by
    simp only [framed, MState.adv, framePC, List.length_append, List.length_singleton]
    simpa [preFrame] using prefixPC
  have afterFrame := move_trace (prelude ++ [mach.MachOp.FrameEnter frame]) moves body framed atMoves executable
  rw [← rows] at afterFrame
  have frameRun : Star (functionLTS target sp code) preFrame [] framed :=
    Spec.Mach.Star.single (e := none) ⟨rfl, .enterFrame frameBound atFrame⟩
  constructor
  · simpa only [List.length_append, List.length_singleton, List.nil_append, framed, preFrame] using
      (local_function_trace prefixRun).trans (frameRun.trans (local_function_trace afterFrame))
  · rfl

/-- The suffix begins at different PCs before and after the stack-check
    trim. Its ordinary instructions keep their operands and effects. -/
def relocatePC (source destination : Nat) (m : MState) : MState :=
  m.goto (m.pc - source + destination)

theorem merge_suffix_lookup {raw final before after body cold : List mach.MachOp}
    (hotRows : raw = before ++ body) (mergedRows : final = after ++ body ++ cold)
    {pc : Nat} (inBody : before.length ≤ pc) {op : mach.MachOp}
    (read : raw[pc]? = some op) :
    final[pc - before.length + after.length]? = some op := by
  rw [hotRows, List.getElem?_append_right inBody] at read
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  rw [mergedRows, List.append_assoc, List.getElem?_append_right (by omega)]
  rw [Nat.add_sub_cancel, List.getElem?_append_left inside]
  exact read

/-- Jumps running in the hot body resolve to labels in that same body. This
    condition is needed for the trimmed path, which can remove grow labels. -/
def BodyTargets (raw : List mach.MachOp) (start : Nat) : Prop :=
  ∀ pc k label, start ≤ pc →
    (raw[pc]? = some (.Jmp label) ∨ ∃ cc, raw[pc]? = some (.Jcc cc label)) →
    LabelAt raw label k → start ≤ k

/-- Reindex a local operation and all its possible label destinations. -/
theorem remap_mach_step {raw final : List mach.MachOp} {pcMap : Nat → Nat}
    {m next : MState}
    (find : ∀ {op}, raw[m.pc]? = some op → final[pcMap m.pc]? = some op)
    (target : ∀ pc label,
      (raw[m.pc]? = some (.Jmp label) ∨ ∃ cc, raw[m.pc]? = some (.Jcc cc label)) →
      LabelAt raw label pc → LabelAt final label (pcMap pc))
    (advancePC : pcMap (m.pc + 1) = pcMap m.pc + 1)
    (step : MachStep raw m next) :
    MachStep final (m.goto (pcMap m.pc)) (next.goto (pcMap next.pc)) := by
  cases step
  case jmp atOp atLabel =>
    exact .jmp (find atOp) (target _ _ (.inl atOp) atLabel)
  case jccTaken atOp cond atLabel =>
    exact .jccTaken (find atOp) cond (target _ _ (.inr ⟨_, atOp⟩) atLabel)
  case aluRR atOp hd hs =>
    have h := MachStep.aluRR (m := m.goto (pcMap m.pc)) (find atOp) hd hs
    convert h using 1
    simp [MState.goto, MState.adv, MState.alu_pc, advancePC, MState.alu_with_pc]
  case aluRI atOp hd =>
    have h := MachStep.aluRI (m := m.goto (pcMap m.pc)) (find atOp) hd
    convert h using 1
    simp [MState.goto, MState.adv, MState.alu_pc, advancePC, MState.alu_with_pc]
  case shift atOp hd =>
    have h := MachStep.shift (m := m.goto (pcMap m.pc)) (find atOp) hd
    convert h using 1
    simp [MState.goto, MState.adv, MState.shift_pc, advancePC, MState.shift_with_pc]
  case floatNeg atOp hd hs hdef =>
    have h := MachStep.floatNeg (m := m.goto (pcMap m.pc)) (find atOp) hd hs hdef
    convert h using 1
    simp [MState.goto, MState.adv, MState.floatNeg_pc, advancePC, MState.floatNeg_with_pc]
  all_goals
    simp only [MState.adv, MState.set, MState.setFlags, MState.mulOvf, MState.fcmp,
      MState.load64, MState.store64, MState.goto, MState.divRem, advancePC]
    first
    | exact MachStep.label (find ‹_›)
    | exact MachStep.movRR (find ‹_›) ‹_› ‹_›
    | exact MachStep.movFF (find ‹_›) ‹_› ‹_›
    | exact MachStep.movFG (find ‹_›) ‹_› ‹_›
    | exact MachStep.movGF (find ‹_›) ‹_› ‹_›
    | exact MachStep.movRI (find ‹_›) ‹_›
    | exact MachStep.load (find ‹_›) ‹_› ‹_›
    | exact MachStep.store (find ‹_›) ‹_› ‹_›
    | exact MachStep.loadF (find ‹_›) ‹_› ‹_›
    | exact MachStep.storeF (find ‹_›) ‹_› ‹_›
    | exact MachStep.lea (find ‹_›) ‹_› ‹_›
    | exact MachStep.aluRR (find ‹_›) ‹_› ‹_›
    | exact MachStep.aluRI (find ‹_›) ‹_›
    | exact MachStep.mulOvf (find ‹_›) ‹_› ‹_›
    | exact MachStep.shift (find ‹_›) ‹_›
    | exact MachStep.bswap (find ‹_›) ‹_›
    | exact MachStep.rorRI (find ‹_›) ‹_›
    | exact MachStep.divRem (find ‹_›) ‹_›
    | exact MachStep.leaSym (find ‹_›) ‹_›
    | exact MachStep.primDesc (find ‹_›) ‹_›
    | exact MachStep.floatBin (find ‹_›) ‹_› ‹_› ‹_› ‹_›
    | exact MachStep.floatSqrt (find ‹_›) ‹_› ‹_› ‹_›
    | exact MachStep.intToFloat (find ‹_›) ‹_› ‹_›
    | exact MachStep.floatToInt (find ‹_›) ‹_› ‹_› ‹_›
    | exact MachStep.cmpRR (find ‹_›) ‹_› ‹_›
    | exact MachStep.cmpRI (find ‹_›) ‹_›
    | exact MachStep.setCC (find ‹_›) ‹_› ‹_›
    | exact MachStep.loadIdx (find ‹_›) ‹_› ‹_› ‹_› ‹_›
    | exact MachStep.floatNeg (find ‹_›) ‹_› ‹_› ‹_›
    | exact MachStep.floatCmp (find ‹_›) ‹_› ‹_›
    | exact MachStep.jccNot (find ‹_›) ‹_›

private theorem relocate_mach_step {raw final before after body cold : List mach.MachOp}
    (hotRows : raw = before ++ body) (mergedRows : final = after ++ body ++ cold)
    (targets : BodyTargets raw before.length)
    {m next : MState} (inBody : before.length ≤ m.pc)
    (step : MachStep raw m next) :
    MachStep final (relocatePC before.length after.length m)
      (relocatePC before.length after.length next) ∧ before.length ≤ next.pc := by
  have advancePC : m.pc + 1 - before.length + after.length =
      m.pc - before.length + after.length + 1 := by omega
  refine ⟨remap_mach_step (pcMap := fun pc => pc - before.length + after.length)
    (merge_suffix_lookup hotRows mergedRows inBody)
    (fun _ _ jump label => merge_suffix_lookup hotRows mergedRows
      (targets _ _ _ inBody jump label) label)
    advancePC step, ?_⟩
  cases step
  case jmp atOp atLabel => exact targets _ _ _ inBody (.inl atOp) atLabel
  case jccTaken atOp cond atLabel => exact targets _ _ _ inBody (.inr ⟨_, atOp⟩) atLabel
  all_goals
    simp only [MState.adv, MState.alu_pc, MState.shift_pc, MState.floatNeg_pc, MState.fcmp,
      MState.setFlags, MState.set, MState.mulOvf, MState.load64, MState.store64, MState.divRem]
    omega

theorem relocate_mach_trace {raw final before after body cold : List mach.MachOp}
    (hotRows : raw = before ++ body) (mergedRows : final = after ++ body ++ cold)
    (targets : BodyTargets raw before.length)
    {m finish : MState} {trace : List Spec.Mach.Obs}
    (run : Star (machLTS raw) m trace finish) (inBody : before.length ≤ m.pc) :
    Star (machLTS final) (relocatePC before.length after.length m) trace
      (relocatePC before.length after.length finish) ∧ before.length ≤ finish.pc := by
  apply Spec.Mach.Star.rec (L := machLTS raw)
    (motive := fun a events b _ => before.length ≤ a.pc →
      Star (machLTS final) (relocatePC before.length after.length a) events
        (relocatePC before.length after.length b) ∧ before.length ≤ b.pc)
    ?_ ?_ run inBody
  · intro state inside
    exact ⟨.refl _, inside⟩
  · intro a b c events obs hs _ ih inside
    obtain ⟨step, deeper⟩ := relocate_mach_step hotRows mergedRows targets inside hs.2
    obtain ⟨rest, endBound⟩ := ih deeper
    exact ⟨.step ⟨hs.1, step⟩ rest, endBound⟩

/-- The frame decision uses the same content budget and CSR mask as selection. -/
def finishSelectedFrame (s : mach.Sel) (mask : U8) (ops : alloc.vec.Vec mach.MachOp) :
    Result (U32 × alloc.vec.Vec mach.MachOp) := do
  let webBytes ← 32#u32 * s.webs.count
  let content := core.num.U32.saturating_add s.web_base webBytes
  mach.finish_frame_ops s.target content mask s.frame ops

/-- The actual post-selection passes consume the merged operation stream
    and produce the operations and physical metadata returned by selection. -/
structure FunctionPostprocess (s selected : mach.Sel) (merged : alloc.vec.Vec mach.MachOp)
    (safepoints : alloc.vec.Vec mach.MachSafepoint) (out : mach.PhysMachFunction) : Prop where
  savedMask : mach.saved_csr_mask_for_locs s.target s.locs = ok out.saved_csr_mask
  stages : ∃ (ret : U8) (propagated : alloc.vec.Vec mach.MachOp)
      (renumbered : Slice mach.MachOp) (framed pruned forwarded cleaned : alloc.vec.Vec mach.MachOp)
      (tables : Slice mach.JumpTable) (labels : U32),
    s.ri.rets.index_usize 0#usize = ok ret ∧
    mach.append_propagation merged selected.propagate_used selected.propagate ret s.frame = ok propagated ∧
    mach.omit_safepoints propagated.deref_mut.1 safepoints selected.skipped_safepoints.deref =
      ok (renumbered, out.safepoints) ∧
    finishSelectedFrame s out.saved_csr_mask (propagated.deref_mut.2 renumbered) =
      ok (out.frame_size, framed) ∧
    mach.peephole.elide_fallthrough_jmps framed.deref = ok pruned ∧
    mach.forward_spill_loads pruned.deref s.ri selected.rejoin.deref selected.next_label
      selected.jump_tables.deref = ok forwarded ∧
    mach.peephole.run forwarded.deref selected.jump_tables.deref_mut.1 selected.next_label s.ri s.target =
      ok (cleaned, tables, labels) ∧
    mach.target_barriers s.target cleaned = ok out.ops ∧
    out.jump_tables = selected.jump_tables.deref_mut.2 tables ∧ out.num_labels = labels

private def initValue {α : Type} (result : core.result.Result α BeamcCore.Opt.CompileError) : Result α :=
  match result with
  | .Ok value => ok value
  | .Err _ => fail .panic

/-- The successful initialization bindings of the production selector. The
    result fixes the complete state entering the prologue and all inputs of
    block selection, including the ABI's real register information. -/
def selectFunctionInit (p : lower_rt.LowProgram) (i : Usize) (target : Target)
    (ws : Slice witness.FuncRegAllocWitness) (nt : Slice Bool) (compact : Bool) :
    Result (mach.Sel × lower_rt.Liveness × Slice U32 × alloc.vec.Vec mach.MachSafepoint) := do
  let low ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction) p.functions i
  let live ← lower_rt.compute_liveness low.ssa
  let webs ← lower_rt.bs_webs_lv low.ssa live
  let allocation ← mach.select_regalloc low.ssa live webs target ws
  let args ← initValue allocation
  let w := args.1
  let locs := args.2.1
  let plan ← mach.make_plan low.ssa webs locs target p.literals.deref compact
  let phantom ← mach.phantom_values low.ssa plan
  let recolored ← mach.recolor low.ssa live webs target w locs phantom.deref
  let finalWitness := recolored.1
  let finalLocs := recolored.2
  let savedMask ← mach.saved_csr_mask_for_locs target finalLocs
  let elideReds ← mach.can_elide_entry_reds low.ssa plan.consts.deref
  let saves ← mach.plan_save_area low.ssa live plan.consts.deref webs target
    finalLocs finalWitness.frame_size elideReds
  let saveOff := saves.1
  let stackBase ← finalWitness.frame_size + saves.2
  let allocBytes ← mach.stack_alloc_bytes low.ssa
  let webBase ← lift (core.num.U32.saturating_add stackBase allocBytes)
  let webBytes ← 32#u32 * webs.count
  let content ← lift (core.num.U32.saturating_add webBase webBytes)
  let frame ← mach.frame_size_for_csr target content savedMask
  if frame ≤ mach.MAX_FRAME_BYTES then
    let mapped ← mach.map_safepoints low target plan.consts.deref plan.raw_pos.deref phantom.deref
      webs webBase finalLocs saveOff.deref frame savedMask elideReds
    let safepoints ← initValue mapped
    let webLoc ← mach.web_locations webs finalLocs low.ssa.val_types.len
    let ri ← mach.reg_info target
    let nb ← lift (UScalar.cast .U32 low.ssa.blocks.len)
    let owners ← mach.safepoint_owner_table low.safepoints.len
    let det ← lower_rt.BlockLive.empty
    let offsets ← mach.safepoint_block_offsets low.ssa.blocks.len low.safepoints.deref
    let s : mach.Sel :=
      { prog := p, f := low.ssa, ri, nothrow := nt, target, locs := finalLocs, plan
        use_counts := alloc.vec.Vec.new _, ops := alloc.vec.Vec.new _, cold := alloc.vec.Vec.new _
        in_cold := false, next_label := nb, frame, stack_base := stackBase, stack_cursor := 0#u32
        propagate := 0#u32, propagate_used := false, sp_next := 0#u32
        skipped_safepoints := alloc.vec.Vec.new _, sp_owner := owners, save_off := saveOff, det
        cur_b := 0#usize, cur_k := 0#usize, next_block := core.num.U32.MAX
        prims := alloc.vec.Vec.new _, jump_tables := alloc.vec.Vec.new _
        webs, web_base := webBase, web_loc := webLoc, bs_bound := none, heap_context := none
        leaf_skip := core.num.U32.MAX, elide_leaf := false, rejoin := alloc.vec.Vec.new _
        compact_cold := compact, entry_match_ctx := 0#u64
        elide_entry_reds := elideReds }
    ok (s, live, offsets.deref, safepoints)
  else fail .panic

/-- A successful top-level selection reaches the production prologue,
    block selector and hot/cold merge with the same concrete selector state. -/
theorem select_function_stages
    {p : lower_rt.LowProgram} {i : Usize} {target : Target}
    {ws : Slice witness.FuncRegAllocWitness} {nt : Slice Bool} {compact : Bool}
    {out : mach.PhysMachFunction}
    (run : mach.select_function p i target ws nt compact = ok (.Ok out)) :
    ∃ (s prologue selected : mach.Sel) (growStart safepointCount : Usize)
      (live : lower_rt.Liveness) (offsets : Slice U32) (merged : alloc.vec.Vec mach.MachOp)
      (safepoints : alloc.vec.Vec mach.MachSafepoint),
      selectFunctionInit p i target ws nt compact = ok (s, live, offsets, safepoints) ∧
      mach.reg_info target = ok s.ri ∧
      s.prog = p ∧ s.target = target ∧ s.ops.val = [] ∧ s.cold.val = [] ∧ s.in_cold = false ∧ s.frame ≤ mach.MAX_FRAME_BYTES ∧
      mach.emit_function_prologue s = ok (.Ok growStart, prologue) ∧
      mach.select_function_blocks prologue live offsets safepointCount = ok (.Ok selected) ∧
      mach.merge_function_ops s.frame growStart selected.ops selected.cold = ok merged ∧
      safepoints.len = safepointCount ∧ FunctionPostprocess s selected merged safepoints out ∧
      ∃ low, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice lower_rt.LowFunction)
          p.functions i = ok low ∧
        mach.safepoint_owners_match selected.sp_owner.deref low.safepoints.deref = ok true := by
  unfold mach.select_function mach.select_function_with_match_ctx at run
  obtain ⟨low, lowAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨live, liveAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨webs, websAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨allocated, allocationAt, run⟩ := (bind_eq_ok _ _ _).mp run
  cases allocated with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    change ok (core.result.Result.Err e) = ok (.Ok out) at run
    cases Result.ok_injective run
  | Ok allocation =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at run
    obtain ⟨w, locs, source⟩ := allocation
    obtain ⟨plan, planAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨phantom, phantomAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨w', locs'⟩, recolorAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨savedMask, savedMaskAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨elideReds, elideRedsAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨saveOff, saveBytes⟩, saveAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨stackBase, stackAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨allocBytes, allocAt, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [lift, bind_ok] at run
    obtain ⟨webBytes, webBytesAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨frame, frameAt, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨checked, checkFrame, run⟩ := (bind_eq_ok _ _ _).mp run
    cases checked with
    | Err e =>
      simp only [bind_tc_eq, bind_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
      change ok (core.result.Result.Err e) = ok (.Ok out) at run
      cases Result.ok_injective run
    | Ok checked =>
      have frameBound : frame ≤ mach.MAX_FRAME_BYTES := by
        by_contra bad
        simp [mach.require, bad] at checkFrame
        obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp checkFrame
        cases Result.ok_injective impossible
      simp only [bind_ok] at run
      obtain ⟨safepoints, safepointsAt, run⟩ := (bind_eq_ok _ _ _).mp run
      cases safepoints with
      | Err e =>
        simp only [bind_tc_eq, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
        change ok (core.result.Result.Err e) = ok (.Ok out) at run
        cases Result.ok_injective run
      | Ok mapped =>
        simp only [bind_ok] at run
        obtain ⟨webLoc, webLocAt, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨ri, regsAt, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨owners, ownersAt, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨det, detAt, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨⟨grown, prologue⟩, into, run⟩ := (bind_eq_ok _ _ _).mp run
        cases grown with
        | Err e =>
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
            (core.result.Result.Err e))) _ = _ at run
          rw [bind_ok] at run
          change Std.bind (ok e) _ = _ at run
          rw [bind_ok] at run
          cases Result.ok_injective run
        | Ok growStart =>
          change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue growStart)) _ = _ at run
          rw [bind_ok] at run
          obtain ⟨offsets, offsetsAt, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨selected, blocks, run⟩ := (bind_eq_ok _ _ _).mp run
          cases selected with
          | Err e =>
            change Std.bind (ok (core.ops.control_flow.ControlFlow.Break
              (core.result.Result.Err e))) _ = _ at run
            rw [bind_ok] at run
            change Std.bind (ok e) _ = _ at run
            rw [bind_ok] at run
            cases Result.ok_injective run
          | Ok selected =>
            change Std.bind (ok (core.ops.control_flow.ControlFlow.Continue selected)) _ = _ at run
            rw [bind_ok] at run
            obtain ⟨matched, matchRun, run⟩ := (bind_eq_ok _ _ _).mp run
            have matchedTrue : matched = true := by
              cases matched with
              | true => rfl
              | false =>
                simp only [Bool.false_eq_true, ite_false] at run
                obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp run
                cases Result.ok_injective impossible
            subst matchedTrue
            simp only [ite_true] at run
            obtain ⟨merged, merge, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨ret, retAt, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨propagated, propagateRun, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨renumbered, retained⟩, renumberRun, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨owners, -, run⟩ := (bind_eq_ok _ _ _).mp run
            have ownersAgree : ¬ ((owners.len != retained.len) = true) := by
              intro mismatch
              rw [if_pos mismatch] at run
              obtain ⟨_, _, impossible⟩ := (bind_eq_ok _ _ _).mp run
              cases Result.ok_injective impossible
            rw [if_neg ownersAgree] at run
            obtain ⟨⟨finalFrame, framed⟩, frameRun, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨pruned, pruneRun, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨forwarded, forwardRun, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨⟨cleaned, tables, labels⟩, peepholeRun, run⟩ := (bind_eq_ok _ _ _).mp run
            obtain ⟨bracketed, barriersRun, run⟩ := (bind_eq_ok _ _ _).mp run
            have physical := core.result.Result.Ok.inj (Result.ok_injective run)
            refine ⟨_, prologue, selected, growStart, mapped.len, live, offsets.deref, merged, mapped,
              ?_, regsAt, rfl, rfl, rfl, rfl, rfl, frameBound, into, blocks, merge, rfl, ?_,
              low, lowAt, matchRun⟩
            · simp only [selectFunctionInit, initValue, lowAt, liveAt, websAt, allocationAt, bind_ok,
                planAt, phantomAt, recolorAt, savedMaskAt, elideRedsAt, saveAt, stackAt, allocAt, lift, webBytesAt, frameAt,
                ite_eq_left frameBound, safepointsAt, webLocAt, regsAt, ownersAt, detAt, offsetsAt]
            · rw [← physical]
              refine ⟨savedMaskAt, ret, propagated, renumbered, framed, pruned, forwarded, cleaned,
                tables, labels, retAt, propagateRun, renumberRun, ?_, pruneRun, forwardRun,
                peepholeRun, barriersRun, rfl, rfl⟩
              simpa only [finishSelectedFrame, webBytesAt, bind_ok, alloc.vec.Vec.deref_mut]
                using frameRun

/-- A successful production prologue, ordered block selection, and merge run
    from PC zero along a source CFG path to its return. The hot path either
    passes the stack check or starts after its production leaf elision. -/
theorem select_function_entry_refines
    {s labelled entry prologue selected : mach.Sel} {growStart : Usize} {propagate : U32}
    {lv : lower_rt.Liveness} {spRows : Slice U32} {safepoints : Usize}
    {merged : alloc.vec.Vec mach.MachOp} {trim : Bool}
    {check moves body : List mach.MachOp}
    (propagateLabel : mach.new_label s = ok (propagate, labelled))
    (entryReturn : mach.emit_entry_fast_return { labelled with propagate := propagate } = ok entry)
    (hotEntry : entry.in_cold = false)
    (prologueRun : mach.emit_function_prologue s = ok (.Ok growStart, prologue))
    (blockRun : mach.select_function_blocks prologue lv spRows safepoints = ok (.Ok selected))
    (mergeRun : mach.merge_function_ops s.frame growStart selected.ops selected.cold = ok merged)
    (omitRun : omitStackGrowth s.frame selected.ops selected.cold = ok trim)
    (prologueRows : prologue.ops.val = entry.ops.val ++ check ++ [mach.MachOp.FrameEnter s.frame] ++ moves)
    (frameBound : s.frame ≤ mach.MAX_FRAME_BYTES)
    (checkSize : check.length = 5) (coldSize : 3 ≤ selected.cold.val.length)
    (bodyRows : selected.ops.val = prologue.ops.val ++ body)
    (targets : BodyTargets selected.ops.val prologue.ops.val.length)
    {m : MState} (pc : m.pc = 0)
    (checkRuns : FragmentFallsThrough m (if trim then entry.ops.val else entry.ops.val ++ check))
    (moveRuns : ∀ op ∈ moves, MoveExecutable op)
    {Q : MState → Prop} {returnFrame : U32}
    (blocksReturn : ∀ start, start.pc = prologue.ops.val.length →
      (relocatePC prologue.ops.val.length
        ((if trim then entry.ops.val.length else (entry.ops.val ++ check).length) + 1 + moves.length)
        start =
          (applyMoveOps (frameEffect s.target s.ri.sp true s.frame
            (fragmentState m (if trim then entry.ops.val else entry.ops.val ++ check))).adv moves).goto
            ((if trim then entry.ops.val.length else (entry.ops.val ++ check).length) + 1 + moves.length)) →
      mach.select_function_blocks prologue lv spRows safepoints = ok (.Ok selected) →
      ∃ last, Star (machLTS selected.ops.val) start [] last ∧
        selected.ops.val[last.pc]? = some (.FrameExit returnFrame) ∧
        selected.ops.val[last.pc + 1]? = some .Ret ∧ Q last)
    (Q_relocate : ∀ state a b, Q state → Q (relocatePC a b state)) :
    ∃ last, Star (functionLTS s.target s.ri.sp merged.val) m [] last ∧
      merged.val[last.pc]? = some (.FrameExit returnFrame) ∧ merged.val[last.pc + 1]? = some .Ret ∧ Q last := by
  obtain ⟨_, _, growAt, _, _, _⟩ :=
    emit_function_prologue_hot propagateLabel entryReturn hotEntry prologueRun
  let prelude := if trim then entry.ops.val else entry.ops.val ++ check
  let finalPrelude := prelude ++ [mach.MachOp.FrameEnter s.frame] ++ moves
  let cold := if trim then selected.cold.val.drop 3 else selected.cold.val
  have rawSize : growStart.val + 5 ≤ selected.ops.val.length := by
    rw [growAt, bodyRows, prologueRows]
    simp only [List.length_append, List.length_singleton, checkSize]
    omega
  obtain ⟨trim', omitAt, mergedAt⟩ := merge_function_ops_rows rawSize coldSize mergeRun
  have same := Result.ok_injective (omitAt.symm.trans omitRun)
  subst trim'
  have finalRows : merged.val = finalPrelude ++ body ++ cold := by
    rw [mergedAt, growAt, bodyRows, prologueRows]
    cases trim
    · simp [finalPrelude, prelude, cold, List.append_assoc]
    · have dropAt : entry.ops.val.length + 5 = (entry.ops.val ++ check).length := by
        simp [checkSize]
      rw [dropAt]
      simp [finalPrelude, prelude, cold, List.append_assoc]
  have preludePC : finalPrelude.length =
      (if trim then entry.ops.val.length else (entry.ops.val ++ check).length) + 1 + moves.length := by
    cases trim <;> simp only [finalPrelude, prelude, Bool.false_eq_true, ite_false, ite_true,
      List.length_append, List.length_singleton]
  obtain ⟨enter, _⟩ := function_prologue_trace (target := s.target) (sp := s.ri.sp) (body := body ++ cold)
    (by simpa [finalPrelude, List.append_assoc] using finalRows) pc frameBound checkRuns moveRuns
  let ready := (applyMoveOps (frameEffect s.target s.ri.sp true s.frame
    (fragmentState m prelude)).adv moves).goto finalPrelude.length
  have enter' : Star (functionLTS s.target s.ri.sp merged.val) m [] ready := by
    simpa only [ready, finalPrelude, prelude, List.length_append, List.length_singleton] using enter
  let rawReady := ready.goto prologue.ops.val.length
  have relocated : relocatePC prologue.ops.val.length finalPrelude.length rawReady = ready := by
    simp [relocatePC, rawReady, ready, MState.goto]
  obtain ⟨last, blocks, atExit, atRet, result⟩ := blocksReturn rawReady rfl
    (by simpa [preludePC, ready, prelude] using relocated) blockRun
  obtain ⟨trace, bound⟩ := relocate_mach_trace bodyRows finalRows targets blocks (by rfl)
  rw [relocated] at trace
  refine ⟨relocatePC _ _ last, enter'.trans (local_function_trace trace),
    merge_suffix_lookup bodyRows finalRows bound atExit, ?_, Q_relocate _ _ _ result⟩
  have successor : last.pc + 1 - prologue.ops.val.length + finalPrelude.length =
      last.pc - prologue.ops.val.length + finalPrelude.length + 1 := by omega
  simpa only [relocatePC, MState.goto, successor] using
    merge_suffix_lookup bodyRows finalRows (by omega : prologue.ops.val.length ≤ last.pc + 1) atRet

end BeamcProofs.Mach.SelectRefinement
