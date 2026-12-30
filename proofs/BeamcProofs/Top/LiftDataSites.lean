import BeamcProofs.Top.LiftOpcodeSites
import BeamcProofs.Top.LiftB0Tuples
import BeamcProofs.Top.LiftB0Tuple

/-! # Moves and term data at a placed instruction

The sites shared by `move` (64), `init` (17), `swap` (169), the tuple and cons projections (65, 66, 162, 163)
and the constructors `put_list` (69) and `put_tuple2` (164), for any operand the front end accepts and any
plain or typed destination.

* `OperandReads`: the operand reads of a dispatch run as a silent target prefix (`one_operand`, `two_operands`,
  `operand_list`).
* `data_site`: rows after the reads, then register writes (`LocalStepSite.data`); `one_row_site` is the case of
  one row and one destination.
* `bind_site`: no row after the read, the destination is bound to the value read (`LocalStepSite.movePiece`).
* `registers_write_bound`: binding a register to a value already in its target slot keeps the register relation.
-/

namespace BeamcProofs.Top.LiftDataSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftFrame (Register RegistersAgree RegistersSized)
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftReadPrefix (ReadDone RegistersBelow Mono)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private slots_distinct from BeamcProofs.Top.LiftPrimDispatchSites
open private frame_dispatch_parts frameBody swapOperands from BeamcProofs.Sim.BeamToSsa.LiftRelocCallFrame

set_option maxHeartbeats 2000000

/-! ## Registers -/

theorem inRange_of_lay {a b : FnLift} (lay : b.lay = a.lay) {r : Register} (range : r.inRange a) :
    r.inRange b := by
  cases r <;> simpa only [Register.inRange, lay] using range

theorem unaliased_of_lay {a b : FnLift} (lay : b.lay = a.lay) {r : Register} (free : r.unaliased a) :
    r.unaliased b := by
  cases r <;> simpa only [Register.unaliased, lay] using free

theorem liftSlot_of_lay {a b : FnLift} (lay : b.lay = a.lay) (r : Register) : r.liftSlot b = r.liftSlot a := by
  cases r <;> simp only [Register.liftSlot, lay]

theorem sized_of_same {a b : FnLift} (sized : RegistersSized a) (lay : b.lay = a.lay) (regs : b.regs = a.regs) :
    RegistersSized b :=
  LiftPrimDispatchSites.registers_sized_write sized lay (by rw [regs])

/-- **A write through a plain or typed destination** sets the register's slot and nothing else. -/
theorem write_named {state after : FnLift} {input : LiftInput} {index : Usize} {b : beam.BeamArg} {r : Register}
    {id : ssa.ValId} (names : LiftDstNames.Names b r) (range : r.inRange state) (sized : RegistersSized state)
    (run : FnLift.write state input b id index = ok (.Ok (), after)) :
    after = { state with regs := after.regs } ∧
      after.regs.val = state.regs.val.set (r.liftSlot state) (some id) ∧ RegistersSized after := by
  rw [names.write] at run
  obtain ⟨shape, written⟩ := LiftF0Sites.write_register range sized run
  exact ⟨shape, written, LiftPrimDispatchSites.registers_sized_write sized (by rw [shape])
    (by rw [written, List.length_set])⟩

/-- **Binding `dst` to an id whose target slot already holds the value** keeps the register relation: the source
writes `dst`, the target writes nothing. -/
theorem registers_write_bound {state after : FnLift} {entry : List ssa.ValId} {source target : RegFile}
    {dst : Register} {id : ssa.ValId} {value : FullVal}
    (dstRange : dst.inRange state) (aliasFree : dst.unaliased state) (layout : after.lay = state.lay)
    (written : after.regs.val = state.regs.val.set (dst.liftSlot state) (some id)) (sized : RegistersSized state)
    (held : target (CoreToFullSsa.slot entry id) = some value) (agree : RegistersAgree state entry source target) :
    RegistersAgree after entry (source.write dst.beamSlot value) target := by
  have inside : dst.liftSlot state < state.regs.val.length := sized.slot_inside dstRange
  obtain ⟨xs, ys, dxs, dys, fs, dfs⟩ := agree
  have before : ∀ r : Register, r.inRange state → ∀ bound,
      state.regs.val[r.liftSlot state]? = some (some bound) →
      source r.beamSlot = target (CoreToFullSsa.slot entry bound) ∧ (source r.beamSlot).isSome := by
    intro r range bound binding
    cases r with
    | x index => exact ⟨xs index.val range bound binding, dxs index.val range bound binding⟩
    | y index => exact ⟨ys index.val range bound binding, dys index.val range bound binding⟩
  have goal : ∀ r : Register, r.inRange state → ∀ bound,
      after.regs.val[r.liftSlot state]? = some (some bound) →
      source.write dst.beamSlot value r.beamSlot = target (CoreToFullSsa.slot entry bound) ∧
        (source.write dst.beamSlot value r.beamSlot).isSome := by
    intro r range bound binding
    rw [written] at binding
    by_cases same : r = dst
    · subst r
      rw [List.getElem?_set_self inside] at binding
      obtain rfl := Option.some.inj (Option.some.inj binding)
      rw [held]
      simp [RegFile.write]
    · obtain ⟨liftNe, beamNe⟩ := slots_distinct range dstRange aliasFree same
      rw [List.getElem?_set_ne (Ne.symm liftNe)] at binding
      simp only [RegFile.write, if_neg (Ne.symm beamNe)]
      exact before r range bound binding
  have liftBelow : dst.liftSlot state < state.lay.nx.val + state.lay.ny.val := by
    cases dst <;> simp only [Register.liftSlot, Register.inRange] at dstRange ⊢ <;> omega
  have beamBelow := Register.unaliased_below_float aliasFree
  have goalX : ∀ i < state.lay.nx.val, ∀ bound, after.regs.val[i]? = some (some bound) →
      source.write dst.beamSlot value i = target (CoreToFullSsa.slot entry bound) ∧
        (source.write dst.beamSlot value i).isSome := by
    intro i range bound binding
    let index := UScalar.ofNatCore (ty := .U32) i (Nat.lt_trans range state.lay.nx.bv.isLt)
    exact goal (.x index) range bound binding
  have goalY : ∀ i < state.lay.ny.val, ∀ bound,
      after.regs.val[state.lay.nx.val + i]? = some (some bound) →
      source.write dst.beamSlot value (1024 + i) = target (CoreToFullSsa.slot entry bound) ∧
        (source.write dst.beamSlot value (1024 + i)).isSome := by
    intro i range bound binding
    let index := UScalar.ofNatCore (ty := .U32) i (Nat.lt_trans range state.lay.ny.bv.isLt)
    exact goal (.y index) range bound binding
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i range bound binding
    rw [layout] at range
    exact (goalX i range bound binding).1
  · intro i range bound binding
    rw [layout] at range binding
    exact (goalY i range bound binding).1
  · intro i range bound binding
    rw [layout] at range
    exact (goalX i range bound binding).2
  · intro i range bound binding
    rw [layout] at range binding
    exact (goalY i range bound binding).2
  · intro i range bound binding
    rw [layout] at range binding
    rw [written, List.getElem?_set_ne (by omega)] at binding
    simp only [RegFile.write, ite_eq_right (show dst.beamSlot ≠ 2049 + i by omega)]
    exact fs i range bound binding
  · intro i range bound binding
    rw [layout] at range binding
    rw [written, List.getElem?_set_ne (by omega)] at binding
    simp only [RegFile.write, ite_eq_right (show dst.beamSlot ≠ 2049 + i by omega)]
    exact dfs i range bound binding

/-! ## Operands and destinations of a placed instruction -/

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- A decoded destination names an unaliased register of the layout. -/
theorem destination (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    {b : beam.BeamArg} {d : Nat} (decoded : Frontend.register b = some d) (member : b ∈ p.ins.args.val) :
    ∃ r : Register, LiftDstNames.Names b r ∧ r.beamSlot = d ∧ r.inRange p.site.state ∧
      r.unaliased p.site.state :=
  LiftRecordFamilySites.dst_of_register decoded
    (LiftCleanEntry.placed_layout p.setting p.shape.toPlainBytecode p.site).2.1 (p.below b member)

/-- **The operand reads of a dispatch.** Whenever the row and the tables of the read state are kept by the
function, the target runs a silent prefix after which the ids hold the values. `extra` is what else the reads
give. -/
def OperandReads (runtime : Runtime World) (lifted : LiftSsaExt.Program) (site : FramePlacement core s.frame t.frame)
    (readState : FnLift) (ids : List ssa.ValId) (values : List FullVal) (extra : Prop) : Prop :=
  ∀ readRow, readState.blocks.val[site.current.val]? = some readRow →
    readRow.instrs.val <+: site.original.instrs.val →
    readState.val_types.val <+: site.fn.val_types.val →
    readState.new_lits.val <+: site.lifted.emitted.new_lits.val →
    ∃ ready, LiftBranchTrace.Prefix runtime lifted t ready [] ∧ ReadDone site readState readRow ready ∧
      (ids.map (CoreToFullSsa.operand site.entry.params.val)).mapM (FullSsa.Operand.read ready.frame.regs) =
        some values ∧ extra

theorem one_operand (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    {arg : beam.BeamArg} {src : FullBeam.Src} {x : FullVal} {id : ssa.ValId} {readState : FnLift}
    (read : FnLift.read p.site.state p.site.lifted.input arg p.site.bytecode = ok (.Ok id, readState))
    (inRange : LiftReadPrefix.ArgInRange p.site.state arg) (decoded : p.site.context.src arg = some src)
    (value : src.read s.frame.regs = some x) :
    OperandReads runtime lifted p.site readState [id] [x] (id.val < readState.val_types.val.length) := by
  intro readRow rowAt later types lits
  have mono := LiftReadPrefix.read_mono read p.site.active
  have fit := p.site.lifted.values_fit types
  obtain ⟨ready, run, done, got, grows⟩ := LiftReadPrefix.read_step (runtime := runtime) p.site p.setting.links
    (uniqueIds core real) p.site.lifted.rows (ReadDone.start p.site) read decoded value inRange p.linked lits rowAt
    later (types_kept_of_prefix types) p.site.lifted.fits.2 (by have := mono.types.length_le; omega)
  refine ⟨ready, run, done, ?_, grows.named⟩
  simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil]
  rw [got]
  rfl

theorem two_operands (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    {a b : beam.BeamArg} {sa sb : FullBeam.Src} {x y : FullVal} {v w : ssa.ValId} {mid readState : FnLift}
    (readA : FnLift.read p.site.state p.site.lifted.input a p.site.bytecode = ok (.Ok v, mid))
    (readB : FnLift.read mid p.site.lifted.input b p.site.bytecode = ok (.Ok w, readState))
    (rangeA : LiftReadPrefix.ArgInRange p.site.state a) (rangeB : LiftReadPrefix.ArgInRange p.site.state b)
    (decodedA : p.site.context.src a = some sa) (decodedB : p.site.context.src b = some sb)
    (valueA : sa.read s.frame.regs = some x) (valueB : sb.read s.frame.regs = some y) :
    OperandReads runtime lifted p.site readState [v, w] [x, y] True := by
  intro readRow rowAt later types lits
  have first := LiftReadPrefix.read_mono readA p.site.active
  have second := LiftReadPrefix.read_mono readB (first.fields.2.2.1.trans p.site.active)
  have fit := p.site.lifted.values_fit types
  obtain ⟨midRow, midAt, _⟩ := first.row _ p.site.prefixAt
  obtain ⟨lastRow, lastAt, midGrows⟩ := second.row _ midAt
  obtain rfl := Option.some.inj (lastAt.symm.trans rowAt)
  obtain ⟨u, run1, done1, got1, grows1⟩ := LiftReadPrefix.read_step (runtime := runtime) p.site p.setting.links
    (uniqueIds core real) p.site.lifted.rows (ReadDone.start p.site) readA decodedA valueA rangeA p.linked
    (second.lits.trans lits) midAt (midGrows.trans later) (types_kept_of_prefix (second.types.trans types))
    p.site.lifted.fits.2 (by have := first.types.length_le; have := second.types.length_le; omega)
  obtain ⟨ready, run2, done2, got2, grows2⟩ := LiftReadPrefix.read_step (runtime := runtime) p.site p.setting.links
    (uniqueIds core real) p.site.lifted.rows done1 readB decodedB valueB
    (LiftBitFloatSite.argInRange_of_lay first.fields.2.1 rangeB) p.linked lits rowAt later
    (types_kept_of_prefix types) p.site.lifted.fits.2 (by have := second.types.length_le; omega)
  have still : (CoreToFullSsa.operand p.site.entry.params.val v).read ready.frame.regs = some x := by
    rw [← got1]
    simp only [CoreToFullSsa.operand, FullSsa.Operand.read]
    exact grows2.kept v grows1.named
  refine ⟨ready, run1.append run2, done2, ?_, trivial⟩
  simp only [List.map_cons, List.map_nil, List.mapM_cons, List.mapM_nil]
  rw [still, got2]
  rfl

theorem operand_list (p : PlacedAt runtime core real lifted folded entry s t op instruction)
    {items : alloc.vec.Vec beam.BeamArg} {srcs : List FullBeam.Src} {xs : List FullVal}
    {vs : alloc.vec.Vec ssa.ValId} {readState : FnLift}
    (read : FnLift.read_list p.site.state p.site.lifted.input items.deref p.site.bytecode = ok (.Ok vs, readState))
    (inRange : ∀ a ∈ items.val, LiftReadPrefix.ArgInRange p.site.state a)
    (decoded : items.val.mapM p.site.context.src = some srcs)
    (values : srcs.mapM (FullBeam.Src.read s.frame.regs) = some xs) :
    OperandReads runtime lifted p.site readState vs.val xs True := by
  intro readRow rowAt later types lits
  obtain ⟨ready, run, done, got, _⟩ := LiftReadPrefix.read_prefix_list (runtime := runtime) p.site p.setting.links
    (uniqueIds core real) p.site.lifted.rows read (by rw [LiftB0Tuple.deref_val]; exact decoded) values
    (fun a member => inRange a (by rwa [LiftB0Tuple.deref_val] at member)) p.linked lits rowAt later types
  exact ⟨ready, run, done, got, trivial⟩

/-! ## Rows after the reads -/

/-- **Rows after the reads, then register writes.** The dispatch reads its operands (`reads`, up to `readState`),
allocates (`allocated`), emits the rows of `data` and writes its destinations. `registers` is the effect of the
writes on the register relation. -/
theorem data_site (p : PlacedAt runtime core real lifted folded entry s t op instruction) (single : p.rest = [])
    {data : LiftData.Instruction} (opcode : p.ins.opcode = data.opcode) {after : FnLift}
    (dispatch : FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block =
      ok (.Ok 0#usize, after))
    {readState allocated written : FnLift} (mono : Mono p.site.current p.site.state readState)
    (sameCur : allocated.cur = readState.cur) (sameBlocks : allocated.blocks = readState.blocks)
    (emits : LiftData.Emits allocated data.emitted written)
    (writes : LiftData.Writes p.site.lifted.input p.site.bytecode written after)
    (types : readState.val_types.val <+: after.val_types.val) (lits : after.new_lits = readState.new_lits)
    (stack : after.hstack = readState.hstack) (sized : RegistersSized after)
    {srcs : List FullBeam.Src} {dsts : List Nat} {args values : List FullVal} {sourceRegs : RegFile}
    (same : instruction = data.source srcs dsts) (computed : LiftData.Values data args values)
    (readSource : srcs.mapM (FullBeam.Src.read s.frame.regs) = some args)
    (putSource : s.frame.regs.writeMany dsts values = some sourceRegs)
    {extra : Prop} (reads : OperandReads runtime lifted p.site readState data.inputs args extra)
    (stable : extra → data.readSlotStable p.site.entry.params.val)
    (registers : ∀ regs : RegFile, RegistersBelow readState →
      RegistersAgree readState p.site.entry.params.val s.frame.regs regs →
      (data.inputs.map (CoreToFullSsa.operand p.site.entry.params.val)).mapM (FullSsa.Operand.read regs) =
        some args →
      RegistersAgree after p.site.entry.params.val sourceRegs
        (data.targetRegisters p.site.entry.params.val regs values)) :
    LocalStepSite runtime folded lifted s t p.site := by
  have kept := dispatch_kept p.site.lifted p.site.emission p.site.active p.stopAt p.within dispatch
  obtain ⟨-, -, curR, -, stackR, -⟩ := mono.fields
  obtain ⟨readRow, readAt, _⟩ := mono.row _ p.site.prefixAt
  let emission : LiftData.Emission p.site.lifted.input p.site.bytecode after data :=
    ⟨allocated, written, emits, writes⟩
  have allocCur : emission.allocated.cur = some p.site.current := sameCur.trans (curR.trans p.site.active)
  have allocAt : emission.allocated.blocks.val[p.site.current.val]? = some readRow := by
    show allocated.blocks.val[p.site.current.val]? = _
    rw [sameBlocks]; exact readAt
  obtain ⟨nextRow, _, nextAt, nextBody⟩ := emission.row allocCur allocAt
  obtain ⟨next, _, emitted⟩ :=
    p.site.lifted.emitsIn_successor p.site.emission p.site.active p.stopAt p.within dispatch
  have keptRow : nextRow.instrs.val <+: p.site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (p.site.lifted.emitsIn_retained emitted).1 _ _ nextAt
    obtain rfl := Option.some.inj (p.site.originalAt.symm.trans atFinal)
    exact body
  rw [nextBody] at keptRow
  obtain ⟨ready, setup, done, operands, more⟩ := reads readRow readAt ((List.prefix_append _ _).trans keptRow)
    (types.trans kept.1) (by rw [← lits]; exact kept.2)
  obtain ⟨prelude, hpre⟩ := done.grows
  have handlersReady : FrameHandlersAgree p.site.context p.site.state s.frame ready.frame :=
    LiftB0Tuple.handlers_retarget p.site.handlers done.handlersTarget.1 done.handlersTarget.2
  exact .data {
    external := linkExternal real.link
    funIndex := real.funTable
    projected := p.setting.links
    uniqueFunctionIds := uniqueIds core real
    fits := p.site.lifted.rows
    ins := p.ins
    operation := data
    bytecode := p.found
    opcode := opcode
    after := after
    dispatch := dispatch
    stop := p.stop
    stopAt := p.stopAt
    within := p.within
    sourceOffset := p.next single
    prelude := prelude
    emitted := emission
    allocatedRow := readRow
    allocatedActive := allocCur
    allocatedAt := allocAt
    priorBody := hpre.symm
    nextPrefix := by rw [hpre]; exact keptRow
    ready := ready
    readOperands := setup.steps
    readyPoint := by
      rw [done.point]
      congr 2
      rw [← hpre]; simp
    readyStack := setup.stack
    readyProcess := setup.process
    sourceArgs := srcs
    sourceWrites := dsts
    sourceFetch := p.fetched.trans (congrArg some same)
    args := args
    values := values
    computed := computed
    readSource := readSource
    readTarget := operands
    inputStable := stable more
    sourceRegs := sourceRegs
    putSource := putSource
    sized := sized
    registers := registers _ done.below done.registers operands
    handlers := LiftPrimDispatchSites.handlers_advance
      (targetRegs := data.targetRegisters p.site.entry.params.val ready.frame.regs values)
      handlersReady (stack.trans stackR) }

/-- **One row and one destination** after the reads: the row's fresh id is bound to the destination. -/
theorem one_row_site (p : PlacedAt runtime core real lifted folded entry s t op instruction) (single : p.rest = [])
    {data : LiftData.Instruction} (opcode : p.ins.opcode = data.opcode) {after : FnLift}
    (dispatch : FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block =
      ok (.Ok 0#usize, after))
    {readState allocated emitted : FnLift} (mono : Mono p.site.current p.site.state readState)
    {id : ssa.ValId} (fresh : FnLift.new_val readState .Term = ok (id, allocated))
    {row : ssa.SsaInstr} (rows : data.emitted = [row]) (emit : FnLift.emit allocated row = ok emitted)
    {b : beam.BeamArg} {d : Nat}
    (write : FnLift.write emitted p.site.lifted.input b id p.site.bytecode = ok (.Ok (), after))
    (targets : data.targetWrites p.site.entry.params.val = [CoreToFullSsa.slot p.site.entry.params.val id])
    (decoded : Frontend.register b = some d) (member : b ∈ p.ins.args.val)
    {srcs : List FullBeam.Src} {args : List FullVal} {value : FullVal}
    (same : instruction = data.source srcs [d]) (computed : LiftData.Values data args [value])
    (readSource : srcs.mapM (FullBeam.Src.read s.frame.regs) = some args)
    {extra : Prop} (reads : OperandReads runtime lifted p.site readState data.inputs args extra)
    (stable : data.readSlotStable p.site.entry.params.val) :
    LocalStepSite runtime folded lifted s t p.site := by
  obtain ⟨dst, names, rfl, dstRange, aliasFree⟩ := destination p decoded member
  have kept := dispatch_kept p.site.lifted p.site.emission p.site.active p.stopAt p.within dispatch
  have regsR := mono.fields.1
  have layR := mono.fields.2.1
  have allocShape := LiftRegisters.value_allocation_shape fresh
  have allocTypes := LiftB0Tuple.new_val_types fresh
  have emitShape := (LiftLiteral.emit_fields emit).1
  have emittedLay : emitted.lay = readState.lay := by rw [emitShape, allocShape]
  have emittedRegs : emitted.regs = readState.regs := by rw [emitShape, allocShape]
  have readSized : RegistersSized readState := sized_of_same p.site.registerWidth layR regsR
  have readRange := inRange_of_lay layR dstRange
  obtain ⟨afterShape, written, sized⟩ := write_named names (inRange_of_lay emittedLay readRange)
    (sized_of_same readSized emittedLay emittedRegs) write
  have afterTypes : after.val_types.val = readState.val_types.val ++ [.Term] := by
    rw [afterShape, emitShape]; exact allocTypes
  have types : readState.val_types.val <+: after.val_types.val := by
    rw [afterTypes]; exact List.prefix_append _ _
  have idIs := (LiftReadPrefix.new_val_shape fresh (p.site.lifted.values_fit (types.trans kept.1))).2.2
  refine data_site (allocated := allocated) p single opcode dispatch mono (by rw [allocShape]) (by rw [allocShape])
    (by rw [rows]; exact .next emit (.done _)) (.next write (.done _)) types
    (by rw [afterShape, emitShape, allocShape]) (by rw [afterShape, emitShape, allocShape]) sized same computed
    readSource rfl reads (fun _ => stable) ?_
  intro regs below agree _
  rw [show data.targetRegisters p.site.entry.params.val regs [value] =
    regs.write (CoreToFullSsa.slot p.site.entry.params.val id) value by
      simp [LiftData.Instruction.targetRegisters, targets]]
  exact LiftPrimDispatchSites.registers_write_fresh readRange (unaliased_of_lay layR aliasFree)
    (by rw [afterShape]; exact emittedLay) (by rw [written, emittedRegs, liftSlot_of_lay emittedLay]) readSized
    below (le_of_eq idIs.symm) agree

/-! ## No row after the read -/

/-- **The destination is bound to the value read.** The source moves the value, the target only runs the read. -/
theorem bind_site (p : PlacedAt runtime core real lifted folded entry s t op instruction) (single : p.rest = [])
    {after : FnLift}
    (dispatch : FnLift.lift_instr p.site.state p.site.lifted.input p.site.bytecode p.site.block =
      ok (.Ok 0#usize, after))
    {readState : FnLift} (mono : Mono p.site.current p.site.state readState) {id : ssa.ValId}
    {b : beam.BeamArg} {d : Nat}
    (write : FnLift.write readState p.site.lifted.input b id p.site.bytecode = ok (.Ok (), after))
    (decoded : Frontend.register b = some d) (member : b ∈ p.ins.args.val)
    {src : FullBeam.Src} {value : FullVal} (same : instruction = .reference (.exec .move [src] [d]))
    (readSource : src.read s.frame.regs = some value)
    {extra : Prop} (reads : OperandReads runtime lifted p.site readState [id] [value] extra) :
    LocalStepSite runtime folded lifted s t p.site := by
  obtain ⟨dst, names, rfl, dstRange, aliasFree⟩ := destination p decoded member
  have kept := dispatch_kept p.site.lifted p.site.emission p.site.active p.stopAt p.within dispatch
  obtain ⟨regsR, layR, curR, -, stackR, -⟩ := mono.fields
  obtain ⟨readRow, readAt, _⟩ := mono.row _ p.site.prefixAt
  have readSized : RegistersSized readState := sized_of_same p.site.registerWidth layR regsR
  have readRange := inRange_of_lay layR dstRange
  obtain ⟨afterShape, written, sized⟩ := write_named names readRange readSized write
  have afterAt : after.blocks.val[p.site.current.val]? = some readRow := by rw [afterShape]; exact readAt
  obtain ⟨next, width, emitted⟩ :=
    p.site.lifted.emitsIn_successor p.site.emission p.site.active p.stopAt p.within dispatch
  have later : readRow.instrs.val <+: p.site.original.instrs.val := by
    obtain ⟨final, atFinal, _, body⟩ := (p.site.lifted.emitsIn_retained emitted).1 _ _ afterAt
    obtain rfl := Option.some.inj (p.site.originalAt.symm.trans atFinal)
    exact body
  have typesR : readState.val_types = after.val_types := by rw [afterShape]
  have litsR : readState.new_lits = after.new_lits := by rw [afterShape]
  obtain ⟨ready, setup, done, operands, _⟩ := reads readRow readAt later (by rw [typesR]; exact kept.1)
    (by rw [litsR]; exact kept.2)
  have held : ready.frame.regs (CoreToFullSsa.slot p.site.entry.params.val id) = some value := by
    cases h : ready.frame.regs (CoreToFullSsa.slot p.site.entry.params.val id) with
    | none => simp [CoreToFullSsa.operand, FullSsa.Operand.read, h] at operands
    | some v => simpa [CoreToFullSsa.operand, FullSsa.Operand.read, h] using operands
  have handlersReady : FrameHandlersAgree p.site.context p.site.state s.frame ready.frame :=
    LiftB0Tuple.handlers_retarget p.site.handlers done.handlersTarget.1 done.handlersTarget.2
  have agree := registers_write_bound readRange (unaliased_of_lay layR aliasFree)
    (show after.lay = readState.lay by rw [afterShape]) written readSized held done.registers
  have nextWidth : next.val = p.site.bytecode.val + 1 := by simpa using width
  refine .movePiece (p.fetched.trans (congrArg some same)) readSource setup (.inl ⟨p.site.advance p.stopAt p.within
    dispatch width (by rw [afterShape]; exact curR.trans p.site.active) afterAt
    (by rw [nextWidth]; exact p.next single) rfl done.point agree sized ?_⟩)
  have stack : after.hstack = p.site.state.hstack := by rw [afterShape]; exact stackR
  unfold FrameHandlersAgree at handlersReady ⊢
  rw [stack]
  exact handlersReady

/-! ## Dispatches -/

/-- **`swap` (169)**: both operands are read, then each register is bound to the other's value. -/
theorem swap_run {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 169#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ a b x y first second middle,
      Slice.index_usize ins.args.deref 0#usize = ok a ∧ Slice.index_usize ins.args.deref 1#usize = ok b ∧
      FnLift.read state input a index = ok (.Ok x, first) ∧ FnLift.read first input b index = ok (.Ok y, second) ∧
      FnLift.write second input a y index = ok (.Ok (), middle) ∧
      FnLift.write middle input b x index = ok (.Ok (), after) ∧ skip = 0#usize := by
  obtain ⟨body, rfl⟩ := frame_dispatch_parts (kind := .swap) found opcode run
  change swapOperands input ins.args.deref index state = _ at body
  unfold swapOperands at body
  obtain ⟨a, aAt, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨x, first, readA, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨b, bAt, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨y, second, readB, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨⟨⟩, middle, writeA, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨⟨⟩, last, writeB, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective body)
  exact ⟨a, b, x, y, first, second, middle, aAt, bAt, readA, readB, writeA, writeB, rfl⟩

/-- **`init` (17)** lifts as a move of `nil`: the constant row is the one a read of `nil` emits. -/
theorem init_run {state after : FnLift} {input : LiftInput} {ins : beam.BeamInstr} {index block skip : Usize}
    (found : input.m.code.val[index.val]? = some ins) (opcode : ins.opcode = 17#u16)
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    ∃ b id readState, Slice.index_usize ins.args.deref 0#usize = ok b ∧
      FnLift.read state input .Nil index = ok (.Ok id, readState) ∧
      FnLift.write readState input b id index = ok (.Ok (), after) ∧ skip = 0#usize := by
  obtain ⟨body, rfl⟩ := frame_dispatch_parts (kind := .init) found opcode run
  change LiftLiteral.constructWrite state input ins.args.deref 0#usize (fun dst => ok (.ConstNil dst)) index = _
    at body
  unfold LiftLiteral.constructWrite LiftLiteral.writeResult LiftLiteral.writeOperand at body
  obtain ⟨⟨id, allocated⟩, fresh, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨row, built, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain rfl := Result.ok_injective built
  obtain ⟨emitted, emit, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨b, bAt, body⟩ := (bind_eq_ok _ _ _).mp body
  obtain ⟨⟨⟩, last, write, body⟩ := LiftLiteral.lift_continue_success body
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective body)
  refine ⟨b, id, emitted, bAt, ?_, write, rfl⟩
  simp [FnLift.read, FnLift.rid, FnLift.emit_constant, ssa.lift.constant_instr, fresh, emit]

end BeamcProofs.Top.LiftDataSites
