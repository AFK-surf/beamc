import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftHopF0FallthroughSite
import BeamcProofs.Sim.BeamToSsa.LiftEmissionKept
import BeamcProofs.Frontend.LabelsUnique
import BeamcProofs.Frontend.DecodeShapes
import BeamcProofs.Frontend.DecodeShapeArgs
import BeamcProofs.Frontend.DecodeSoundness

/-! **`EDGE-LABEL-LANDING` (Front C).** A production edge from a placed live site to a label block
(the label is among `effect_of`'s edges and `edge_args` succeeds) reads its arguments from a register
file that agrees with the target frame on the site's values, runs a silent landing path into the
compacted destination row, and lands at a `PendingBlockLabel` on the label's source PC. One statement
for the three consumers: the fall-through jump (`fallthroughSiteF0`), the test fail arm
(TEST-ARMS-B0, Front B) and the `select_val` arms (L9, F-B). Sub-inputs: `EdgeArgsRead`
(G4-bsmatch, `RegistersAgree` mapped ⇒ defined) and `PlacementEntered` (Front C). -/

namespace BeamcProofs.Sim.BeamToSsa.LiftF0Split

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok push_ok add1_ok)

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- A label block number names a block start at a `label` instruction carrying that label. -/
def LabelStarts (code : alloc.vec.Vec beam.BeamInstr) (starts : alloc.vec.Vec Usize)
    (labels : alloc.vec.Vec U32) : Prop :=
  ∀ (lab : Nat) (n : U32), labels.val[lab]? = some n → n ≠ BeamcCore.Lift.ssa.program.NONE →
    ∃ (k : Nat) (p : Usize) (ins : beam.BeamInstr) (ba : beam.BeamArg) (v : U64),
      k % 2 ^ 32 = n.val ∧ starts.val[k]? = some p ∧ code.val[p.val]? = some ins ∧
      ins.opcode = beam.opcodes.OP_LABEL ∧ ins.args.val[0]? = some ba ∧ BeamcCore.Lift.ssa.lift.uval ba = ok v ∧
      (UScalar.cast .Usize v).val = lab

theorem split_label_starts {self after : FnLift} {input : LiftInput} (emptyStarts : self.bstart.val = [])
    (noLabels : ∀ x ∈ self.label_block.val, x = BeamcCore.Lift.ssa.program.NONE)
    (run : FnLift.split_blocks self input = ok (.Ok (), after)) :
    LabelStarts input.m.code after.bstart after.label_block := by
  unfold FnLift.split_blocks at run
  obtain ⟨⟨status, starts, ends, marks⟩, loopRun, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨statusOk, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  subst statusOk
  unfold FnLift.split_blocks_loop at loopRun
  let Inv (state : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec U32 × Usize) : Prop :=
    LabelStarts input.m.code state.1 state.2.2.1
  let Goal (o : core.result.Result Unit beamc_core.CompileError × alloc.vec.Vec Usize × alloc.vec.Vec Usize ×
      alloc.vec.Vec U32) : Prop :=
    o.1 = .Ok () → LabelStarts input.m.code o.2.1 o.2.2.2
  have result := BeamcProofs.Opt.Escape.loop_success _ Inv Goal ?step ?finish _ _ ?initial loopRun
  · exact result rfl
  case initial =>
    intro lab n found present
    exact absurd (noLabels n (List.mem_of_getElem? found)) present
  case step =>
    rintro ⟨cur, ends1, labels1, i⟩ next held step
    change LabelStarts input.m.code cur labels1 at held
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · obtain ⟨bi, biAt, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨biInside, biEq⟩ := vidx_ok _ _ _ biAt
      split at step
      · rename_i isLabel
        obtain ⟨ba, baAt, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨baInside, baEq⟩ := vidx_ok _ _ _ baAt
        obtain ⟨v, vRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨lab, labRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, back⟩, backRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨labInside, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ backRun
        obtain ⟨number, numberRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨ends2, labels2⟩, pairRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨starts3, pushStart, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨ends3, pushEnd, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
        have labEq : lab = UScalar.cast .Usize v := by
          simp only [lift] at labRun; exact (Result.ok_injective labRun).symm
        have numberEq : number = UScalar.cast .U32 (alloc.vec.Vec.len cur) := by
          simp only [lift] at numberRun; exact (Result.ok_injective numberRun).symm
        have labelsEq : labels2.val = labels1.val.set lab.val number := by
          split at pairRun
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
            simp [alloc.vec.Vec.set_val_eq]
          · obtain ⟨_, _, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
            obtain ⟨⟨_, back1⟩, back1Run, pairRun⟩ := (bind_eq_ok _ _ _).mp pairRun
            obtain ⟨_, _, rfl⟩ := BeamcProofs.Opt.Escape.vidx_mut_ok _ _ _ _ back1Run
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective pairRun)
            simp [alloc.vec.Vec.set_val_eq]
        have startsEq := BeamcProofs.Ssa.push_ok _ _ _ pushStart
        intro lab' n found present
        change labels2.val[lab']? = some n at found
        rw [labelsEq, List.getElem?_set] at found
        split at found
        · rename_i same
          obtain ⟨-, rfl⟩ := same
          obtain rfl := Option.some.inj found
          refine ⟨cur.val.length, i, bi, ba, v, ?_, ?_, ?_, isLabel, ?_, vRun, ?_⟩
          · rw [numberEq, UScalar.cast_val_eq]; simp [alloc.vec.Vec.len_val, alloc.vec.Vec.length]
          · rw [startsEq]; simp
          · rw [biEq]; exact List.getElem?_eq_getElem biInside
          · rw [baEq]; exact List.getElem?_eq_getElem baInside
          · rw [labEq]
        · obtain ⟨k, p, ins, ba', v', mod, at', code, op, arg, uv, cast⟩ := held lab' n found present
          refine ⟨k, p, ins, ba', v', mod, ?_, code, op, arg, uv, cast⟩
          rw [startsEq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp at').1]
          exact at'
      · obtain ⟨empty?, emptyRun, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
        · obtain ⟨i', advance, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.cont.inj (Result.ok_injective step)).symm
          exact held
    · cases Result.ok_injective step
  case finish =>
    rintro ⟨cur, ends1, labels1, i⟩ out held step
    simp only [FnLift.split_blocks_loop.body] at step
    split at step
    · obtain ⟨bi, _, step⟩ := (bind_eq_ok _ _ _).mp step
      split at step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        cases Result.ok_injective step
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        split at step
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
          intro failed
          cases failed
        · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          cases Result.ok_injective step
    · obtain rfl := (ControlFlow.done.inj (Result.ok_injective step)).symm
      intro _
      exact held

end BeamcProofs.Sim.BeamToSsa.LiftF0Split

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open Spec FullMachine

/-- One step of a running sum: the entry after position `j` adds the `j`-th width. -/
theorem scanl_step {α : Type} (w : α → Nat) :
    ∀ (xs : List α) (start j : Nat) (x : α), xs[j]? = some x → ∀ v,
      (xs.scanl (fun pc x => pc + w x) start)[j]? = some v →
      (xs.scanl (fun pc x => pc + w x) start)[j + 1]? = some (v + w x)
  | [], _, _, _, h, _, _ => by simp at h
  | y :: ys, start, j, x, h, v, hv => by
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.scanl_cons, List.getElem?_cons_zero, Option.some.injEq] at hv
      subst hv
      simp [List.scanl_cons]
    | succ j =>
      rw [List.scanl_cons, List.getElem?_cons_succ] at hv ⊢
      exact scanl_step w ys (start + w y) j x (by simpa using h) v hv

/-- A `label` instruction is one source PC wide. -/
theorem label_offsets {m : beamc_core.beam.BeamModule} {p : Nat} {ins : beamc_core.beam.BeamInstr}
    (code : m.code.val[p]? = some ins) (op : ins.opcode = beamc_core.beam.opcodes.OP_LABEL) {pc : Nat}
    (at_ : (Frontend.instructionOffsets m)[p]? = some pc) :
    (Frontend.instructionOffsets m)[p + 1]? = some (pc + 1) := by
  simp only [Frontend.instructionOffsets, List.getElem?_toArray] at at_ ⊢
  have width : Frontend.instructionWidth m ins = 1 := by
    have : ins.opcode.val = 1 := by rw [op]; with_unfolding_all rfl
    simp [Frontend.instructionWidth, this]
  have h := scanl_step (Frontend.instructionWidth m) _ 0 p ins code pc at_
  rw [width] at h
  exact h

/-- **A label block starts at its label.** The block a label names (`LabelBlock`) starts at a `label`
instruction carrying that label, when the block table fits `u32`. -/
theorem FramePlacement.label_start {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {lab : U32} {dest : Usize}
    (named : LiftHandlerAnalysis.LabelBlock site.state lab dest)
    (width : site.state.bstart.val.length ≤ U32.max) :
    ∃ (p : Usize) (ins : beam.BeamInstr) (ba : beam.BeamArg) (v : U64),
      site.state.bstart.val[dest.val]? = some p ∧ site.lifted.input.m.code.val[p.val]? = some ins ∧
      ins.opcode = beam.opcodes.OP_LABEL ∧ ins.args.val[0]? = some ba ∧
      BeamcCore.Lift.ssa.lift.uval ba = ok v ∧ (UScalar.cast .Usize v).val = lab.val := by
  obtain ⟨info, prepared⟩ := site.lifted.prepared
  obtain ⟨labels, split, resized, splitRun, _, _, sameStarts, _, sameLabels, _, _⟩ :=
    LiftF0Split.prepared_frame prepared
  have tables := (LiftEdgeProduction.site_tables site.lifted site.emission).trans site.lifted.startTables
  have starts : site.state.bstart = site.lifted.ready.bstart := congrArg (fun x => x.2.2.1) tables
  have labelsEq : site.state.label_block = site.lifted.ready.label_block :=
    congrArg (fun x => x.2.2.2.2.1) tables
  have initial : labels.val = List.replicate (UScalar.cast .Usize site.lifted.input.m.label_count).val
      BeamcCore.Lift.ssa.program.NONE := by
    have spec := alloc.vec.Vec.resize_spec Aeneas.Std.core.clone.CloneU32 (alloc.vec.Vec.new U32)
      (UScalar.cast .Usize site.lifted.input.m.label_count) BeamcCore.Lift.ssa.program.NONE rfl
    rw [resized] at spec
    simpa [List.resize] using (WP.spec_ok labels).mp spec
  have startsFact := LiftF0Split.split_label_starts
    (self := LiftFunction.initialState site.lifted.input info labels) rfl
    (fun x mem => by
      change x ∈ labels.val at mem
      rw [initial] at mem
      exact List.eq_of_mem_replicate mem) splitRun
  obtain ⟨n, at', present, destEq⟩ := named
  rw [labelsEq, sameLabels] at at'
  obtain ⟨k, p, ins, ba, v, mod, startAt, code, op, arg, uv, cast⟩ := startsFact lab.val n at' present
  have kInside : k < split.bstart.val.length := (List.getElem?_eq_some_iff.mp startAt).1
  have kEq : k = dest.val := by
    have : split.bstart.val.length ≤ U32.max := by rw [← sameStarts, ← starts]; exact width
    have : U32.max < 2 ^ 32 := by simp [U32.max, U32.numBits]
    rw [destEq, ← mod]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  subst kEq
  refine ⟨p, ins, ba, v, ?_, code, op, arg, uv, cast⟩
  rw [starts, sameStarts]; exact startAt


end BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Sim.BeamToSsa.LiftMixed

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open Spec FullMachine BeamcProofs.Opt.Extracted

/-- A started block's number names a row of the state it starts from. -/
theorem block_start_number {state : FnLift} {block : Usize} {start : FnLift × Usize}
    (started : LiftLiteral.BlockStarts state block start) :
    ∃ number : U32, state.ssa_of.val[block.val]? = some number ∧ number.val < state.blocks.val.length := by
  obtain ⟨cleared, _, setup⟩ := started
  change Std.bind (alloc.vec.Vec.index _ state.ssa_of block) _ = _ at setup
  obtain ⟨number, numbered, setup⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp setup
  simp only [lift, bind_ok] at setup
  obtain ⟨row, atRow, _⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp setup
  obtain ⟨inside, _⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ atRow
  obtain ⟨nIn, nEq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ numbered
  refine ⟨number, by rw [nEq]; exact List.getElem?_eq_getElem nIn, ?_⟩
  simpa only [BeamcProofs.Ssa.cast_usize] using inside

/-- A numbered block of the placement's function has an emitted row. -/
theorem FramePlacement.numbered_row {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {dest : Usize} {id : U32}
    (idAt : site.state.ssa_of.val[dest.val]? = some id) (named : id ≠ BeamcCore.Lift.ssa.program.NONE) :
    ∃ destination, site.lifted.emitted.blocks.val[id.val]? = some destination := by
  have frame := site.lifted.emitsIn_frame site.emission
  have scheduled := (LiftEmissionGrowth.function_steps_grow site.lifted.schedule).2.2.length_le
  dsimp only at scheduled
  have rows := site.lifted.rows
  have none32 : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
  obtain ⟨range, _⟩ := site.lifted.startNumbers (by omega)
  have startAt : site.lifted.start.ssa_of.val[dest.val]? = some id := by rw [← frame.2.1]; exact idAt
  have below := range id (List.mem_of_getElem? startAt) named
  exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

/-- **An edge's arity, at any reachable row.** A reachable emitted row's terminator edge to a
reached row passes as many arguments as its target row has parameters: the compacted row's
terminator (the remapped one) translated, and translation checks each edge's arity against the
compacted target, which keeps the emitted parameters. -/
theorem FramePlacement.row_edge_arity {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    {origin : Nat} {source : ssa.SsaBlock}
    (originAt : site.lifted.emitted.blocks.val[origin]? = some source)
    (originReached : LiftReachability.Reachable site.lifted.emitted.blocks origin)
    {k : Nat} {id : U32} {args : alloc.vec.Vec ssa.ValId}
    (edgeAt : (termEdges source.term)[k]? = some (id, args))
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks id.val)
    {destination : ssa.SsaBlock} (destRow : site.lifted.emitted.blocks.val[id.val]? = some destination) :
    destination.params.val.length = args.val.length := by
  have fits := site.lifted.rows
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, row, _, _, finalTerm, _⟩ :=
    retained _ _ originAt originReached
  obtain ⟨entry, tail, _, translated, _, _⟩ :=
    LiftSsaExt.linked_rows_at projected site.lifted.installed located dense.val final row
  rw [finalTerm] at translated
  obtain ⟨new, newAt, movedEdge⟩ := (remap_term_edges remapped.2.2.2).2 k (id, args) edgeAt
  obtain ⟨target, targetAt, arity⟩ := termBlock_edges translated _ (List.mem_of_getElem? movedEdge)
  obtain ⟨dest, _, finalDest, _, destId, _, _, finalDestRow, _, params, _, _⟩ :=
    retained id.val destination destRow reached
  rw [BeamcProofs.Ssa.deref_val, destId] at newAt
  obtain rfl := Option.some.inj newAt
  simp only at targetAt arity
  rw [finalDestRow] at targetAt
  obtain rfl := Option.some.inj targetAt
  rw [← params]
  exact arity

/-- **An edge's arity.** A placed row's terminator edge passes as many arguments as its target row
has parameters (`row_edge_arity` at the placed row). -/
theorem FramePlacement.term_edge_arity {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {program : LiftSsaExt.Program} {external : Exports}
    (projected : LiftSsaExt.program core external funIndex = some program)
    (located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base)
    {k : Nat} {id : U32} {args : alloc.vec.Vec ssa.ValId}
    (edgeAt : (termEdges site.original.term)[k]? = some (id, args))
    {destination : ssa.SsaBlock} (destRow : site.lifted.emitted.blocks.val[id.val]? = some destination) :
    destination.params.val.length = args.val.length :=
  site.row_edge_arity projected located site.originalAt site.reachable edgeAt (site.term_edge_reached edgeAt)
    destRow

/-- **The compacted landing of an edge target.** -/
theorem FramePlacement.target_landing {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) {id : U32} {destination : ssa.SsaBlock}
    (destRow : site.lifted.emitted.blocks.val[id.val]? = some destination)
    (destReached : LiftReachability.Reachable site.lifted.emitted.blocks id.val) :
    ∃ (dense : U32) (final moved : ssa.SsaBlock) (header : Bool),
      dense.val = LiftNumbering.reachableRank site.visited.val id.val ∧
      site.fn.blocks.val[dense.val]? = some final ∧ final.params = destination.params ∧
      final.instrs.val = LiftCompaction.headerInstructions header moved.instrs.val ∧
      moved.instrs.val.length = destination.instrs.val.length := by
  have fits := site.lifted.rows
  obtain ⟨visited, ids, _, width, _, _, reachable, _, retained⟩ :=
    LiftLayout.compacted_retained_block fits site.lifted.compaction
  obtain ⟨dense, moved, final, header, _, rank, remapped, finalRow, _, params, _, instrs⟩ :=
    retained id.val destination destRow destReached
  have destInside := (List.getElem?_eq_some_iff.mp destRow).1
  refine ⟨dense, final, moved, header, ?_, finalRow, params, instrs, (LiftLiteral.edge_remap_rows remapped.2.2.1).1⟩
  rw [rank]
  apply reachable_rank_congr (by rw [width]; omega) (by rw [site.visitedWidth]; omega)
  intro i
  exact (reachable i).trans (site.visitedRows i).symm

/-- **A placement read from another register file.** A placement stays one when the target's
registers change only outside the slots of the values the lifter has allocated. -/
def FramePlacement.withRegs {core : ssa.SsaProgram} [ProgOf core] {s t : Frame}
    (site : FramePlacement core s t) (regs : RegFile)
    (kept : ∀ id : ssa.ValId, id.val < site.state.val_types.val.length →
      regs (CoreToFullSsa.slot site.entry.params.val id) = t.regs (CoreToFullSsa.slot site.entry.params.val id)) :
    FramePlacement core s { t with regs := regs } :=
  { site with
    targetPc := site.targetPc
    registers := by
      have bound := site.lifted.emitsIn_bindings site.emission
      have agree := site.registers
      refine ⟨fun i lt id found => ?_, fun i lt id found => ?_, agree.x_defined, agree.y_defined,
        fun i lt id found => ?_, agree.f_defined⟩
      · rw [agree.1 i lt id found]; exact (kept id (bound _ id found)).symm
      · rw [agree.2 i lt id found]; exact (kept id (bound _ id found)).symm
      · rw [agree.f_agree i lt id found]; exact (kept id (bound _ id found)).symm
    handlers := site.handlers }

end BeamcProofs.Sim.BeamToSsa.LiftMixed

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std Result
open BeamcCore.Opt
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Opt.Extracted

private theorem cast_usize_lt {w : U64} (h : w.val < 2 ^ 32) : (UScalar.cast .Usize w).val = w.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  rcases System.Platform.numBits_eq with bits | bits <;>
    simp only [UScalarTy.Usize_numBits_eq, bits] <;> omega

/-- **A label block's source PC.** The block a label names starts at that label's instruction `p`;
the reference decoder resolves the label to `p` (the decoded module passed `check_labels`: labels are
unique, and every `label` has exactly one operand), and `p` is one PC wide. -/
theorem label_pc {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    {lab : U32} {dest : Usize} (named : LiftHandlerAnalysis.LabelBlock site.state lab dest)
    (width : site.state.bstart.val.length ≤ U32.max) :
    ∃ (p : Usize) (ins : beamc_core.beam.BeamInstr) (pc : Nat), site.state.bstart.val[dest.val]? = some p ∧
      site.lifted.input.m.code.val[p.val]? = some ins ∧ ins.opcode = 1#u16 ∧
      site.context.offsets[p.val]? = some pc ∧ site.context.offsets[p.val + 1]? = some (pc + 1) ∧
      site.context.pc lab.val = some pc := by
  obtain ⟨p, ins, ba, v, startAt, code, op, arg, uv, cast⟩ := site.label_start named width
  have member := placement_module_mem setting site
  obtain ⟨bytes, d, decodedRun, hd⟩ := real.decoded _ member
  obtain ⟨dv, labelsOk, operands⟩ := Frontend.decode_module_operands decodedRun
  obtain ⟨unsignedAll, uniqueAll⟩ := Frontend.check_labels_defs labelsOk
  have codeEq : site.lifted.input.m.code = d.code := by rw [hd]; rfl
  have codeD : d.code.val[p.val]? = some ins := by rw [← codeEq]; exact code
  obtain ⟨w, argW, wSmall⟩ := unsignedAll _ _ codeD op
  rw [arg] at argW
  obtain rfl := Option.some.inj argW
  have vw : v = w := by
    simp only [BeamcCore.Lift.ssa.lift.uval] at uv
    exact (Result.ok_injective uv).symm
  subst vw
  have small : v.val < 2 ^ 32 := by scalar_tac
  have labEq : v.val = lab.val := by rw [← cast, cast_usize_lt small]
  have arityAll : ∀ i ∈ d.code.val, ∃ oi, beamc_core.beam.opcodes.op_info (UScalar.cast .U32 i.opcode) =
      ok (some oi) ∧ i.args.val.length = oi.arity.val :=
    fun i mem => Frontend.check_instr_operands_arity (operands i mem)
  obtain ⟨index, targetAt, _⟩ :=
    Frontend.labelDefined_target arityAll ⟨ins, List.mem_of_getElem? codeD, op, v, arg, labEq⟩
  obtain ⟨ins', insAt', labelAt'⟩ := Frontend.target_is_label targetAt
  obtain ⟨u, op', args', uLab⟩ :
      ∃ u : U64, ins'.opcode.val = 1 ∧ ins'.args.val = [.Unsigned u] ∧ u.val = lab.val := by
    unfold Frontend.labelAt at labelAt'
    split at labelAt'
    · rename_i u h1 h2
      exact ⟨u, h1, h2, Option.some.inj labelAt'⟩
    · cases labelAt'
  have opL : ins'.opcode = beamc_core.beam.opcodes.OP_LABEL := by
    apply UScalar.eq_of_val_eq
    rw [op']
    unfold beamc_core.beam.opcodes.OP_LABEL
    rfl
  have uv' : u = v := UScalar.eq_of_val_eq (by omega)
  subst uv'
  have same : index = p.val := uniqueAll index p.val ins' ins u insAt' opL (by simp [args']) codeD op arg
  subst same
  obtain ⟨i, modAt, ctxRun⟩ := site.contextOrigin _ setting.prog
  have offsets := moduleContext_offsets ctxRun
  have inside : p.val < site.lifted.input.m.code.val.length := (List.getElem?_eq_some_iff.mp code).1
  obtain ⟨pc, pcAt⟩ : ∃ pc, site.context.offsets[p.val]? = some pc := by
    rw [offsets]
    simp only [Frontend.instructionOffsets, List.getElem?_toArray]
    exact ⟨_, List.getElem?_eq_getElem (by simp [List.length_scanl]; omega)⟩
  have opv : ins.opcode.val = 1 := by rw [op]; with_unfolding_all rfl
  refine ⟨p, ins, pc, startAt, code, UScalar.eq_of_val_eq (by rw [opv]; rfl), pcAt, ?_, ?_⟩
  · rw [offsets] at pcAt ⊢
    exact LiftMixed.label_offsets code op pcAt
  · change (Frontend.target site.context.module lab.val).bind (fun index : Nat => site.context.offsets[index]?) =
      some pc
    have tEq : Frontend.target site.context.module lab.val = some p.val := by
      rw [site.sameModule]
      simp only [Frontend.target, Frontend.labels, codeEq] at targetAt ⊢
      exact targetAt
    rw [tEq]
    exact pcAt

/-- **The entry stack at an analysed effect edge's label.** At a placed site strictly inside its
block (an opcode that sets no handler; BIF opcodes included) whose analysed effect (`eff`, after
pruning) lists `destLabel`, the handler analysis recorded the site's stack at the label's block. -/
theorem effect_edge_stack_final {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) (width : site.state.bstart.val.length ≤ U32.max)
    {st0 : LiftHandlerAnalysis.Stack} (entered : LiftHandlerAnalysis.Recorded site.state site.block.val st0)
    {stop : Usize} (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val < stop.val)
    {siteIns : beamc_core.beam.BeamInstr}
    (siteRead : site.lifted.input.m.code.val[site.bytecode.val]? = some siteIns)
    (siteOther : LiftEffectFields.handlerOpcode siteIns.opcode = false)
    {destLabel : U32} {dest : Usize}
    (listedFinal : ∀ e' : BeamcCore.Lift.ssa.lift.Eff,
      BeamcCore.Lift.ssa.lift.FnLift.eff site.state site.bytecode = ok e' → destLabel ∈ e'.edges.val)
    (named : LiftHandlerAnalysis.LabelBlock site.state destLabel dest) :
    site.lifted.start.entry_state.val[dest.val]? = some (some site.state.hstack) := by
  obtain ⟨fin, layout, sourceLabel, analysed, same, rows, recorded, finStart, finStop, labelPlain, continues⟩ :=
    LiftEdgeProduction.site_analysis site width entered sourceStop inside.le
  have entries : site.state.entry_state = fin.entry_state := congrArg (fun x => x.2.2.2.2.2.1) same
  have starts : site.state.bstart = fin.bstart := congrArg (fun x => x.2.2.1) same
  have effSame : BeamcCore.Lift.ssa.lift.FnLift.eff fin site.bytecode =
      BeamcCore.Lift.ssa.lift.FnLift.eff site.state site.bytecode := by
    have start : site.state.fi.start = fin.fi.start := congrArg (fun x => x.1) same
    have effs : site.state.effs = fin.effs := congrArg (fun x => x.2.1) same
    unfold BeamcCore.Lift.ssa.lift.FnLift.eff
    rw [start, effs]
  have siteEdge : ∀ e', BeamcCore.Lift.ssa.lift.FnLift.eff fin site.bytecode = ok e' →
      LiftEffectFields.fieldsOf e' = LiftEffectFields.defaultFields ∧ ∃ k : Nat, e'.edges.val[k]? = some destLabel := by
    intro e' read'
    obtain ⟨e0, run0, _, push0, pop0, trim0, _, _, _⟩ := rows site.bytecode e' read'
    have siteIndexed := LiftRegisters.indexed_of_getElem? _ _ _ siteRead
    have defaults := LiftEffectFields.Worker.effect_of layout site.lifted.input site.bytecode
      siteIndexed siteOther _ run0
    simp only [LiftEffectFields.resultFields, LiftEffectFields.fieldsOf, LiftEffectFields.defaultFields] at defaults
    refine ⟨?_, ?_⟩
    · unfold LiftEffectFields.fieldsOf LiftEffectFields.defaultFields
      rw [push0, pop0, trim0]
      exact defaults
    · exact List.mem_iff_getElem?.mp (listedFinal e' (effSame.symm.trans read'))
  have open' : site.state.cur ≠ none := by rw [site.active]; exact Option.some_ne_none _
  obtain ⟨_, _, _, _, _, sitePath, _, _, _, siteStarted, siteWalked, _, _⟩ := _root_.id site.emission
  have siteEntries : site.state.entry_state = site.lifted.start.entry_state :=
    (LiftEmissionEffects.emission_frame siteWalked).entries.trans
      ((LiftEmissionEffects.block_start_frame siteStarted).entries.trans
        (LiftEmissionEffects.function_emission_frame sitePath).entries)
  have siteStarts : site.state.bstart = site.lifted.start.bstart :=
    (LiftEmissionEffects.emission_frame siteWalked).starts.trans
      ((LiftEmissionEffects.block_start_frame siteStarted).starts.trans
        (LiftEmissionEffects.function_emission_frame sitePath).starts)
  exact LiftHandlerEntry.entry_stack_of_edge site.lifted site.emission open' analysed
    ((LiftEdgeProduction.handlers_tables same).symm.trans (site.lifted.emitsIn_handler_effects site.emission))
    (siteEntries.symm.trans entries) (siteStarts.symm.trans starts) recorded finStart finStop labelPlain continues
    inside siteEdge (LiftEdgeProduction.label_tables same named)

/-- A non-BIF site whose effect lists `destLabel` keeps it in its analysed effect: pruning only drops
the fail edge of a BIF proved total. -/
theorem listed_final_of_listed {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) (width : site.state.bstart.val.length ≤ U32.max)
    {st0 : LiftHandlerAnalysis.Stack} (entered : LiftHandlerAnalysis.Recorded site.state site.block.val st0)
    {stop : Usize} (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val < stop.val)
    {siteIns : beamc_core.beam.BeamInstr}
    (siteRead : site.lifted.input.m.code.val[site.bytecode.val]? = some siteIns)
    (siteBif : LiftBifFields.bifOpcode siteIns.opcode = false)
    {destLabel : U32}
    (listed : ∀ (st : BeamcCore.Lift.ssa.lift.FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      BeamcCore.Lift.ssa.lift.FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) →
        destLabel ∈ e0.edges.val) :
    ∀ e' : BeamcCore.Lift.ssa.lift.Eff,
      BeamcCore.Lift.ssa.lift.FnLift.eff site.state site.bytecode = ok e' → destLabel ∈ e'.edges.val := by
  obtain ⟨fin, layout, _, _, same, rows, _⟩ := LiftEdgeProduction.site_analysis site width entered sourceStop inside.le
  have effSame : BeamcCore.Lift.ssa.lift.FnLift.eff fin site.bytecode =
      BeamcCore.Lift.ssa.lift.FnLift.eff site.state site.bytecode := by
    have start : site.state.fi.start = fin.fi.start := congrArg (fun x => x.1) same
    have effs : site.state.effs = fin.effs := congrArg (fun x => x.2.1) same
    unfold BeamcCore.Lift.ssa.lift.FnLift.eff
    rw [start, effs]
  intro e' read'
  obtain ⟨e0, run0, _, _, _, _, kept, bifType, good⟩ := rows site.bytecode e' (effSame.trans read')
  have siteIndexed := LiftRegisters.indexed_of_getElem? _ _ _ siteRead
  have bifFields := LiftBifFields.Worker.effect_of layout site.lifted.input site.bytecode siteIndexed siteBif _ run0
  simp only [LiftBifFields.resultFields, LiftBifFields.fieldsOf, LiftBifFields.defaultFields,
    Prod.mk.injEq] at bifFields
  rw [kept (good (bifType.trans bifFields.1))]
  exact listed layout e0 run0

/-- **The entry stack at an effect edge's label.** At a placed site strictly inside its block (an
opcode that sets no handler and is not a BIF) whose effect lists `destLabel`, the handler analysis
recorded the site's stack at the label's block (`effect_edge_stack_final`). -/
theorem effect_edge_stack {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) (width : site.state.bstart.val.length ≤ U32.max)
    {st0 : LiftHandlerAnalysis.Stack} (entered : LiftHandlerAnalysis.Recorded site.state site.block.val st0)
    {stop : Usize} (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val < stop.val)
    {siteIns : beamc_core.beam.BeamInstr}
    (siteRead : site.lifted.input.m.code.val[site.bytecode.val]? = some siteIns)
    (siteOther : LiftEffectFields.handlerOpcode siteIns.opcode = false)
    (siteBif : LiftBifFields.bifOpcode siteIns.opcode = false)
    {destLabel : U32} {dest : Usize}
    (listed : ∀ (st : BeamcCore.Lift.ssa.lift.FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      BeamcCore.Lift.ssa.lift.FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) →
        destLabel ∈ e0.edges.val)
    (named : LiftHandlerAnalysis.LabelBlock site.state destLabel dest) :
    site.lifted.start.entry_state.val[dest.val]? = some (some site.state.hstack) :=
  effect_edge_stack_final site width entered sourceStop inside siteRead siteOther
    (listed_final_of_listed site width entered sourceStop inside siteRead siteBif listed) named

/-- **The entry stack at the fall-through block.** A placement on its block end: the handler analysis
recorded the site's stack at the next block. -/
theorem fallthrough_stack {core : ssa.SsaProgram} [LiftMixed.ProgOf core] {s t : Frame}
    (site : LiftMixed.FramePlacement core s t) (width : site.state.bstart.val.length ≤ U32.max)
    {st0 : LiftHandlerAnalysis.Stack} (entered : LiftHandlerAnalysis.Recorded site.state site.block.val st0)
    {stop : Usize} (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (atEnd : site.bytecode.val = stop.val) (room : site.block.val + 1 < site.state.bstart.val.length) :
    site.lifted.start.entry_state.val[site.block.val + 1]? = some (some site.state.hstack) := by
  obtain ⟨fin, layout, sourceLabel, analysed, same, rows, recorded, finStart, finStop, labelPlain, continues⟩ :=
    LiftEdgeProduction.site_analysis site width entered sourceStop atEnd.le
  have atSite := LiftEdgeProduction.site_tables site.lifted site.emission
  have startSame : LiftMixed.analysisTables site.lifted.start = LiftMixed.analysisTables fin := atSite.symm.trans same
  have open' : site.state.cur ≠ none := by rw [site.active]; exact Option.some_ne_none _
  have starts : site.state.bstart = fin.bstart := congrArg (fun x => x.2.2.1) same
  exact LiftHandlerEntry.entry_stack_of_fallthrough site.lifted site.emission open' analysed
    (LiftEdgeProduction.handlers_tables startSame).symm (congrArg (fun x => x.2.2.2.2.2.1) startSame)
    (congrArg (fun x => x.2.2.1) startSame) recorded finStart finStop labelPlain continues atEnd
    (by rw [← starts]; exact room)

/-- **The shared landing core, from any reached edge** (no `effect_of`): an edge, from any row, to a numbered
block whose start is a `label` instruction at source PC `pc`, with the site's stack recorded at the
block. The effect-edge (`edge_label_landing`) and fall-through (`fallthroughSiteF0`) wrappers supply
the label and the stack. -/
theorem edge_label_reached_with
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    {dest index : Usize} {id : U32} {arguments : alloc.vec.Vec ssa.ValId}
    (numbered : site.state.ssa_of.val[dest.val]? = some id) (present : id ≠ BeamcCore.Lift.ssa.program.NONE)
    {state : BeamcCore.Lift.ssa.lift.FnLift} {sRegs tRegs : RegFile}
    (current : LiftFrame.RegistersAgree state site.entry.params.val sRegs tRegs)
    (sized : LiftFrame.RegistersSized state)
    (stateRows : state.param_regs = site.lifted.start.param_regs) (stateLay : state.lay = site.lifted.start.lay)
    (edge : BeamcCore.Lift.ssa.lift.FnLift.edge_args state site.lifted.input dest none index =
      ok (.Ok arguments))
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks id.val)
    (arity : ∀ destination : ssa.SsaBlock, site.lifted.emitted.blocks.val[id.val]? = some destination →
      destination.params.val.length = arguments.val.length)
    (stackAt : site.lifted.start.entry_state.val[dest.val]? = some (some site.state.hstack))
    {p : Usize} {ins : beamc_core.beam.BeamInstr} {pc : Nat}
    (labelStart : site.state.bstart.val[dest.val]? = some p)
    (labelCode : site.lifted.input.m.code.val[p.val]? = some ins) (labelOp : ins.opcode = 1#u16)
    (pcAt : site.context.offsets[p.val]? = some pc) (nextAt : site.context.offsets[p.val + 1]? = some (pc + 1)) :
    ∃ (destination final : ssa.SsaBlock) (dense : U32) (writes : List (Nat × FullVal)),
      site.lifted.emitted.blocks.val[id.val]? = some destination ∧
      LiftReachability.Reachable site.lifted.emitted.blocks id.val ∧
      dense.val = LiftNumbering.reachableRank site.visited.val id.val ∧
      site.fn.blocks.val[dense.val]? = some final ∧ final.params = destination.params ∧
      destination.params.val.length = arguments.val.length ∧
      ((destination.params.val.zip arguments.val).map fun (d, a) =>
        (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a)).mapM
        (fun (slot, value) => (value.read tRegs).map (slot, ·)) = some writes ∧
      (∀ frame : Frame, frame.point = ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ →
        LiftMixed.LandingPrefixAt lifted frame
          { frame with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
            (final.instrs.val.length - destination.instrs.val.length)⟩ }
          (final.instrs.val.length - destination.instrs.val.length)) ∧
      LiftMixed.PendingBlockLabel core { s with point := ⟨s.point.modAtom, pc⟩, regs := sRegs }
        { t with
          point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
            (final.instrs.val.length - destination.instrs.val.length)⟩
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) tRegs } := by
  obtain ⟨destination, destRow⟩ := site.numbered_row numbered present
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base :=
    LiftSsaExt.module_function_at_of_callee unique site.linked
  have arity := arity destination destRow
  have room : dest.val < site.state.bstart.val.length := (List.getElem?_eq_some_iff.mp labelStart).1
  obtain ⟨destState, label, bytecode, before, destEmission, indexEq, labelAt, startsEq, numberedD, fresh, empty,
    destSized, beforeParams⟩ := site.next_block_start room numbered present destRow
  have labelEq : label = p := by
    rw [startsEq] at labelAt
    exact Option.some.inj (labelAt.symm.trans labelStart)
  subst labelEq
  obtain ⟨dense, final, moved, header, rankEq, finalRow, finalParams, finalInstrs, movedLen⟩ :=
    site.target_landing destRow reached
  have distinctParams : before.params.val.Nodup := by
    rw [beforeParams]
    refine entryLift_paramsDistinct site.lifted ?_ id.val destination destRow
    have := site.lifted.fits.1
    simp [U32.max, U32.numBits]
    omega
  have reads := LiftMixed.edge_args_read_row site.lifted current sized edge
  obtain ⟨writes, readOk⟩ := mapM_read_some (t := { t with regs := tRegs }) site.entry.params.val
    destination.params.val arguments.val reads
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, walked, _, _⟩ := _root_.id destEmission
  have entries : destState.entry_state = site.lifted.start.entry_state :=
    (LiftEmissionEffects.emission_frame walked).entries.trans
      ((LiftEmissionEffects.block_start_frame started).entries.trans
        (LiftEmissionEffects.function_emission_frame path).entries)
  have entryStack : destState.entry_state.val[dest.val]? = some (some site.state.hstack) := by
    rw [entries]; exact stackAt
  let tLanding : Frame :=
    { t with
      point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
        (final.instrs.val.length - destination.instrs.val.length)⟩
      regs := writes.foldl (fun rs (slot, value) => rs.write slot value) tRegs }
  have pending : LiftMixed.PendingBlockLabel core { s with point := ⟨s.point.modAtom, pc⟩, regs := sRegs } tLanding :=
    LiftMixed.FramePlacement.edge_label_with site (sLabel := { s with point := ⟨s.point.modAtom, pc⟩, regs := sRegs })
      (tLanding := tLanding) site.lifted.rows current stateRows stateLay edge destEmission labelAt indexEq numberedD fresh empty destRow
      reached entryStack destSized distinctParams
      (by rw [beforeParams]; exact arity) (by rw [beforeParams]; exact readOk) pcAt nextAt labelCode labelOp rfl rfl
      (by
        intro dense' final' rank' finalAt'
        change dense'.val = LiftNumbering.reachableRank site.visited.val id.val at rank'
        change site.fn.blocks.val[dense'.val]? = some final' at finalAt'
        have denseEq : dense' = dense := UScalar.eq_of_val_eq (by rw [rank', rankEq])
        subst denseEq
        rw [finalRow] at finalAt'
        obtain rfl := Option.some.inj finalAt'
        rfl)
      rfl rfl
  exact ⟨destination, final, dense, writes, destRow, reached, rankEq, finalRow, finalParams, arity,
    readOk, fun frame at_ => LiftMixed.header_landing setting.links site.lifted.installed located finalRow
      finalInstrs movedLen frame at_, pending⟩

/-- **The shared landing core, from any reached edge** (no `effect_of`): an edge, from any row, to a numbered
block whose start is a `label` instruction at source PC `pc`, with the site's stack recorded at the
block. The effect-edge (`edge_label_landing`) and fall-through (`fallthroughSiteF0`) wrappers supply
the label and the stack. -/
theorem edge_label_reached_core (argsRead : EdgeArgsRead)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    {dest index : Usize} {id : U32} {arguments : alloc.vec.Vec ssa.ValId}
    (numbered : site.state.ssa_of.val[dest.val]? = some id) (present : id ≠ BeamcCore.Lift.ssa.program.NONE)
    (edge : BeamcCore.Lift.ssa.lift.FnLift.edge_args site.state site.lifted.input dest none index =
      ok (.Ok arguments))
    (reached : LiftReachability.Reachable site.lifted.emitted.blocks id.val)
    (arity : ∀ destination : ssa.SsaBlock, site.lifted.emitted.blocks.val[id.val]? = some destination →
      destination.params.val.length = arguments.val.length)
    (stackAt : site.lifted.start.entry_state.val[dest.val]? = some (some site.state.hstack))
    {p : Usize} {ins : beamc_core.beam.BeamInstr} {pc : Nat}
    (labelStart : site.state.bstart.val[dest.val]? = some p)
    (labelCode : site.lifted.input.m.code.val[p.val]? = some ins) (labelOp : ins.opcode = 1#u16)
    (pcAt : site.context.offsets[p.val]? = some pc) (nextAt : site.context.offsets[p.val + 1]? = some (pc + 1))
    (regs : RegFile)
    (kept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      regs (CoreToFullSsa.slot site.entry.params.val a) = t.regs (CoreToFullSsa.slot site.entry.params.val a)) :
    ∃ (destination final : ssa.SsaBlock) (dense : U32) (writes : List (Nat × FullVal)),
      site.lifted.emitted.blocks.val[id.val]? = some destination ∧
      LiftReachability.Reachable site.lifted.emitted.blocks id.val ∧
      dense.val = LiftNumbering.reachableRank site.visited.val id.val ∧
      site.fn.blocks.val[dense.val]? = some final ∧ final.params = destination.params ∧
      destination.params.val.length = arguments.val.length ∧
      ((destination.params.val.zip arguments.val).map fun (d, a) =>
        (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a)).mapM
        (fun (slot, value) => (value.read regs).map (slot, ·)) = some writes ∧
      (∀ frame : Frame, frame.point = ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ →
        LiftMixed.LandingPrefixAt lifted frame
          { frame with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
            (final.instrs.val.length - destination.instrs.val.length)⟩ }
          (final.instrs.val.length - destination.instrs.val.length)) ∧
      LiftMixed.PendingBlockLabel core { s with point := ⟨s.point.modAtom, pc⟩ }
        { t with
          point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
            (final.instrs.val.length - destination.instrs.val.length)⟩
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) regs } := by
  have frame := site.lifted.emitsIn_frame site.emission
  let site' := site.withRegs regs kept
  exact edge_label_reached_with setting site' numbered present site'.registers site.registerWidth frame.1 frame.2.2
    edge reached arity stackAt labelStart labelCode labelOp pcAt nextAt

/-- **The shared landing core** (no `effect_of`, `edge_label_reached_core` at the placed row): an edge of the placed row's terminator to a numbered
block whose start is a `label` instruction at source PC `pc`, with the site's stack recorded at the
block. The effect-edge (`edge_label_landing`) and fall-through (`fallthroughSiteF0`) wrappers supply
the label and the stack. -/
theorem edge_label_core (argsRead : EdgeArgsRead)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded)
    {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    {dest index : Usize} {id : U32} {arguments : alloc.vec.Vec ssa.ValId}
    (numbered : site.state.ssa_of.val[dest.val]? = some id) (present : id ≠ BeamcCore.Lift.ssa.program.NONE)
    (edge : BeamcCore.Lift.ssa.lift.FnLift.edge_args site.state site.lifted.input dest none index =
      ok (.Ok arguments))
    {k : Nat} (edgeAt : (LiftMixed.termEdges site.original.term)[k]? = some (id, arguments))
    (stackAt : site.lifted.start.entry_state.val[dest.val]? = some (some site.state.hstack))
    {p : Usize} {ins : beamc_core.beam.BeamInstr} {pc : Nat}
    (labelStart : site.state.bstart.val[dest.val]? = some p)
    (labelCode : site.lifted.input.m.code.val[p.val]? = some ins) (labelOp : ins.opcode = 1#u16)
    (pcAt : site.context.offsets[p.val]? = some pc) (nextAt : site.context.offsets[p.val + 1]? = some (pc + 1))
    (regs : RegFile)
    (kept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      regs (CoreToFullSsa.slot site.entry.params.val a) = t.regs (CoreToFullSsa.slot site.entry.params.val a)) :
    ∃ (destination final : ssa.SsaBlock) (dense : U32) (writes : List (Nat × FullVal)),
      site.lifted.emitted.blocks.val[id.val]? = some destination ∧
      LiftReachability.Reachable site.lifted.emitted.blocks id.val ∧
      dense.val = LiftNumbering.reachableRank site.visited.val id.val ∧
      site.fn.blocks.val[dense.val]? = some final ∧ final.params = destination.params ∧
      destination.params.val.length = arguments.val.length ∧
      ((destination.params.val.zip arguments.val).map fun (d, a) =>
        (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a)).mapM
        (fun (slot, value) => (value.read regs).map (slot, ·)) = some writes ∧
      (∀ frame : Frame, frame.point = ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ →
        LiftMixed.LandingPrefixAt lifted frame
          { frame with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
            (final.instrs.val.length - destination.instrs.val.length)⟩ }
          (final.instrs.val.length - destination.instrs.val.length)) ∧
      LiftMixed.PendingBlockLabel core { s with point := ⟨s.point.modAtom, pc⟩ }
        { t with
          point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
            (final.instrs.val.length - destination.instrs.val.length)⟩
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) regs } := by
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base :=
    LiftSsaExt.module_function_at_of_callee unique site.linked
  exact edge_label_reached_core argsRead setting site numbered present edge (site.term_edge_reached edgeAt)
    (fun _ destRow => site.term_edge_arity setting.links located edgeAt destRow) stackAt labelStart labelCode
    labelOp pcAt nextAt regs kept

/-- **`EDGE-LABEL-LANDING`** (effect edges). A production edge from a placed live site (strictly inside
its block, an opcode that sets no handler and is not a BIF, whose effect lists the destination label)
to a label block lands at a `PendingBlockLabel` on the label's source PC. The edge is the `k`-th of
the placed row's terminator (`termEdges`: Jump, both Branch arms, Switch cases and default), to the
label block's SSA number with the production `edge_args`; it reads its arguments from any register
file `regs` that agrees with the target frame on the allocated values. Exported: the label's resolved
source PC, the destination row (reached), its compacted row at the dense rank, the arity, the edge's
writes, the compacted header as a landing path from any frame at the row's first PC, and the pending
label block at the landing. The fall-through edge is `fallthroughSiteF0`, over the same core. -/
theorem edge_label_landing (argsRead : EdgeArgsRead) (enteredAll : PlacementEntered)
    {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [LiftMixed.ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    (setting : Setting runtime core real lifted folded) (codeFits : F0CodeFits real)
    {s t : Frame} (site : LiftMixed.FramePlacement core s t)
    {stop : Usize} (sourceStop : site.state.bend.val[site.block.val]? = some stop)
    (inside : site.bytecode.val < stop.val)
    {siteIns : beamc_core.beam.BeamInstr}
    (siteRead : site.lifted.input.m.code.val[site.bytecode.val]? = some siteIns)
    (siteOther : LiftEffectFields.handlerOpcode siteIns.opcode = false)
    (siteBif : LiftBifFields.bifOpcode siteIns.opcode = false)
    {destLabel : U32} {dest index : Usize} {id : U32} {arguments : alloc.vec.Vec ssa.ValId}
    (named : LiftHandlerAnalysis.LabelBlock site.state destLabel dest)
    (numbered : site.state.ssa_of.val[dest.val]? = some id) (present : id ≠ BeamcCore.Lift.ssa.program.NONE)
    (edge : BeamcCore.Lift.ssa.lift.FnLift.edge_args site.state site.lifted.input dest none index =
      ok (.Ok arguments))
    (listed : ∀ (st : BeamcCore.Lift.ssa.lift.FnLift) (e0 : BeamcCore.Lift.ssa.lift.Eff),
      BeamcCore.Lift.ssa.lift.FnLift.effect_of st site.lifted.input site.bytecode = ok (.Ok e0) →
        destLabel ∈ e0.edges.val)
    {k : Nat} (edgeAt : (LiftMixed.termEdges site.original.term)[k]? = some (id, arguments))
    (regs : RegFile)
    (kept : ∀ a : ssa.ValId, a.val < site.state.val_types.val.length →
      regs (CoreToFullSsa.slot site.entry.params.val a) = t.regs (CoreToFullSsa.slot site.entry.params.val a)) :
    ∃ (pc : Nat) (destination final : ssa.SsaBlock) (dense : U32) (writes : List (Nat × FullVal)),
      site.context.pc destLabel.val = some pc ∧
      site.lifted.emitted.blocks.val[id.val]? = some destination ∧
      LiftReachability.Reachable site.lifted.emitted.blocks id.val ∧
      dense.val = LiftNumbering.reachableRank site.visited.val id.val ∧
      site.fn.blocks.val[dense.val]? = some final ∧ final.params = destination.params ∧
      destination.params.val.length = arguments.val.length ∧
      ((destination.params.val.zip arguments.val).map fun (d, a) =>
        (CoreToFullSsa.slot site.entry.params.val d, CoreToFullSsa.operand site.entry.params.val a)).mapM
        (fun (slot, value) => (value.read regs).map (slot, ·)) = some writes ∧
      (∀ frame : Frame, frame.point = ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ →
        LiftMixed.LandingPrefixAt lifted frame
          { frame with point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
            (final.instrs.val.length - destination.instrs.val.length)⟩ }
          (final.instrs.val.length - destination.instrs.val.length)) ∧
      LiftMixed.PendingBlockLabel core { s with point := ⟨s.point.modAtom, pc⟩ }
        { t with
          point := ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val +
            (final.instrs.val.length - destination.instrs.val.length)⟩
          regs := writes.foldl (fun rs (slot, value) => rs.write slot value) regs } := by
  have member := placement_module_mem setting site
  have width := site.bstart_width (codeFits _ member)
  obtain ⟨p, ins, pc, startAt, code, op, pcAt, nextAt, resolved⟩ := label_pc setting site named width
  obtain ⟨st0, entered⟩ := enteredAll core site
  have stackAt := effect_edge_stack site width entered sourceStop inside siteRead siteOther siteBif listed named
  obtain ⟨destination, final, dense, writes, rest⟩ := edge_label_core argsRead setting site numbered present edge
    edgeAt stackAt startAt code op pcAt nextAt regs kept
  exact ⟨pc, destination, final, dense, writes, resolved, rest⟩

/-- **`FALLTHROUGH-SITE-F0`** (the fall-through edge, over `edge_label_core`). A placement on its
block end runs the row's `Jump next edge_args` (`FramePlacement.stop_fetch_landing` for the fetched
jump), then lands at the next block's label, which is the site's own instruction. -/
theorem fallthroughSiteF0 (argsRead : EdgeArgsRead) (enteredAll : PlacementEntered) :
    FallthroughSiteF0 := by
  intro World runtime core _ real lifted folded s t ins stop setting allowed codeFits site code op stopAt atEnd
    fetched agree
  have rows := site.lifted.rows
  have rows32 : site.lifted.emitted.blocks.val.length < 2 ^ 32 := by
    have : ssa.verify.NONE.val < 2 ^ 32 := by with_unfolding_all decide
    omega
  have atEndU : site.bytecode = stop := UScalar.eq_of_val_eq atEnd
  obtain ⟨dest, id, arguments, destV, room, idAt, named, edge, shape⟩ :=
    site.stop_edge stopAt atEndU rows32
  obtain ⟨destination, destRow, destReached⟩ := site.jump_target_reached shape idAt named
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have located : CoreToFullSsa.ModuleFunctionAt core site.fn site.base :=
    LiftSsaExt.module_function_at_of_callee unique site.linked
  obtain ⟨dest', finalDest, moved, header, rankEq, finalDestRow, params, finalInstrs, movedLen, arity,
    targetAt⟩ := site.stop_fetch_landing setting.links located rows shape destRow destReached
  have roomBlock : site.block.val + 1 < site.state.bstart.val.length := by omega
  have moduleMem := placement_module_mem setting site
  have width := site.bstart_width (codeFits _ moduleMem)
  obtain ⟨st0, entered⟩ := enteredAll core site
  have stack := fallthrough_stack site width entered stopAt atEnd roomBlock
  have next := site.next_start stopAt roomBlock
  -- the source side: F0 offsets are the identity
  have codeF0 : ∀ ins ∈ site.lifted.input.m.code.val, LiftAdmit.Admitted ins := allowed _ moduleMem
  obtain ⟨i, modAt, ctxRun⟩ := site.contextOrigin _ setting.prog
  have offsets := moduleContext_offsets ctxRun
  have inside : site.bytecode.val < site.lifted.input.m.code.val.length :=
    (List.getElem?_eq_some_iff.mp code).1
  have pcEq : s.frame.point.pc = site.bytecode.val := by
    have pc := site.sourcePc
    rw [offsets, f0_offsets codeF0 (by omega)] at pc
    exact (Option.some.inj pc).symm
  have labelPc : site.context.offsets[stop.val]? = some s.frame.point.pc := by
    rw [← atEnd]; exact site.sourcePc
  have nextPc : site.context.offsets[stop.val + 1]? = some (s.frame.point.pc + 1) := by
    rw [offsets, f0_offsets codeF0 (by omega), pcEq, atEnd]
  have labelCode : site.lifted.input.m.code.val[stop.val]? = some ins := by rw [← atEnd]; exact code
  have labelOp : ins.opcode = 1#u16 := UScalar.eq_of_val_eq (by rw [op]; rfl)
  have edgeAt : (LiftMixed.termEdges site.original.term)[0]? = some (id, arguments) := by
    simp [shape, LiftMixed.termEdges]
  obtain ⟨destination', final, dense, writes, destRow', _, rankD, finalRow, _, _, readOk, path, pending⟩ :=
    edge_label_core argsRead setting site idAt named edge edgeAt (by rw [destV]; exact stack)
      (by rw [destV]; exact next) labelCode labelOp labelPc nextPc t.frame.regs (fun _ _ => rfl)
  obtain rfl := Option.some.inj (destRow'.symm.trans destRow)
  have denseEq : dense = dest' := UScalar.eq_of_val_eq (by rw [rankD, rankEq])
  subst denseEq
  obtain rfl := Option.some.inj (finalRow.symm.trans finalDestRow)
  obtain ⟨site', _⟩ := pending
  have startAt : (((t.withRegs (writes.foldl (fun rs (slot, value) => rs.write slot value) t.frame.regs)).atPc
      (CoreToFullSsa.blockPc site.fn site.base dense.val)).frame).point =
        ⟨site.fn.mod_atom.val, CoreToFullSsa.blockPc site.fn site.base dense.val⟩ := by
    simp only [State.atPc, State.withRegs]
    rw [site.targetPc]
  refine ⟨some ((final.instrs.val.length - destination'.instrs.val.length) + 1), .placed site
    (.jumpToLabel (count := final.instrs.val.length - destination'.instrs.val.length) fetched targetAt readOk ?_
      (Or.inl ⟨site'⟩))⟩
  convert path _ startAt using 2
  all_goals simp only [State.atPc, State.withRegs]

/-- **`PLACEMENT-ENTERED`.** A placement's block was entered by the handler analysis. The block was
started on the schedule (`emitsIn`), and the block start reads the block's row at its number, so the
number names a row and is not `NONE` (the emitted rows stay below `NONE`). `lift_all` numbers a block
only when the handler analysis recorded its entry stack (`LinkedLift.startEntered`, proved in
production from `LiftStartParams.schedule_entered`). This is the step that excludes blocks whose
`entry_state` is `none`: the schedule leaves their number `NONE`, the emission loop skips them
(`FunctionEmissionSteps.skip`), and `initializeBlock`'s empty-stack fallback is never reached for a
placement's block. -/
theorem placementEntered : PlacementEntered := by
  intro core _ s t site
  obtain ⟨_, blockIn, _, start, _, path, _, _, _, started, walked, _, _⟩ := _root_.id site.emission
  obtain ⟨number, numberAt, numberRow⟩ := LiftMixed.block_start_number started
  have startRows := (LiftEmissionGrowth.block_start_fields started).2.2.1
  have walkRows := (LiftEmissionGrowth.emission_steps_grow walked).rows.length_le
  have retained := (site.lifted.emitsIn_retained site.emission).length_le
  have rows := site.lifted.rows
  have noneVal : ssa.verify.NONE.val = BeamcCore.Lift.ssa.program.NONE.val := by
    with_unfolding_all decide
  have present : number ≠ BeamcCore.Lift.ssa.program.NONE := by
    intro same
    rw [startRows] at walkRows
    simp only at walkRows
    have : number.val < ssa.verify.NONE.val := by omega
    rw [same, noneVal] at this
    omega
  have pathFrame := LiftEmissionEffects.function_emission_frame path
  have startAt : site.lifted.start.ssa_of.val[site.block.val]? = some number := by
    rw [← pathFrame.numbers]; exact numberAt
  obtain ⟨st, stAt⟩ := LiftMixed.enteredRows_spec site.lifted.startEntered startAt present
  have siteEntries : site.state.entry_state = site.lifted.start.entry_state :=
    (LiftEmissionEffects.emission_frame walked).entries.trans
      ((LiftEmissionEffects.block_start_frame started).entries.trans pathFrame.entries)
  exact ⟨st, by unfold LiftHandlerAnalysis.Recorded; rw [siteEntries]; exact stAt⟩

end BeamcProofs.Top.LiftHopGeneric
