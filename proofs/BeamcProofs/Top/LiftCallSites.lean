import BeamcProofs.Top.LiftAdmitPlacedFun
import BeamcProofs.Top.LiftFrameFamily
import BeamcProofs.Top.LiftMakeFunPlaced
import BeamcProofs.Top.LiftRecordFamilySites
import BeamcProofs.Top.LiftLocalCallSite
import BeamcProofs.Top.LiftHandlerLanding

/-! # The calls, by opcode (G4 and G5 `call`): `return`, `make_fun3` and the local calls

A placed instruction of the family `call` need not be its own source image: the closures are renamed and a closure
call in tail position is folded. So the obligation of an opcode is stated for the image (`PlacedImage`).

* `return` (19): continues to its caller, or ends the run when there is none (`ret_sites`, `ret_stops`).
* `make_fun3` (171): any destination register, X or Y, plain or typed (`make_fun_sites`). It never ends a run.
* `call` (4), with or without an open handler (`call_sites`): the edge of a protected call row names a handler of the
  kind of the source's active one (`call_edge_op`).
* `call_last` (5) and `call_only` (6) (`call_last_sites`, `call_only_sites`). No local call ends a run.
-/

namespace BeamcProofs.Top.LiftCallSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftCleanEntry (CleanEntry TabledEntry placed_immediates placed_layout)
open BeamcProofs.Top.LiftFamilySites
open BeamcProofs.Top.LiftOpcodeStops
open BeamcProofs.Opt.Extracted.ProgramSimulation (Reachable)

set_option maxHeartbeats 2000000

/-! ## One opcode's obligation -/

/-- **A placed instruction whose bytecode has the opcode `op`**, given by the first piece `first` of its lowering and
that piece's source image `instruction`. -/
structure PlacedImage {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram)
    (entry s t : State World) (op : Nat) (instruction : LiftGuard.SourceInstruction) where
  setting : Setting runtime core real lifted folded
  shape : ProgramShape real.beam
  /-- The runtime's BIF table (TCB row `R-RT-BIFTABLE`). -/
  bifs : LiftVisibleExports.BifFirstExactN real.link real.link.names
  clean : CleanEntry entry
  exported : TabledEntry folded entry
  safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry
  reached : LiftCleanEntry.ReachableDrain (resumeStep (LiftGuard.sourceStep runtime folded)) entry s
  notStuck_field : LiftGuard.sourceStep runtime folded s ≠ .stuck
  agree : StatesAgree core lifted s t
  uncaught : s.frame.caught = none
  site : FramePlacement core s.frame t.frame
  stop : Usize
  stopAt : site.state.bend.val[site.block.val]? = some stop
  within : site.bytecode < stop
  ins : beam.BeamInstr
  found : site.lifted.input.m.code.val[site.bytecode.val]? = some ins
  opcode : ins.opcode.val = op
  first : FullBeam.Instr
  lowered : Frontend.lowerInstruction site.context s.frame.point.pc ins = some [first]
  image : SourceImage real s.frame.point (.reference first) instruction
  fetched : folded.fetch s.frame.point = some instruction

/-- Every continuing step of a placed instruction with this opcode is a continuing site. -/
def ImageSites (op : Nat) : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry s t s' : State World)
    (events : Trace) (instruction : LiftGuard.SourceInstruction),
    PlacedImage runtime core real lifted folded entry s t op instruction →
    LiftGuard.sourceStep runtime folded s = .next events s' →
    ∃ width, ContinuingSite runtime folded lifted core s t width

/-- A placed instruction with this opcode that has no continuing step is a stop site. -/
def ImageStops (op : Nat) : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : ssa.SsaProgram) [ProgOf core] (real : RealLift core)
    (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (entry s t : State World)
    (instruction : LiftGuard.SourceInstruction),
    PlacedImage runtime core real lifted folded entry s t op instruction →
    (∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') →
    LiftReverse.StopSite runtime lifted t (LiftGuard.sourceStep runtime folded s)

namespace PlacedImage

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World} {op : Nat}
  {instruction : LiftGuard.SourceInstruction}

/-- The lowering of the whole bytecode, as the placement facts state it. -/
theorem source (p : PlacedImage runtime core real lifted folded entry s t op instruction) :
    LiftGuard.lowerSource p.site.context s.frame.point.pc p.ins = some [.reference p.first] := by
  simp only [LiftGuard.lowerSource, p.lowered, List.map_cons, List.map_nil]

theorem next (p : PlacedImage runtime core real lifted folded entry s t op instruction) :
    p.site.context.offsets[p.site.bytecode.val + 1]? = some (s.frame.point.pc + 1) :=
  inBlock runtime core real lifted folded s t p.ins _ p.setting p.site p.found p.source

theorem below (p : PlacedImage runtime core real lifted folded entry s t op instruction) :
    ∀ arg ∈ p.ins.args.val, RegisterBelow p.site.state.lay arg :=
  registersBelow runtime core real lifted folded s t p.ins p.setting p.site p.stop p.stopAt p.within p.found

theorem linked (p : PlacedImage runtime core real lifted folded entry s t op instruction) :
    LiftReadPrefix.ImmediatesLinked core p.site.context p.site.lifted.input p.site.lifted.emitted :=
  placed_immediates p.setting p.site

theorem notStuck (p : PlacedImage runtime core real lifted folded entry s t op instruction) :
    LiftGuard.sourceStep runtime folded s ≠ .stuck :=
  p.notStuck_field

end PlacedImage

/-! ## `return` -/

section Return

variable {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core}
  {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}
  {instruction : LiftGuard.SourceInstruction}

/-- A placed `return` fetches `ret x0`, and the target's row returns the value the lifter bound to `x0`. -/
theorem ret_rows (p : PlacedImage runtime core real lifted folded entry s t 19 instruction) :
    folded.fetch s.frame.point = some (.reference (.ret (.reg 0))) ∧
      ∃ id, p.site.state.regs.val[0]? = some (some id) ∧ lifted.fetch t.frame.point =
        some (.reference (.control (.retMany [CoreToFullSsa.operand p.site.entry.params.val id]))) := by
  obtain ⟨_, same⟩ := lowered_return p.opcode p.lowered
  have image := p.image
  rw [(List.cons.inj same).1] at image
  obtain rfl := LiftF0Sites.image_ret image
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  exact ⟨p.fetched, LiftF0Sites.return_target p.site p.setting.links (uniqueIds core real) p.site.lifted.rows p.found
    (UScalar.eq_of_val_eq p.opcode) p.stopAt p.within dispatch⟩

end Return

/-- **`return`** (19) to a caller. -/
theorem ret_sites : ImageSites 19 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p moves
  obtain ⟨fetched, id, binding, targetAt⟩ := ret_rows p
  obtain ⟨value, sourceRead, caller⟩ := LiftF0Sites.return_read fetched moves
  have wide := layoutWide runtime core real lifted folded s.frame t.frame p.setting p.site
  exact ⟨some 1, .placed p.site (.returning binding (by omega) fetched targetAt sourceRead caller)⟩

/-- **`return`** (19) without a caller ends both runs with the same value. -/
theorem ret_stops : ImageStops 19 := by
  intro World runtime core _ real lifted folded entry s t instruction p noNext
  obtain ⟨fetched, id, binding, targetAt⟩ := ret_rows p
  have wide := layoutWide runtime core real lifted folded s.frame t.frame p.setting p.site
  have step := LiftGuard.source_fetch_reference runtime folded s fetched
  cases read : s.frame.regs 0 with
  | none =>
    refine (p.notStuck ?_).elim
    rw [step]
    simp [FullBeam.exec, FullBeam.Src.read, read]
  | some value =>
    cases stack : s.stack with
    | cons caller callers =>
      exfalso
      cases ran : LiftGuard.sourceStep runtime folded s with
      | next events s' => exact noNext events s' ran
      | stuck => exact p.notStuck ran
      | done events final =>
        rw [step] at ran
        simp [FullBeam.exec, FullBeam.Src.read, read, returnValue, returnValues, stack] at ran
        split at ran <;> simp_all
      | blocked events s' =>
        rw [step] at ran
        simp [FullBeam.exec, FullBeam.Src.read, read, returnValue, returnValues, stack] at ran
        split at ran <;> simp_all
    | nil =>
      have targetRead : (CoreToFullSsa.operand p.site.entry.params.val id).read t.frame.regs = some value :=
        (p.site.registers.1 0 (by omega) id binding).symm.trans read
      obtain ⟨ran, stopped⟩ := LiftReverse.StopSite.return_exit p.agree
        (LiftBranchTrace.Prefix.refl runtime lifted t) fetched (by simpa [FullBeam.Src.read] using read)
        targetAt targetRead stack
      rw [ran]
      exact stopped

/-! ## `make_fun3` -/

/-- The source image of a placed `make_fun3` is the closure of its FunT entry's own index, or a missing closure. -/
theorem make_fun_image {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {s t : Frame}
    (setting : Setting runtime core real lifted folded) (site : FramePlacement core s t)
    {index arity : Nat} {srcs : List FullBeam.Src} {d : Nat} {instruction : LiftGuard.SourceInstruction}
    (image : SourceImage real s.point
      (.reference (.exec (.makeFun (.local site.context.modAtom index arity)) srcs [d])) instruction) :
    instruction = .reference (.exec (.makeFun (.local site.context.modAtom index arity)) srcs [d]) ∨
      instruction = .missingClosure := by
  have namesAt := placement_module_names setting site
  rw [image]
  simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction, LiftSourceNames.canonicalPrimitive]
  cases found : (real.names site.context.modAtom).lookup index with
  | none => right; simp [found, LiftIndirect.foldInstruction]
  | some id =>
    left
    have same : id = index := by
      rw [namesAt] at found
      exact LiftF0Sites.lookup_diag (LiftF0Sites.closureNames_diag _ _) found
    subst same
    simp [found, LiftIndirect.foldInstruction]

/-- A placed `make_fun3` that is not stuck fetches the closure of its FunT entry. -/
theorem make_fun_rows {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}
    {instruction : LiftGuard.SourceInstruction}
    (p : PlacedImage runtime core real lifted folded entry s t 171 instruction) :
    ∃ (i : U64) (dst : beam.BeamArg) (items : alloc.vec.Vec beam.BeamArg) (f : beam.FunEntry)
      (srcs : List FullBeam.Src) (d : Nat),
      p.ins.args.val = [.Unsigned i, dst, .List items] ∧ p.site.context.module.funs.val[i.val]? = some f ∧
      items.val.mapM p.site.context.src = some srcs ∧ Frontend.register dst = some d ∧
      folded.fetch s.frame.point = some (.reference (.exec
        (.makeFun (.local p.site.context.modAtom f.index.val (f.arity.val - f.num_free.val))) srcs [d])) := by
  obtain ⟨i, dst, items, f, srcs, d, args, entryAt, -, sources, register, same⟩ :=
    LiftF0Sites.lowered_make_fun_parts p.opcode p.lowered
  have image := p.image
  rw [(List.cons.inj same).1] at image
  -- `p` is stated with `instruction`, so the two cases stay equations
  have fetched := p.fetched
  rcases make_fun_image p.setting p.site image with closure | missing
  · rw [closure] at fetched
    exact ⟨i, dst, items, f, srcs, d, args, entryAt, sources, register, fetched⟩
  · rw [missing] at fetched
    exact (p.notStuck (LiftGuard.source_fetch_missingClosure runtime folded s fetched)).elim

/-- **`make_fun3`** (171). -/
theorem make_fun_sites : ImageSites 171 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p moves
  obtain ⟨i, dst, items, f, srcs, d, args, entryAt, sources, register, fetched⟩ := make_fun_rows p
  obtain ⟨reg, named, rfl⟩ := LiftRecordFamilySites.dstReg_of_register register
  obtain ⟨names, small⟩ := LiftRecordFamilySites.dstReg_spec named
  have listBelow : RegisterBelow p.site.state.lay (.List items) := p.below _ (by simp [args])
  have dstBelow : RegisterBelow p.site.state.lay dst := p.below _ (by simp [args])
  obtain ⟨-, xNarrow, -⟩ := placed_layout p.setting p.shape.toPlainBytecode p.site
  refine ⟨none, .placed p.site ?_⟩
  refine LiftB0Funs.make_fun3_site p.site p.setting.links (uniqueIds core real) p.site.lifted.rows p.agree moves names
    p.found p.opcode args sources fetched (fun a member => LiftF0Sites.argInRange_of_itemBelow (listBelow a member))
    p.linked (names.inRange_of_below dstBelow) small (fun _ _ => xNarrow) p.stopAt p.within p.next ?_
  intro fe callee d' vs feList calleeRun sameLength
  have cast : (UScalar.cast .Usize i).val = i.val := by
    have bound := (List.getElem?_eq_some_iff.mp entryAt).1
    have big : p.site.context.module.funs.val.length ≤ Usize.max := p.site.context.module.funs.property
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := Usize.max_def; scalar_tac)
  have entryList := feList
  rw [cast, ← p.site.sameModule, entryAt] at entryList
  obtain rfl := Option.some.inj entryList
  exact makeFun_linked_at p.setting p.shape.tabled p.shape.modulesFit p.shape.ranges p.site p.found p.opcode args feList
    calleeRun sameLength

/-- A closure creation of a safe run always continues. -/
theorem make_fun_stops : ImageStops 171 := by
  intro World runtime core _ real lifted folded entry s t instruction p noNext
  exfalso
  obtain ⟨_, _, _, _, _, _, _, _, _, _, fetched⟩ := make_fun_rows p
  rcases LiftFrameFamily.exec_runs_on fetched (fun _ => .inr ⟨_, _, _, rfl⟩) with stuck | ⟨events, s', next⟩
  · exact p.notStuck stuck
  · exact noNext events s' next

/-! ## The exception edge of a call row -/

/-- **The edge of a call row emitted at a placement is `exc_edge`'s**: with a handler open, the row appended by a
non-tail call carries the edge its `exc_edge` run made. -/
theorem call_edge_op {core : ssa.SsaProgram} [ProgOf core] {s t : Frame} (site : FramePlacement core s t)
    {stop skip : Usize} {after : BeamcCore.Lift.ssa.lift.FnLift} {row : ssa.SsaInstr}
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (dispatch : BeamcCore.Lift.ssa.lift.FnLift.lift_instr site.state site.lifted.input site.bytecode site.block =
      ok (.Ok skip, after))
    (run : LiftReachableFrames.CallRowEmission site.state after site.lifted.input row)
    (rowsFit : site.state.blocks.val.length < 2 ^ 32) (valuesFit : site.state.val_types.val.length + 1 < 2 ^ 32)
    (edge : ∀ raw, run.handler = some raw → ssa.verify.instr_edge row = ok (some raw))
    (uncaught : s.caught = none) (open_ : s.handlers ≠ []) : ExcEdgeOp site site.offset := by
  obtain ⟨-, -, -, -, ⟨nextRow, nextAt, nextBody⟩, -, -, -, protection⟩ :=
    run.effects rowsFit valuesFit site.active site.prefixAt
  obtain ⟨next, -, emission⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have emitted : site.original.instrs.val[site.prefixRow.instrs.val.length]? = some row := by
    obtain ⟨final, atFinal, _, body⟩ := (site.lifted.emitsIn_retained emission).1 _ _ nextAt
    obtain rfl := Option.some.inj (site.originalAt.symm.trans atFinal)
    obtain ⟨rest, complete⟩ := body
    rw [← complete, nextBody]
    simp
  cases made : run.handler with
  | none =>
    have active := site.handlers.1
    rw [uncaught, protection.mp made] at active
    exact (open_ (List.forall₂_nil_right_iff.mp active)).elim
  | some raw =>
    obtain ⟨index, excRun⟩ := run.edge
    rw [made] at excRun
    have grows : LiftEmissionGrowth.Grows run.exceptional after := by
      refine LiftEmissionGrowth.grows_of_keeps fun floor held => ?_
      have a := LiftEmissionGrowth.Worker.new_val _ _ held _ run.fresh
      have e := LiftEmissionGrowth.Worker.emit _ _ a.2.1 _ run.emit
      have c := LiftEmissionGrowth.Worker.clobber_x _ e.1 _ run.clobber
      have named : run.dst.val < max floor (LiftEmissionGrowth.count run.clobbered) :=
        lt_of_lt_of_le a.1 (max_le_max (le_refl _) (le_trans e.2.1 c.2.1))
      refine Eq.mpr (congrArg (LiftEmissionGrowth.Keeps floor run.exceptional) run.finish) ?_
      refine LiftEmissionGrowth.keeps_regs c.1 (by simp) fun i id bound => ?_
      rw [alloc.vec.Vec.set_val_eq, List.getElem?_set] at bound
      split at bound
      · split at bound
        · obtain rfl := Option.some.inj (Option.some.inj bound)
          exact named
        · cases bound
      · exact c.1.names i id bound
    exact ⟨site.state, run.exceptional, after, index, site.block, next, raw, site.prefixRow.instrs.val.length, row,
      excRun, .refl _, rfl, rfl, rfl, site.active, grows, emission, emitted, edge raw made, by rw [site.offsetEq]⟩

/-! ## The local calls -/

/-- A local call never ends a run. -/
theorem local_call_runs_on {World : Type} {runtime : Runtime World} {folded : LiftGuard.SourceProgram}
    {s : State World} {pc : Nat} {args : List FullBeam.Src} {mode : CallMode}
    (fetched : folded.fetch s.frame.point = some (.reference (.callLocal pc args mode))) :
    LiftGuard.sourceStep runtime folded s = .stuck ∨
      ∃ events s', LiftGuard.sourceStep runtime folded s = .next events s' := by
  rw [LiftGuard.source_fetch_reference runtime folded s fetched]
  simp only [FullBeam.exec]
  split
  · exact .inr ⟨_, _, rfl⟩
  · exact .inl rfl

theorem local_call_stops {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}
    {op : Nat} {instruction : LiftGuard.SourceInstruction}
    (p : PlacedImage runtime core real lifted folded entry s t op instruction) {pc : Nat} {args : List FullBeam.Src}
    {mode : CallMode} (fetched : folded.fetch s.frame.point = some (.reference (.callLocal pc args mode)))
    (noNext : ∀ events s', LiftGuard.sourceStep runtime folded s ≠ .next events s') : False := by
  rcases local_call_runs_on (runtime := runtime) fetched with stuck | ⟨events, s', next⟩
  · exact p.notStuck stuck
  · exact noNext events s' next

/-- What a placed `call` is on the source side. -/
theorem call_rows {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}
    {instruction : LiftGuard.SourceInstruction}
    (p : PlacedImage runtime core real lifted folded entry s t 4 instruction) :
    ∃ (n : U64) (lab : U32) (spc : Nat), p.ins.args.val = [.Unsigned n, .Label lab] ∧
      LocalCallDecoded p.site.context n lab spc ∧ n.val ≤ 255 ∧
      p.first = .callLocal spc ((List.range n.val).map FullBeam.Src.reg) (.keep 0) ∧
      folded.fetch s.frame.point =
        some (.reference (.callLocal spc ((List.range n.val).map FullBeam.Src.reg) (.keep 0))) := by
  obtain ⟨n, lab, spc, operands, decoded, byte, same⟩ := lowered_call_nontail p.opcode p.lowered
  have first := (List.cons.inj same).1
  have image := p.image
  rw [first] at image
  obtain rfl := LiftF0Sites.image_callLocal image
  exact ⟨n, lab, spc, operands, decoded, byte, first, p.fetched⟩

/-- **`call`** (4), whether or not a handler is open. -/
theorem call_sites : ImageSites 4 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p moves
  obtain ⟨n, lab, spc, operands, decoded, byte, first, fetched⟩ := call_rows p
  have lowered := p.lowered
  rw [first] at lowered
  refine local_call_site placementInsideF0 uniqueIds placementFits layoutWide entryTypesF0
    (localCalleeEntryF0 uniqueIds BootExportNarrow.labelsUniqueF0) xArgsBelow_frames p.setting p.shape.codeFits p.site
    p.uncaught ?_ p.next p.found p.opcode operands decoded byte lowered fetched moves
  intro handler outer dsts id args edge target active
  obtain ⟨skip, after, dispatch, ⟨run⟩, rowsFit, valuesFit⟩ := local_call_emission placementFits entryTypesF0 p.setting
    p.site p.found (UScalar.eq_of_val_eq p.opcode) operands p.stopAt p.within
  have op := call_edge_op p.site p.stopAt p.within dispatch run.toCallEmission.toRow rowsFit valuesFit
    (fun raw made => by
      change run.handler = some raw at made
      rw [made]
      rfl)
    p.uncaught (by rw [active]; exact List.cons_ne_nil _ _)
  exact direct_call_meets p.setting p.shape.codeFits p.site op handler outer dsts id args edge target active

theorem call_stops : ImageStops 4 := by
  intro World runtime core _ real lifted folded entry s t instruction p noNext
  obtain ⟨_, _, _, _, _, _, _, fetched⟩ := call_rows p
  exact (local_call_stops p fetched noNext).elim

/-- What a placed `call_last` or `call_only` is on the source side. -/
theorem tail_call_rows {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram} [ProgOf core]
    {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram} {entry s t : State World}
    {op : Nat} {instruction : LiftGuard.SourceInstruction}
    (p : PlacedImage runtime core real lifted folded entry s t op instruction) (listed : op = 5 ∨ op = 6) :
    ∃ (n : U64) (lab : U32) (spc : Nat), (p.ins.args.val = [.Unsigned n, .Label lab] ∨
        ∃ z, p.ins.args.val = [.Unsigned n, .Label lab, .Unsigned z]) ∧
      LocalCallDecoded p.site.context n lab spc ∧ n.val ≤ 255 ∧
      folded.fetch s.frame.point =
        some (.reference (.callLocal spc ((List.range n.val).map FullBeam.Src.reg) .tail)) := by
  obtain ⟨n, lab, spc, operands, decoded, byte, same⟩ := lowered_call_local (by rw [p.opcode]; exact listed) p.lowered
  have image := p.image
  rw [(List.cons.inj same).1] at image
  obtain rfl := LiftF0Sites.image_callLocal image
  exact ⟨n, lab, spc, operands, decoded, byte, p.fetched⟩

theorem tail_call_sites {op : Nat} (listed : op = 5 ∨ op = 6) : ImageSites op := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p moves
  obtain ⟨n, lab, spc, operands, decoded, byte, fetched⟩ := tail_call_rows p listed
  exact LiftF0Sites.local_tail_f0 placementInsideF0 uniqueIds placementFits
    (localCalleeEntryF0 uniqueIds BootExportNarrow.labelsUniqueF0) xArgsBelow_frames p.setting p.shape.codeFits p.site
    p.found (by rw [p.opcode]; exact listed) operands decoded byte fetched moves

theorem tail_call_stops {op : Nat} (listed : op = 5 ∨ op = 6) : ImageStops op := by
  intro World runtime core _ real lifted folded entry s t instruction p noNext
  obtain ⟨_, _, _, _, _, _, fetched⟩ := tail_call_rows p listed
  exact (local_call_stops p fetched noNext).elim

/-- **`call_last`** (5). -/
theorem call_last_sites : ImageSites 5 := tail_call_sites (.inl rfl)

theorem call_last_stops : ImageStops 5 := tail_call_stops (.inl rfl)

/-- **`call_only`** (6). -/
theorem call_only_sites : ImageSites 6 := tail_call_sites (.inr rfl)

theorem call_only_stops : ImageStops 6 := tail_call_stops (.inr rfl)

end BeamcProofs.Top.LiftCallSites
