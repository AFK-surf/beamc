/-
# The `line` (153) site of the narrow lift hop (`LinePlacedF0`)

`lift_metadata` lifts `line Index` to `Line l` when the index names a positive line, and to nothing
otherwise; the linker lowers `Line` to the silent `discard []` (`CoreToFullSsa.instr`). The source
is `jump (pc + 1)`. The two dispatch outcomes are the `LocalStepSite` constructors `lineDiscard`
and `inert`.
-/
import BeamcProofs.Sim.BeamToSsa.LiftF0Emit
import BeamcProofs.Sim.BeamToSsa.LiftFrameAdvance
import BeamcProofs.Top.LiftHopF0
import BeamcProofs.Top.LiftHopShared

namespace BeamcProofs.Top.LiftLineSite

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok vidx_ok)
open BeamcProofs.Sim.BeamToSsa.LiftF0Rows
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Opt.Extracted

variable {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}

/-- The bytecodes of line information, and `on_load` (149): the lifter appends one `Line` or nothing. -/
def LineOpcode (op : U16) : Prop := op = 149#u16 ∨ op = 153#u16 ∨ op = 183#u16 ∨ op = 184#u16

/-- The common body of the three line bytecodes in `lift_metadata`. -/
private theorem line_walk {state s1 : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {at' : Usize}
    {r : core.result.Result Unit beamc_core.CompileError}
    (metaRun : (do
      let ba ← Slice.index_usize operands at'
      let i ← ssa.lift.uval ba
      let li ← lift (UScalar.cast .Usize i)
      if li > 0#usize then
        let i1 := alloc.vec.Vec.len input.m.lines
        if li < i1 then
          let le ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beam.LineEntry) input.m.lines li
          if le.line > 0#u32 then
            let self1 ← FnLift.emit state (ssa.SsaInstr.Line le.line)
            ok (core.result.Result.Ok (), self1)
          else ok (core.result.Result.Ok (), state)
        else ok (core.result.Result.Ok (), state)
      else ok (core.result.Result.Ok (), state)) = ok (r, s1)) :
    r = .Ok () ∧ (s1 = state ∨ ∃ l, FnLift.emit state (.Line l) = ok s1) := by
  obtain ⟨_, _, metaRun⟩ := (bind_eq_ok _ _ _).mp metaRun
  obtain ⟨_, _, metaRun⟩ := (bind_eq_ok _ _ _).mp metaRun
  obtain ⟨_, _, metaRun⟩ := (bind_eq_ok _ _ _).mp metaRun
  split at metaRun
  · dsimp only at metaRun
    split at metaRun
    · obtain ⟨_, _, metaRun⟩ := (bind_eq_ok _ _ _).mp metaRun
      split at metaRun
      · obtain ⟨s2, emitRun, metaRun⟩ := (bind_eq_ok _ _ _).mp metaRun
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective metaRun)
        exact ⟨rfl, .inr ⟨_, emitRun⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective metaRun)
        exact ⟨rfl, .inl rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective metaRun)
      exact ⟨rfl, .inl rfl⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective metaRun)
    exact ⟨rfl, .inl rfl⟩

/-- **The `line` dispatch:** it skips nothing and either leaves the state or appends one `Line`. -/
theorem line_dispatch {state : FnLift} {input : LiftInput} {index block : Usize}
    {ins : beam.BeamInstr} (bytecode : input.m.code.val[index.val]? = some ins)
    (opcode : LineOpcode ins.opcode) {skip : Usize} {after : FnLift}
    (run : FnLift.lift_instr state input index block = ok (.Ok skip, after)) :
    skip = 0#usize ∧ (after = state ∨ ∃ l, FnLift.emit state (.Line l) = ok after) := by
  unfold FnLift.lift_instr at run
  obtain ⟨ins', indexed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨inside, insEq⟩ := vidx_ok _ _ _ indexed
  have same : ins' = ins := by
    have h := List.getElem?_eq_getElem inside
    rw [← insEq] at h
    exact Option.some.inj (h.symm.trans bytecode)
  subst same
  rcases opcode with opcode | opcode | opcode | opcode
  all_goals
    rw [opcode] at run
    reduce_at run
    obtain ⟨⟨r, s1⟩, metaRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have hmeta : r = .Ok () ∧ (s1 = state ∨ ∃ l, FnLift.emit state (.Line l) = ok s1) := by
      unfold FnLift.lift_metadata at metaRun
      reduce_at metaRun
      first
        | (obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective metaRun)
           exact ⟨rfl, .inl rfl⟩)
        | exact line_walk metaRun
    obtain ⟨rfl, hs1⟩ := hmeta
    obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    reduce_at run
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact ⟨(core.result.Result.Ok.inj h1).symm, hs1⟩

/-! ## F0 offsets

A copy of Front C's `LiftHopGeneric.f0_offsets` (`Top/LiftHopF0EntryAgree.lean`, with
`width_f0` / `scanl_unit` from `Top/LiftHopF0Decodes.lean`), not yet on main: whichever of the two
PRs lands later replaces these by the originals. -/

theorem width_f0 {m : beamc_core.beam.BeamModule} {ins : beamc_core.beam.BeamInstr}
    (f0 : LiftAdmit.Admitted ins) : Frontend.instructionWidth m ins = 1 :=
  f0.width m

theorem scanl_unit {α : Type} (w : α → Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, w x = 1) → ∀ (start j : Nat), j ≤ xs.length →
      (xs.scanl (fun pc x => pc + w x) start)[j]? = some (start + j)
  | [], _, start, j, hj => by
    have : j = 0 := by simp at hj; omega
    subst this; simp
  | x :: xs, unit, start, j, hj => by
    cases j with
    | zero => simp
    | succ j =>
      rw [List.scanl_cons, List.getElem?_cons_succ, unit x List.mem_cons_self]
      rw [scanl_unit w xs (fun y hy => unit y (List.mem_cons_of_mem _ hy)) (start + 1) j
        (by simp at hj; omega)]
      congr 1
      omega

theorem f0_offsets {m : beamc_core.beam.BeamModule} (code : ∀ ins ∈ m.code.val, LiftAdmit.Admitted ins)
    {j : Nat} (inside : j ≤ m.code.val.length) : (Frontend.instructionOffsets m)[j]? = some j := by
  simp only [Frontend.instructionOffsets, List.getElem?_toArray]
  rw [scanl_unit _ _ (fun ins member => width_f0 (code ins member)) 0 j inside, Nat.zero_add]

/-! ## The site -/

/-- **A placed `line`** (or `executable_line`, `debug_line`, `on_load`) is a local step: `inert` when nothing is
appended (the index names no line), `lineDiscard` (the linked `discard []`) when a `Line` is. -/
theorem line_local_step {World : Type} {runtime : Runtime World} {source : LiftGuard.SourceProgram}
    {core : BeamcCore.Opt.ssa.SsaProgram} [LiftMixed.ProgOf core] {program : LiftSsaExt.Program}
    {s t : State World} (site : LiftMixed.FramePlacement core s.frame t.frame)
    {external : Exports} (projected : LiftSsaExt.program core external funIndex = some program)
    (unique : (core.functions.val.map (fun f => f.id.val)).Nodup)
    (fits : site.lifted.emitted.blocks.val.length < BeamcCore.Opt.ssa.verify.NONE.val)
    {ins : beam.BeamInstr} {stop : Usize}
    (bytecode : site.lifted.input.m.code.val[site.bytecode.val]? = some ins) (opcode : LineOpcode ins.opcode)
    (stopAt : site.state.bend.val[site.block.val]? = some stop) (within : site.bytecode < stop)
    (sourceAt : source.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))))
    (offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1)) :
    ∃ width, LiftMixed.LocalStepSite runtime source program s t site width := by
  obtain ⟨skip, after, dispatch⟩ := site.lifted.emitsIn_dispatch site.emission site.active stopAt within
  obtain ⟨rfl, shape⟩ := line_dispatch bytecode opcode dispatch
  rcases shape with rfl | ⟨l, emitRun⟩
  · exact ⟨none, .inert bytecode dispatch sourceAt stopAt within offset⟩
  obtain ⟨afterEq, blocks⟩ := LiftLiteral.emit_fields emitRun
  rw [site.active] at blocks
  obtain ⟨original, instrs, found, updated, appended⟩ := blocks
  obtain rfl := Option.some.inj (found.symm.trans site.prefixAt)
  have inside := (List.getElem?_eq_some_iff.mp site.prefixAt).1
  have nextAt : after.blocks.val[site.current.val]? = some { site.prefixRow with instrs } := by
    rw [updated]
    simp [inside]
  have active : after.cur = some site.current := by rw [afterEq]; exact site.active
  have fetched := site.appended_fetch projected unique fits stopAt within dispatch nextAt appended rfl rfl
  obtain ⟨next, width, _⟩ := site.lifted.emitsIn_successor site.emission site.active stopAt within dispatch
  have sourcePc : site.context.offsets[next.val]? = some s.advance.frame.point.pc := by
    rw [width]
    simpa [State.advance, State.atPc] using offset
  refine ⟨some 1, .lineDiscard sourceAt fetched ⟨site.advance stopAt within dispatch width active nextAt sourcePc
    rfl (by simp [State.advance, State.atPc, appended]) ?_ ?_ ?_⟩⟩
  · rw [afterEq]
    exact ⟨site.registers.1, site.registers.2, site.registers.3, site.registers.4, site.registers.5,
      site.registers.6⟩
  · rw [afterEq]
    exact site.registerWidth
  · rw [afterEq]
    exact site.handlers

/-- `moduleContext link m lits = some ctx` fixes the context's module and offsets. -/
theorem moduleContext_offsets {link : Frontend.Linkage} {m : beamc_core.beam.BeamModule}
    {lits : List (Option FullVal)} {ctx : Frontend.Context}
    (h : Frontend.moduleContext link m lits = some ctx) : ctx.offsets = Frontend.instructionOffsets m := by
  unfold Frontend.moduleContext at h
  cases ha : Frontend.atomId link m 0 with
  | none => simp [ha] at h
  | some a =>
    simp [ha] at h
    subst h
    rfl

/-- **`LinePlacedF0`** (the interface Front C's `JumpPlacedF0` calls for opcode 153). -/
def LinePlacedF0 : Prop :=
  ∀ {World : Type} (runtime : Runtime World) (core : BeamcCore.Opt.ssa.SsaProgram) [LiftMixed.ProgOf core]
    (real : RealLift core) (lifted : LiftSsaExt.Program) (folded : LiftGuard.SourceProgram) (s t : State World)
    (ins : beamc_core.beam.BeamInstr) (stop : Usize),
    Setting runtime core real lifted folded → F0Only real →
    (site : LiftMixed.FramePlacement core s.frame t.frame) →
    site.lifted.input.m.code.val[site.bytecode.val]? = some ins → ins.opcode.val = 153 →
    site.state.bend.val[site.block.val]? = some stop → site.bytecode < stop →
    folded.fetch s.frame.point = some (.reference (.jump (s.frame.point.pc + 1))) →
    LiftMixed.StatesAgree core lifted s t →
    ∃ width, LiftMixed.ContinuingSite runtime folded lifted core s t width

/-- **`LinePlacedF0`**, from the G4 named inputs `UniqueIds` and `PlacementFits`. -/
theorem linePlacedF0 (unique : UniqueIds) (placementFits : PlacementFits) : LinePlacedF0 := by
  intro World runtime core _ real lifted folded s t ins stop setting allowed site bytecode opcode stopAt
    within sourceAt _
  have opcode16 : ins.opcode = 153#u16 := UScalar.eq_of_val_eq (by simpa using opcode)
  -- The placement's module is one of `real.beam`'s, so its code is F0 and one PC per instruction.
  obtain ⟨_, _, _, _, atModule, _⟩ := site.lifted.origin _ setting.prog
  have code : ∀ i ∈ site.lifted.input.m.code.val, LiftAdmit.Admitted i :=
    allowed _ (List.mem_of_getElem? atModule)
  obtain ⟨_, _, ctxOf⟩ := site.contextOrigin _ setting.prog
  have offsets := moduleContext_offsets ctxOf
  have inside : site.bytecode.val < site.lifted.input.m.code.val.length :=
    (List.getElem?_eq_some_iff.mp bytecode).1
  have here := site.sourcePc
  rw [offsets, f0_offsets code (by omega)] at here
  have pcEq : s.frame.point.pc = site.bytecode.val := (Option.some.inj here).symm
  have offset : site.context.offsets[site.bytecode.val + 1]? = some (s.frame.point.pc + 1) := by
    rw [offsets, f0_offsets code (by omega), pcEq]
  obtain ⟨width, stepSite⟩ := line_local_step site setting.links (unique core real)
    (placementFits runtime core real lifted folded s.frame t.frame setting site) bytecode (.inr (.inl opcode16))
    stopAt within sourceAt offset
  exact ⟨width, .placed site stepSite⟩

end BeamcProofs.Top.LiftLineSite
