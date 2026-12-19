import BeamcProofs.Top.LiftHopF0Decodes
import BeamcProofs.Sim.BeamToSsa.LiftCaughtAtHead
import BeamcProofs.Frontend.LowerHandlerOrigin
import BeamcProofs.Frontend.DecodeSoundness

/-!
# Every handler of a real lifter output's source has a head (`PushesHeaded`)

The folded source of a real lifter output (`RealLift.folded`) satisfies
`LiftCaughtAtHead.PushesHeaded`: a `tryEnter` / `catchEnter` it fetches is the lowering of a `try`
(104) / `catch` (62) (`Frontend.lowerInstruction_push`), whose target is the source PC of the
label it names (`Frontend.resolved_pc_is_label`). The fragment check puts the handler's
`try_case` (106) / `catch_end` (63) right after that label (`Fragment.HandlerHeads`, a field of
`RealLift.inFragment`); the label lowers to `jump (pc + 1)` and is one piece wide, so the source
fetches the lowered label at the target and the lowered `try_case` / `catch_end` one PC later
(`sourcePieces` lays the rows end to end at `instructionOffsets`, every row as wide as
`instructionWidth` reserves: `lowerSource_width`). Record resolution, closure names and the
closure-tail fold leave all four instructions unchanged.

With `LiftCaughtAtHead.segment_inv` this gives `CAUGHT-AT-HEAD` on every state of a run of the
folded source from an initial state (`caughtInv_of_run`).
-/

set_option maxHeartbeats 3000000

namespace BeamcProofs.Top.LiftHopGeneric

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.BeamToSsa
open private extendedModule decodeTypeGuardKind from BeamcProofs.Sim.BeamToSsa.LiftGuard

/-- The extended decoders take none of the opcodes the handler argument reads. -/
theorem handler_decoders_none {ctx : Frontend.Context} {ins : beamc_core.beam.BeamInstr}
    (op : ins.opcode.val = 1 ∨ ins.opcode.val = 24 ∨ ins.opcode.val = 182 ∨ ins.opcode.val = 106 ∨
      ins.opcode.val = 63) :
    LiftGuard.decodeTypeGuard ctx ins = none ∧ LiftGuard.decodeData ctx ins = none ∧
      LiftGuard.decodeSelect ctx ins = none ∧ LiftGuard.decodeRaise ctx ins = none ∧
      LiftGuard.decodeTrim ins = none := by
  rcases op with h | h | h | h | h <;>
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [LiftGuard.decodeTypeGuard, decodeTypeGuardKind, LiftGuard.decodeData, LiftGuard.decodeSelect,
      LiftGuard.decodeRaise, LiftGuard.decodeTrim, h]

/-- On those opcodes `lowerSource` is the reference lowering. -/
theorem lowerSource_reference_of {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {l : List LiftGuard.SourceInstruction}
    (op : ins.opcode.val = 1 ∨ ins.opcode.val = 24 ∨ ins.opcode.val = 182 ∨ ins.opcode.val = 106 ∨
      ins.opcode.val = 63)
    (lowered : LiftGuard.lowerSource ctx pc ins = some l) :
    ∃ is, Frontend.lowerInstruction ctx pc ins = some is ∧ l = is.map .reference := by
  obtain ⟨g, d, sel, r, t⟩ := handler_decoders_none (ctx := ctx) op
  cases hl : Frontend.lowerInstruction ctx pc ins with
  | none => simp [LiftGuard.lowerSource, hl, g, d, sel, r, t] at lowered
  | some is =>
    simp only [LiftGuard.lowerSource, hl, Option.some.injEq] at lowered
    exact ⟨is, rfl, lowered.symm⟩

/-- **Every source lowering is as wide as `instructionWidth` reserves.** -/
theorem lowerSource_width {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {l : List LiftGuard.SourceInstruction} (lowered : LiftGuard.lowerSource ctx pc ins = some l) :
    l.length = Frontend.instructionWidth ctx.module ins := by
  by_cases wide : ins.opcode.val = 24 ∨ ins.opcode.val = 182
  · obtain ⟨is, run, rfl⟩ := lowerSource_reference_of
      (wide.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h)))) lowered
    rw [List.length_map]
    exact Frontend.lowerInstruction_width run
  · cases hl : Frontend.lowerInstruction ctx pc ins with
    | some is =>
      simp only [LiftGuard.lowerSource, hl, Option.some.injEq] at lowered
      rw [← lowered, List.length_map]
      exact Frontend.lowerInstruction_width hl
    | none =>
      have one : Frontend.instructionWidth ctx.module ins = 1 := by
        unfold Frontend.instructionWidth
        split <;> simp_all
      rw [one]
      simp only [LiftGuard.lowerSource, hl] at lowered
      repeat' split at lowered
      all_goals first
        | (cases lowered; rfl)
        | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp lowered; rfl)

/-- **Only `try` / `catch` lower to a handler push** among the source pieces. -/
theorem lowerSource_push {ctx : Frontend.Context} {pc : Nat} {ins : beamc_core.beam.BeamInstr}
    {l : List LiftGuard.SourceInstruction} {x : FullBeam.Instr} {isCatch : Bool} {target : Nat}
    (lowered : LiftGuard.lowerSource ctx pc ins = some l) (member : .reference x ∈ l)
    (pushed : Frontend.pushOf x = some (isCatch, target)) :
    ins.opcode.val = (if isCatch then 62 else 104) ∧
      ∃ slot label, ins.args.val = [slot, label] ∧ ctx.jumpTarget label = some target := by
  cases hl : Frontend.lowerInstruction ctx pc ins with
  | some is =>
    simp only [LiftGuard.lowerSource, hl, Option.some.injEq] at lowered
    rw [← lowered] at member
    obtain ⟨y, inIs, same⟩ := List.mem_map.mp member
    cases same
    exact Frontend.lowerInstruction_push hl inIs pushed
  | none =>
    exfalso
    simp only [LiftGuard.lowerSource, hl] at lowered
    repeat' split at lowered
    all_goals first
      | (cases lowered; simp at member)
      | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp lowered; simp at member)

/-- The source image of a handler push is the push itself. -/
theorem image_push {source : LiftGuard.SourceProgram} {selected : Point → Bool} {point : Point}
    {names : LiftSourceNames.ModuleNames} {table : Nat → Nat → Option RecordLayout}
    {p : LiftGuard.SourceInstruction} {x : FullBeam.Instr} {v : Bool × Nat}
    (image : LiftIndirect.foldInstruction source selected point
      (LiftSourceNames.canonicalInstruction names (LiftSourceNames.resolveRecords table p)) = .reference x)
    (pushed : Frontend.pushOf x = some v) : p = .reference x := by
  cases p with
  | reference y =>
    cases y with
    | exec op args dsts fail =>
      exfalso
      obtain ⟨op', resolved⟩ : ∃ op', LiftSourceNames.resolveRecords table (.reference (.exec op args dsts fail)) =
          .reference (.exec op' args dsts fail) := by
        unfold LiftSourceNames.resolveRecords
        split
        · rename_i same
          simp only [LiftGuard.SourceInstruction.reference.injEq, FullBeam.Instr.exec.injEq] at same
          obtain ⟨rfl, rfl, rfl, rfl⟩ := same
          exact ⟨_, rfl⟩
        · exact ⟨op, rfl⟩
      rw [resolved] at image
      simp only [LiftSourceNames.canonicalInstruction] at image
      cases hc : LiftSourceNames.canonicalPrimitive names op' <;>
        simp [hc, LiftIndirect.foldInstruction] at image
      subst image
      simp [Frontend.pushOf] at pushed
    | callFun fn args mode =>
      exfalso
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction] at image
      unfold LiftIndirect.foldInstruction at image
      split at image
      · split at image
        · cases image
        · cases image; simp [Frontend.pushOf] at pushed
      · cases image; simp [Frontend.pushOf] at pushed
    | _ =>
      simp only [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction,
        LiftIndirect.foldInstruction] at image
      first | exact image | (cases image; rfl)
  | _ =>
    simp [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction,
      LiftIndirect.foldInstruction] at image

/-- One step of a running sum. -/
theorem scanl_succ {α : Type} (f : Nat → α → Nat) :
    ∀ {xs : List α} {start j b : Nat} {x : α}, (xs.scanl f start)[j]? = some b → xs[j]? = some x →
      (xs.scanl f start)[j + 1]? = some (f b x)
  | [], _, _, _, _, _, h => by simp at h
  | y :: ys, start, 0, b, x, hb, hx => by
    simp only [List.scanl_cons, List.getElem?_cons_zero, Option.some.injEq] at hb hx
    subst hb; subst hx
    cases ys <;> simp [List.scanl_cons]
  | y :: ys, start, j + 1, b, x, hb, hx => by
    simp only [List.scanl_cons, List.getElem?_cons_succ] at hb hx ⊢
    exact scanl_succ f hb hx

/-- **The folded source of a real lifter output, module by module.** Whatever it fetches lies in a
module of the program, whose context lays its lowered source pieces end to end; at that module's
atom the folded source fetches the image of each piece. -/
theorem folded_module {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) {point : Point}
    {instruction : LiftGuard.SourceInstruction} (fetched : real.folded.fetch point = some instruction) :
    ∃ i m ctx pieces, real.beam.modules.val[i]? = some m ∧
      Frontend.moduleContext real.link m (moduleLiterals real.link real.beam.modules.val i) = some ctx ∧
      ctx.modAtom = point.modAtom ∧ LiftGuard.sourcePieces ctx = some pieces ∧
      ∀ pc, real.folded.fetch ⟨point.modAtom, pc⟩ = (pieces.flatten[pc]?).map (fun p =>
        LiftIndirect.foldInstruction real.canonical real.tailSites ⟨point.modAtom, pc⟩
          (LiftSourceNames.canonicalInstruction real.names (LiftSourceNames.resolveRecords real.records p))) := by
  obtain ⟨canonical, atCanonical, -⟩ := fetch_of_folded fetched
  rw [RealLift.canonical, LiftSourceNames.canonical_fetch, Option.map_eq_some_iff] at atCanonical
  obtain ⟨raw, atRaw, -⟩ := atCanonical
  obtain ⟨index, source, entries, original, prepared, atSource, -⟩ :=
    projected_fetch_module real.projects atRaw
  have planProg : real.plan.prog = real.beam :=
    LiftProgram.prepared_program (deferOnLoad := false) real.prepares
  unfold LiftSourceNames.preparedModule at prepared
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prepared
  obtain ⟨m, hm, mc, hmc, a, ha, prepared⟩ := prepared
  split at prepared
  · cases prepared
  rename_i named
  simp only [ne_eq, Decidable.not_not] at named
  subst named
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at prepared
  obtain ⟨src', srcProjected, prepared⟩ := prepared
  split at prepared
  · rename_i nodup
    obtain ⟨atomEq, rfl, -⟩ := Prod.mk.inj (Option.some.inj prepared)
    obtain ⟨-, -, -, rawFetch⟩ := LiftSourceNames.project_module_at real.projects hm hmc ha srcProjected
      nodup.1 nodup.2
    obtain ⟨ctx, -, -, -, ctxRun, -, -, -⟩ := projectSource_piece srcProjected atSource
    have ctxAtom : ctx.modAtom = point.modAtom := by
      unfold Frontend.moduleContext at ctxRun
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ctxRun
      obtain ⟨a', ha', hctx⟩ := ctxRun
      rw [← hctx]
      rw [ha] at ha'
      rw [← atomEq]
      exact (Option.some.inj ha').symm
    obtain ⟨pieces, piecesRun, fetchEq⟩ := projectSource_fetch_eq srcProjected ctxRun
    rw [planProg] at hm
    refine ⟨index, m, ctx, pieces, hm, ctxRun, ctxAtom, piecesRun, fun pc => ?_⟩
    rw [RealLift.folded, folded_fetch_eq, RealLift.canonical, LiftSourceNames.canonical_fetch,
      ← atomEq, rawFetch, atomEq, ← ctxAtom, fetchEq]
    cases pieces.flatten[pc]? <;> rfl
  · cases prepared

/-- **Every `try` / `catch` of a real lifter output's folded source names a handler head.** -/
theorem pushesHeaded_real {core : BeamcCore.Opt.ssa.SsaProgram} (real : RealLift core) :
    LiftCaughtAtHead.PushesHeaded real.folded := by
  intro point slot target fetched
  obtain ⟨x, isCatch, fetchedX, pushed⟩ : ∃ x isCatch, real.folded.fetch point = some (.reference x) ∧
      Frontend.pushOf x = some (isCatch, target) := by
    rcases fetched with h | h
    · exact ⟨_, false, h, rfl⟩
    · exact ⟨_, true, h, rfl⟩
  obtain ⟨i, m, ctx, pieces, atM, ctxRun, ctxAtom, piecesRun, foldedAt⟩ := folded_module real fetchedX
  have ctxModule : ctx.module = m := moduleContext_module ctxRun
  have offsets : ctx.offsets = Frontend.instructionOffsets m := moduleContext_offsets ctxRun
  -- the push is a lowered piece of a `try` / `catch`
  have here := foldedAt point.pc
  rw [fetchedX] at here
  obtain ⟨p, atFlat, imaged⟩ := Option.map_eq_some_iff.mp here.symm
  obtain rfl := image_push imaged pushed
  unfold LiftGuard.sourcePieces at piecesRun
  have rel := List.mapM_eq_some_iff_forall₂.mp piecesRun
  obtain ⟨⟨ins, idx⟩, inZip, row, rowRun, inRow⟩ :=
    mem_flatten_of_mapM piecesRun (List.mem_of_getElem? atFlat)
  obtain ⟨pcIns, -, lowered⟩ := Option.bind_eq_some_iff.mp rowRun
  obtain ⟨opcode, slotArg, labelArg, argsEq, jumped⟩ := lowerSource_push lowered inRow pushed
  have insAt : m.code.val[idx]? = some ins := by
    rw [← ctxModule]; exact List.mk_mem_zipIdx_iff_getElem?.mp inZip
  -- the label it names
  obtain ⟨v, labelEq, nonzero, resolved⟩ : ∃ v : U32, labelArg = .Label v ∧ v.val ≠ 0 ∧
      ctx.pc v.val = some target := by
    cases labelArg with
    | Label v =>
      simp only [Frontend.Context.jumpTarget] at jumped
      split at jumped
      · cases jumped
      · exact ⟨v, rfl, by assumption, jumped⟩
    | _ => simp [Frontend.Context.jumpTarget] at jumped
  obtain ⟨j, lab, labAt, labelAt, offsetAt⟩ := Frontend.resolved_pc_is_label resolved
  obtain ⟨labOp, n, labArgs, nEq⟩ : lab.opcode.val = 1 ∧ ∃ n : U64, lab.args.val = [.Unsigned n] ∧
      n.val = v.val := by
    unfold Frontend.labelAt at labelAt
    split at labelAt
    · rename_i n' op args
      exact ⟨op, n', args, Option.some.inj labelAt⟩
    · cases labelAt
  rw [ctxModule] at labAt
  have isPush : ins.opcode.val = 104 ∨ ins.opcode.val = 62 := by
    cases isCatch <;> simp only [Bool.false_eq_true, if_true, if_false] at opcode <;> omega
  obtain ⟨next, nextAt, nextOp⟩ := (real.inFragment i m atM).handlerHeads idx j ins lab v n insAt isPush
    (by rw [argsEq, labelEq]; rfl) labAt labOp (by rw [labArgs]; rfl) nEq
  -- the rows of the label and of the instruction after it
  have widths : List.Forall₂ (fun ins r => r.length = Frontend.instructionWidth ctx.module ins)
      ctx.module.code.val pieces := by
    rw [← List.zipIdx_map_fst 0 ctx.module.code.val, List.forall₂_map_left_iff]
    refine forall₂_imp_mem rel fun ⟨ins, i⟩ _ r h => ?_
    obtain ⟨_, -, low⟩ := Option.bind_eq_some_iff.mp h
    exact lowerSource_width low
  have rowOf : ∀ {k : Nat} {instr : beamc_core.beam.BeamInstr}, m.code.val[k]? = some instr →
      ∃ r pcK, pieces[k]? = some r ∧ ctx.offsets[k]? = some pcK ∧
        LiftGuard.lowerSource ctx pcK instr = some r := by
    intro k instr at_
    have atZip : ctx.module.code.val.zipIdx[k]? = some (instr, k) := by
      rw [List.getElem?_zipIdx, ctxModule, at_]
      simp
    obtain ⟨r, atRow, produced⟩ := forall₂_getElem? rel atZip
    obtain ⟨pcK, offK, low⟩ := Option.bind_eq_some_iff.mp produced
    exact ⟨r, pcK, atRow, offK, low⟩
  have flatAt : ∀ {k pcK : Nat} {r : List LiftGuard.SourceInstruction}, pieces[k]? = some r →
      ctx.offsets[k]? = some pcK → ∀ q < r.length, pieces.flatten[pcK + q]? = r[q]? := by
    intro k pcK r atRow offK q hq
    obtain ⟨off, start, inside⟩ := flatten_scanl _ widths (start := 0) atRow
    rw [offsets, ← ctxModule] at offK
    simp only [Frontend.instructionOffsets, List.getElem?_toArray] at offK
    rw [start, Nat.zero_add] at offK
    obtain rfl := Option.some.inj offK
    exact inside q hq
  obtain ⟨labRow, labPc, labRowAt, labOff, labLow⟩ := rowOf labAt
  rw [offsetAt] at labOff
  obtain rfl := Option.some.inj labOff
  obtain ⟨labIs, labRef, rfl⟩ := lowerSource_reference_of (.inl labOp) labLow
  obtain rfl := Frontend.lowerInstruction_label labOp labRef
  obtain ⟨nextRow, nextPc, nextRowAt, nextOff, nextLow⟩ := rowOf nextAt
  have nextPcEq : nextPc = target + 1 := by
    have scan := scanl_succ (fun pc ins => pc + Frontend.instructionWidth m ins)
      (xs := m.code.val) (start := 0) (j := j) (b := target)
      (by rw [offsets] at offsetAt; simpa [Frontend.instructionOffsets] using offsetAt) labAt
    rw [offsets] at nextOff
    simp only [Frontend.instructionOffsets, List.getElem?_toArray] at nextOff
    rw [scan] at nextOff
    have width : Frontend.instructionWidth m lab = 1 := by
      unfold Frontend.instructionWidth
      rw [labOp]
      split <;> first | rfl | omega | simp_all
    rw [width] at nextOff
    exact (Option.some.inj nextOff).symm
  subst nextPcEq
  have labFlat := flatAt labRowAt offsetAt 0 (by simp)
  have nextFlat := flatAt nextRowAt nextOff 0 (by
    rw [lowerSource_width nextLow]
    unfold Frontend.instructionWidth
    split <;> omega)
  refine ⟨?_, ?_⟩
  · (try rw [ctxAtom]); rw [foldedAt target]
    simp only [Nat.add_zero] at labFlat
    rw [labFlat]
    simp [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction, LiftIndirect.foldInstruction]
  · simp only [Nat.add_zero] at nextFlat
    have nextOpCases : next.opcode.val = 106 ∨ next.opcode.val = 63 := by
      split at nextOp <;> simp [nextOp]
    rcases nextOpCases with op106 | op63
    · obtain ⟨is, ref, rfl⟩ := lowerSource_reference_of (.inr (.inr (.inr (.inl op106)))) nextLow
      obtain ⟨r, rfl⟩ := Frontend.lowerInstruction_tryCase op106 ref
      refine ⟨r, .inl ?_⟩
      (try rw [ctxAtom]); rw [foldedAt (target + 1), nextFlat]
      simp [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction, LiftIndirect.foldInstruction]
    · obtain ⟨is, ref, rfl⟩ := lowerSource_reference_of (.inr (.inr (.inr (.inr op63)))) nextLow
      obtain ⟨r, rfl⟩ := Frontend.lowerInstruction_catchEnd op63 ref
      refine ⟨r, .inr ?_⟩
      (try rw [ctxAtom]); rw [foldedAt (target + 1), nextFlat]
      simp [LiftSourceNames.resolveRecords, LiftSourceNames.canonicalInstruction, LiftIndirect.foldInstruction]

/-- **`CAUGHT-AT-HEAD` on every state of a run of a real lifter output's folded source** from an
initial state (no handler, nothing caught, no caller). -/
theorem caughtInv_of_run {World : Type} (runtime : Runtime World) {core : BeamcCore.Opt.ssa.SsaProgram}
    (real : RealLift core) (point : Point) (process : Process World) (args : List FullVal)
    {s : State World} {n : Nat} {trace : Trace}
    (run : BeamcProofs.Opt.FullPassSound.Segment
      (BeamcProofs.Top.resumeStep (LiftGuard.sourceStep runtime real.folded))
      (State.initial point process args) n trace s) :
    LiftCaughtAtHead.CaughtInv real.folded s :=
  LiftCaughtAtHead.segment_inv runtime (pushesHeaded_real real)
    (LiftCaughtAtHead.initial_inv real.folded point process args) run

end BeamcProofs.Top.LiftHopGeneric
