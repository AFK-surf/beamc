import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftBitCreateParts
import BeamcProofs.Top.LiftReadOperand

/-! # `bs_create_bin` (G4 `binary`: 177)

The lifter reads every value and every size of the segment list, then emits one `BsCreateBin` row. The source reads
no size for an appended binary, so the row has more operands than the source instruction: `segments_run` runs the
reads and pairs the two value lists (`BinPairs`), and `create_bin_opcode` is `fail_prim_site_rel` on that pairing.
-/

namespace BeamcProofs.Top.LiftBitCreateSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result ControlFlow Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.Extracted.CoreToFullSsa (createBinSegment utfBinSegment createBinWithUtf)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftBranchTrace (Prefix)
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftBitCreatePairs
open BeamcProofs.Top.LiftBitCreateParts
open BeamcProofs.Top.LiftBitReadSites (continue_intro flags_decoded)
open BeamcProofs.Top.LiftRecordFamilySites (dst_of_register arg_at failTarget_cases argInRange_of_item)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private lowerBinSegments from BeamcProofs.Frontend.DecodeInstructions
open private segmentLoopBody finishCreate createBitstring create_bitstring_eq bitLoop bit_loop_dispatch_parts
  from BeamcProofs.Sim.BeamToSsa.LiftRelocBitLoops

set_option maxHeartbeats 2000000

variable {World : Type}

/-! ## The reads -/

/-- One operand read: its value is the source's when the source reads the operand too. -/
theorem any_step {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (site : FramePlacement core s.frame t.frame)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {st : FnLift} {row : ssa.SsaBlock} {u : State World} (done : ReadDone site st row u)
    {arg : beam.BeamArg} {v : ssa.ValId} {readState : FnLift}
    (read : FnLift.read st site.lifted.input arg site.bytecode = ok (.Ok v, readState))
    (below : RegisterItemBelow site.state.lay arg)
    {readRow : ssa.SsaBlock} (rowAt : readState.blocks.val[site.current.val]? = some readRow)
    (later : readRow.instrs.val <+: site.original.instrs.val)
    (types : readState.val_types.val <+: site.fn.val_types.val)
    (lits : readState.new_lits.val <+: site.lifted.emitted.new_lits.val) :
    ∃ x ready, Prefix runtime program u ready [] ∧ ReadDone site readState readRow ready ∧
      (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs = some x ∧
      ReadGrows site.entry.params.val st readState v u ready ∧
      ∀ src y, site.context.src arg = some src → FullBeam.Src.read s.frame.regs src = some y → x = y := by
  have unique : (core.functions.val.map (fun g => g.id.val)).Nodup := uniqueIds core real
  have mono := read_mono read (done.frame.1.trans site.active)
  have valuesFit := site.lifted.values_fit types
  have inRange : ArgInRange st arg := argInRange_of_item (by rw [done.frame.2.2.1]; exact below)
  have fits : st.val_types.val.length < 2 ^ 32 := by have := mono.types.length_le; omega
  by_cases known : ∃ src y, site.context.src arg = some src ∧ FullBeam.Src.read s.frame.regs src = some y
  · obtain ⟨src, y, decoded, value⟩ := known
    obtain ⟨ready, ran, done', holds, grows⟩ := read_step (runtime := runtime) site setting.links unique
      site.lifted.rows done read decoded value inRange linked lits rowAt later (types_kept_of_prefix types)
      site.lifted.fits.2 fits
    refine ⟨y, ready, ran, done', holds, grows, fun src' y' decoded' value' => ?_⟩
    obtain rfl := Option.some.inj (decoded.symm.trans decoded')
    exact Option.some.inj (value.symm.trans value')
  · obtain ⟨x, ready, ran, done', holds, grows⟩ := LiftReadOperand.read_total (runtime := runtime) site
      setting.links unique site.lifted.rows done read linked lits rowAt later (types_kept_of_prefix types)
      site.lifted.fits.2 fits
    exact ⟨x, ready, ran, done', holds, grows, fun src y decoded value => absurd ⟨src, y, decoded, value⟩ known⟩

/-- The walk only reads: it keeps the frame of the lifter's state, its labels and its effect table. -/
theorem segments_grow {ctx : Frontend.Context} {input : LiftInput} {idx : Usize} {items : List beam.BeamArg}
    {segs : List BinSegment} {srcs : List FullBeam.Src} {st final : FnLift} {ds : List ssa.BsSegment}
    {ids : List ssa.ValId} (walk : Segments ctx input idx items segs srcs st ds ids final) {current : U32} :
    st.cur = some current → Mono current st final ∧ LiftEmissionGrowth.Grows st final ∧
      final.label_block = st.label_block ∧
      LiftEmissionEffects.effectTable final = LiftEmissionEffects.effectTable st := by
  induction walk with
  | nil st => exact fun _ => ⟨.refl _ _, .refl _, rfl, rfl⟩
  | string _ _ _ ih => exact ih
  | read _ _ _ valueRun sizeRun _ _ _ ih =>
    intro active
    have first := read_mono valueRun active
    have midActive := first.fields.2.2.1.trans active
    have second := read_mono sizeRun midActive
    obtain ⟨mono, grows, labels, tables⟩ := ih (second.fields.2.2.1.trans midActive)
    refine ⟨(first.trans second).trans mono, ?_, labels.trans ?_, tables.trans ?_⟩
    · exact LiftEmissionGrowth.Grows.trans (LiftEmissionGrowth.grows_of_keeps fun _ held =>
        (LiftEmissionGrowth.Worker.read _ _ _ _
          (LiftEmissionGrowth.Worker.read _ _ _ _ held _ valueRun).2.1 _ sizeRun).2.1) grows
    · exact (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ sizeRun)).trans
        (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ valueRun))
    · exact (LiftEmissionEffects.Worker.read _ _ _ _ _ sizeRun).trans
        (LiftEmissionEffects.Worker.read _ _ _ _ _ valueRun)

/-- **The reads of a segment list run**, and the values of the linked row pair with the source's. -/
theorem segments_run {runtime : Runtime World} {source : LiftGuard.SourceProgram} {program : LiftSsaExt.Program}
    {core : ssa.SsaProgram} [ProgOf core] {real : RealLift core} {s t : State World}
    (setting : Setting runtime core real program source) (site : FramePlacement core s.frame t.frame)
    (linked : ImmediatesLinked core site.context site.lifted.input site.lifted.emitted)
    {items : List beam.BeamArg} (below : ∀ b ∈ items, RegisterItemBelow site.state.lay b)
    {segs : List BinSegment} {srcs : List FullBeam.Src} {st final : FnLift} {ds : List ssa.BsSegment}
    {ids : List ssa.ValId}
    (walk : Segments site.context site.lifted.input site.bytecode items segs srcs st ds ids final) :
    ∀ {readRow : ssa.SsaBlock}, final.blocks.val[site.current.val]? = some readRow →
      readRow.instrs.val <+: site.original.instrs.val → final.val_types.val <+: site.fn.val_types.val →
      final.new_lits.val <+: site.lifted.emitted.new_lits.val →
      ∀ {row : ssa.SsaBlock} {u : State World} {xs : List FullVal} {tsegs : List BinSegment}
      {tops : List FullSsa.Operand}, ReadDone site st row u →
      srcs.mapM (FullBeam.Src.read s.frame.regs) = some xs →
      createBinWithUtf ds (ids.map (CoreToFullSsa.operand site.entry.params.val)) = some (tsegs, tops) →
      ∃ ready, Prefix runtime program u ready [] ∧ ReadDone site final readRow ready ∧
        (∃ tvs, tops.mapM (FullSsa.Operand.read ready.frame.regs) = some tvs ∧ BinPairs segs xs tsegs tvs) ∧
        ∀ a : ssa.ValId, a.val < st.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            u.frame.regs (CoreToFullSsa.slot site.entry.params.val a) := by
  induction walk with
  | nil st =>
    intro readRow rowAt later types lits row u xs tsegs tops done values split
    obtain rfl := Option.some.inj (done.rowAt.symm.trans rowAt)
    simp only [List.mapM_nil] at values
    obtain rfl := (Option.some.inj values).symm
    simp only [List.map_nil, createBinWithUtf] at split
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj split)
    exact ⟨u, Prefix.refl runtime program u, done, ⟨[], rfl, .nil⟩, fun _ _ => rfl⟩
  | @string bytes d segs srcs st final ds ids kind translated _ ih =>
    intro readRow rowAt later types lits row u xs tsegs tops done values split
    rw [LiftBitCreateRows.with_utf_string kind] at split
    obtain ⟨bin, made, split⟩ := Option.bind_eq_some_iff.mp split
    obtain ⟨⟨tail, operands⟩, tailSplit, e⟩ := Option.bind_eq_some_iff.mp split
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    obtain rfl := translated _ made
    obtain ⟨ready, ran, done', ⟨tvs, reads, pairs⟩, kept⟩ := ih rowAt later types lits done values tailSplit
    exact ⟨ready, ran, done', ⟨tvs, reads, BinPairs.cons (xs := []) (ys := []) (.string bytes) pairs⟩, kept⟩
  | @read a b d value size v n st mid after final sv own segs srcs ds ids kind valueIn sizeIn valueRun sizeRun
      source link rest ih =>
    intro readRow rowAt later types lits row u xs tsegs tops done values split
    have active := done.frame.1.trans site.active
    have first := read_mono valueRun active
    have midActive := first.fields.2.2.1.trans active
    have second := read_mono sizeRun midActive
    have last := (segments_grow rest (second.fields.2.2.1.trans midActive)).1
    obtain ⟨midRow, midAt, _⟩ := first.row _ done.rowAt
    obtain ⟨afterRow, afterAt, midGrows⟩ := second.row _ midAt
    obtain ⟨lastRow, lastAt, afterGrows⟩ := last.row _ afterAt
    have lastEq : lastRow = readRow := Option.some.inj (lastAt.symm.trans rowAt)
    rw [lastEq] at afterGrows
    have afterLater := afterGrows.trans later
    have afterTypes := last.types.trans types
    have afterLits := last.lits.trans lits
    rw [List.cons_append, List.mapM_cons] at values
    obtain ⟨x, valueRead, values⟩ := Option.bind_eq_some_iff.mp values
    obtain ⟨more, moreRead, e⟩ := Option.bind_eq_some_iff.mp values
    obtain rfl := Option.some.inj e
    obtain ⟨x', u1, ran1, done1, read1, grows1, known1⟩ := any_step setting site linked done valueRun
      (below _ valueIn) midAt (midGrows.trans afterLater) (second.types.trans afterTypes)
      (second.lits.trans afterLits)
    obtain rfl := known1 sv x source valueRead
    obtain ⟨y, u2, ran2, done2, read2, grows2, known2⟩ := any_step setting site linked done1 sizeRun
      (below _ sizeIn) afterAt afterLater afterTypes afterLits
    -- what the rest of the reads keeps
    have carry : ∀ ready : State World,
        (∀ a : ssa.ValId, a.val < after.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            u2.frame.regs (CoreToFullSsa.slot site.entry.params.val a)) →
        (CoreToFullSsa.operand site.entry.params.val v).read ready.frame.regs = some x' ∧
        (CoreToFullSsa.operand site.entry.params.val n).read ready.frame.regs = some y ∧
        ∀ a : ssa.ValId, a.val < st.val_types.val.length →
          ready.frame.regs (CoreToFullSsa.slot site.entry.params.val a) =
            u.frame.regs (CoreToFullSsa.slot site.entry.params.val a) := by
      intro ready kept
      refine ⟨?_, ?_, fun a small => ?_⟩
      · rw [← read1]
        simp only [CoreToFullSsa.operand, FullSsa.Operand.read]
        exact (kept v (lt_of_lt_of_le grows1.named second.types.length_le)).trans (grows2.kept v grows1.named)
      · rw [← read2]
        simp only [CoreToFullSsa.operand, FullSsa.Operand.read]
        exact kept n grows2.named
      · have inMid := lt_of_lt_of_le small first.types.length_le
        exact (kept a (lt_of_lt_of_le inMid second.types.length_le)).trans
          ((grows2.kept a inMid).trans (grows1.kept a small))
    rw [List.map_cons, List.map_cons] at split
    cases link with
    | @both ss sizeSource notUtf made pair =>
      rw [List.cons_append, List.nil_append, List.mapM_cons] at moreRead
      obtain ⟨y', sizeRead, moreRead⟩ := Option.bind_eq_some_iff.mp moreRead
      obtain ⟨us, usRead, e⟩ := Option.bind_eq_some_iff.mp moreRead
      obtain rfl := Option.some.inj e
      obtain rfl := known2 ss y' sizeSource sizeRead
      rw [LiftBitCreateRows.with_utf_sized kind notUtf made] at split
      obtain ⟨⟨tail, operands⟩, tailSplit, e⟩ := Option.bind_eq_some_iff.mp split
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      obtain ⟨ready, ran3, done3, ⟨tvs, reads, pairs⟩, kept⟩ := ih rowAt later types lits done2 usRead tailSplit
      obtain ⟨holdsV, holdsN, keptAll⟩ := carry ready kept
      exact ⟨ready, ran1.append (ran2.append ran3), done3,
        ⟨x' :: y :: tvs, by simp [List.mapM_cons, holdsV, holdsN, reads],
          BinPairs.cons (xs := [x', y]) (us := us) (ys := [x', y]) (vs := tvs) (pair x' y) pairs⟩, keptAll⟩
    | extra notUtf made pair =>
      rw [List.nil_append] at moreRead
      rw [LiftBitCreateRows.with_utf_sized kind notUtf made] at split
      obtain ⟨⟨tail, operands⟩, tailSplit, e⟩ := Option.bind_eq_some_iff.mp split
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      obtain ⟨ready, ran3, done3, ⟨tvs, reads, pairs⟩, kept⟩ := ih rowAt later types lits done2 moreRead tailSplit
      obtain ⟨holdsV, holdsN, keptAll⟩ := carry ready kept
      exact ⟨ready, ran1.append (ran2.append ran3), done3,
        ⟨x' :: y :: tvs, by simp [List.mapM_cons, holdsV, holdsN, reads],
          BinPairs.cons (xs := [x']) (us := more) (ys := [x', y]) (vs := tvs) (pair x' y) pairs⟩, keptAll⟩
    | point utf pair =>
      rw [List.nil_append] at moreRead
      rw [LiftBitCreateRows.with_utf_point utf] at split
      obtain ⟨⟨tail, operands⟩, tailSplit, e⟩ := Option.bind_eq_some_iff.mp split
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
      obtain ⟨ready, ran3, done3, ⟨tvs, reads, pairs⟩, kept⟩ := ih rowAt later types lits done2 moreRead tailSplit
      obtain ⟨holdsV, _, keptAll⟩ := carry ready kept
      exact ⟨ready, ran1.append (ran2.append ran3), done3,
        ⟨x' :: tvs, by simp [List.mapM_cons, holdsV, reads],
          BinPairs.cons (xs := [x']) (us := more) (ys := [x']) (vs := tvs) (pair x') pairs⟩, keptAll⟩

/-! ## The lifter's parts -/

/-- The parts of `bs_create_bin`: the segment list, then the failure edge and the primitive. -/
theorem create_parts {st after : FnLift} {input : LiftInput} {ins : beam.BeamInstr} {index : Usize}
    {fail heap live unitArg dst : beam.BeamArg} {items : alloc.vec.Vec beam.BeamArg}
    (found : input.m.code.val[index.val]? = some ins)
    (args : ins.args.val = [fail, heap, live, unitArg, dst, .List items])
    (run : FnLift.lift_bs_create st input index = ok (.Ok (), after)) :
    ∃ (capacity : Usize) (segments : alloc.vec.Vec ssa.BsSegment) (values : alloc.vec.Vec ssa.ValId)
      (final : FnLift) (unit : U32), items.val.length % 6 = 0 ∧
      loop (segmentLoopBody input items.deref index)
        (st, alloc.vec.Vec.with_capacity ssa.BsSegment capacity, alloc.vec.Vec.new ssa.ValId, 0#usize) =
          ok (.Ok (segments, values), final) ∧
      LiftLiteral.continueLift (FnLift.fail_edge final input fail index)
        (fun edge ready => LiftLiteral.primitiveWrite ready input ins.args.deref 4#usize
          (.BsCreateBin unit segments) values edge index) = ok (.Ok (), after) := by
  rw [create_bitstring_eq] at run
  unfold createBitstring at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ found, bind_ok,
    LiftRegisters.indexed_of_getElem? ins.args 5#usize (.List items) (by simp [args]), bind_ok] at run
  obtain ⟨entries, listed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl : alloc.vec.Vec.deref items = entries := by
    unfold BeamcCore.Lift.ssa.lift.list_of at listed
    exact Result.ok_injective listed
  obtain ⟨remainder, divided, run⟩ := (bind_eq_ok _ _ _).mp run
  have remainderVal : remainder.val = items.val.length % 6 := by
    have spec := UScalar.rem_spec (Slice.len (alloc.vec.Vec.deref items)) (y := 6#usize) (by decide)
    rw [divided] at spec
    simp only [Aeneas.Std.WP.spec_ok] at spec
    have len : (Slice.len (alloc.vec.Vec.deref items)).val = items.val.length :=
      (Slice.len_val _).trans (congrArg List.length (LiftB0Tuple.deref_val items))
    rw [spec, len]
    rfl
  split at run
  · obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  rename_i whole
  have groups : items.val.length % 6 = 0 := by
    have zero : remainder = 0#usize := UScalar.eq_of_val_eq (by simpa using whole)
    rw [← remainderVal, zero]
    simp
  obtain ⟨⟨segments, values⟩, final, walked, run⟩ := LiftLiteral.lift_continue_success run
  unfold FnLift.lift_bs_segments at walked
  obtain ⟨capacity, _, walked⟩ := (bind_eq_ok _ _ _).mp walked
  try simp only [uncurry_apply_pair] at run
  unfold finishCreate at run
  rw [LiftRegisters.indexed_of_getElem? ins.args 0#usize fail (by simp [args]), bind_ok] at run
  obtain ⟨edge, ready, failRun, run⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨unit, ready', unitRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold LiftLiteral.checkedStep at unitRun
  obtain ⟨status, _, unitRun⟩ := (bind_eq_ok _ _ _).mp unitRun
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective unitRun)
  obtain ⟨⟨d, allocated⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
  try simp only [uncurry_apply_pair] at run
  obtain ⟨row, made, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨next, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [LiftRegisters.indexed_of_getElem? ins.args 4#usize dst (by simp [args]), bind_ok] at run
  unfold ssa.lift.bitstring_create_instr at made
  refine ⟨capacity, segments, values, final, unit, groups, walked, continue_intro failRun ?_⟩
  have dstAt : Slice.index_usize ins.args.deref 4#usize = ok dst := arg_at (by simp [args])
  have written : LiftLiteral.writeOperand next input dst d index = ok (.Ok (), after) := continue_intro run rfl
  simp only [LiftLiteral.primitiveWrite, FnLift.prim1, fresh, bind_ok, uncurry_apply_pair, made, emitted,
    LiftLiteral.writeResult, dstAt, written]

theorem loop52_edges {self : FnLift} {e e' : BeamcCore.Lift.ssa.lift.Eff} {l : Slice beam.BeamArg}
    {k : Usize} (run : FnLift.effect_of_loop52 self e l k = ok e') : e'.edges = e.edges := by
  unfold FnLift.effect_of_loop52 at run
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => x.1.edges = e.edges) (fun y => y.edges = e.edges)
    ?_ ?_ _ _ rfl run
  · rintro ⟨cur, kc⟩ ⟨next, kn⟩ held step
    simp only [FnLift.effect_of_loop52.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨e1, usedValue, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨e2, usedSize, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective step))
      exact ((LiftB0MapSite.use_arg_edges usedSize).trans (LiftB0MapSite.use_arg_edges usedValue)).trans held
    · cases Result.ok_injective step
  · rintro ⟨cur, kc⟩ y held step
    simp only [FnLift.effect_of_loop52.body] at step
    obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      cases Result.ok_injective step
    · obtain rfl := ControlFlow.done.inj (Result.ok_injective step)
      exact held

/-- The `effect_of` of `bs_create_bin` lists its failure label. -/
theorem create_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr}
    (atIndex : input.m.code.val[j.val]? = some ins) (opcode : ins.opcode = 177#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {label : U32} (failArg : ins.args.val[0]? = some (.Label label)) (nonzero : label ≠ 0#u32) :
    label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  rw [opcode] at run
  reduce_at run
  obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e1, failed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e2, looped, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨e3, defined, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
  have same : a0 = .Label label := by
    obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
    have hh : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
    change ins.args.val[0]? = some a0 at hh
    rw [hh] at failArg
    exact Option.some.inj failArg
  subst same
  rw [LiftB0MapSite.def_arg_edges defined, loop52_edges looped]
  exact LiftB0BifTrampoline.fail_arg_label nonzero failed

/-! ## The site -/

/-- **`bs_create_bin`** (177). -/
theorem create_bin_opcode : OpcodeSites .binary 177 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨f, l, rfl, low, restEq, _⟩ := binary_lowered p.lowered family
  obtain ⟨fail, heap, live, unitWord, dstArg, items, segs, srcs, d, fl, args, segsDec, dDec, target, single⟩ :=
    lower_create_bin p.opcode low
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  have opcode : p.ins.opcode = 177#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
  obtain ⟨-, xNarrow, -⟩ := LiftCleanEntry.placed_layout p.setting p.shape.toPlainBytecode p.site
  obtain ⟨dst, names, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec xNarrow (p.below dstArg (by simp [args]))
  obtain ⟨xs, srcsRead⟩ := exec_reads_run p.fetched (ne_stuck_of_next moves)
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨run, skipZero⟩ := bit_loop_dispatch_parts (create := true) p.found
    (opcode.trans (by simp [LiftLiteral.bitLoopOpcode])) dispatch
  unfold bitLoop at run
  rw [if_pos rfl] at run
  obtain ⟨capacity, segments, values, readState, unit, groups, looped, body⟩ := create_parts p.found args run
  -- the lifter's walk of the segment list
  have derefVal : (alloc.vec.Vec.deref items).val = items.val := LiftB0Tuple.deref_val items
  have zeroVal : (0#usize : Usize).val = 0 := by simp
  obtain ⟨ds, ids, segmentsVal, valuesVal, walk⟩ := segments_of_loop p.site.sameModule
    (items := alloc.vec.Vec.deref items)
    (by rw [derefVal]; exact decoded_units real p.inModule p.inCode opcode (by simp [args]))
    (fun st fa endian signed fw decoded ran => flags_decoded p.setting p.site p.linked decoded ran)
    (items.val.length / 6) p.site.state _ _ 0#usize (by rw [derefVal, zeroVal]; omega) (by simp)
    (by rw [zeroVal, List.drop_zero, derefVal]; exact segsDec) looped
  have emptySegments : (alloc.vec.Vec.with_capacity ssa.BsSegment capacity).val = [] := by first | rfl | simp
  have emptyValues : (alloc.vec.Vec.new ssa.ValId).val = [] := by first | rfl | simp
  rw [emptySegments, List.nil_append] at segmentsVal
  rw [emptyValues, List.nil_append] at valuesVal
  try dsimp only at segmentsVal valuesVal
  subst segmentsVal valuesVal
  -- a linked row has a walk
  obtain ⟨tsegs, tops, walked⟩ : ∃ tsegs tops, ∀ (dsts : alloc.vec.Vec ssa.ValId) (fail : Option ssa.BlockId)
      (rowBody : LiftSsaExt.Block),
      lifted.lowerInstr (.ofProgram core) p.site.fn p.site.base p.site.entry.params.val
        (.Prim dsts (.BsCreateBin unit segments) values fail) (CoreToFullSsa.programLink core real.funTable) =
          some rowBody →
      createBinWithUtf segments.val (values.val.map (CoreToFullSsa.operand p.site.entry.params.val)) =
        some (tsegs, tops) := by
    cases split : createBinWithUtf segments.val
        (values.val.map (CoreToFullSsa.operand p.site.entry.params.val)) with
    | some r => exact ⟨r.1, r.2, fun _ _ _ _ => rfl⟩
    | none =>
      exact ⟨[], [], fun _ _ _ lowered => (LiftBitCreateRows.create_row_translated lowered fun names =>
        LiftBitCreateRows.create_operands_none names unit split (walk.no_walk _ split)).elim⟩
  obtain ⟨mono, grows, labels, tables⟩ := segments_grow walk p.site.active
  have itemsBelow : ∀ b ∈ (alloc.vec.Vec.deref items).val, RegisterItemBelow p.site.state.lay b := by
    rw [derefVal]
    exact p.below (.List items) (by simp [args])
  exact (LiftRecordFamily.fail_prim_site_rel (Good := fun tvs => BinPairs segs xs tsegs tvs)
    (top := .bsCreateBin tsegs) (tops := tops) edgeArgsRead p.setting p.shape.codeFits p.site p.uncaught p.stopAt
    p.within p.found (by rw [opcode]; decide) (by rw [opcode]; decide) dispatch skipZero
    (fun nonzero st e0 ran => create_edges p.found opcode ran (by simp [args]) nonzero)
    (fun _ => LabelNotTryBlock.site_label_not_try p.setting p.shape.codeFits p.shape.tries p.site p.found
      (by rw [opcode]; decide) (by rw [opcode]; decide) (by simp [args]))
    mono grows labels tables (arg_at (ins := p.ins) (k := 4#usize) (x := dstArg) (by simp [args])) names body
    dstRange aliasFree
    (fun dsts fail rowBody lowered =>
      (LiftBitCreateRows.rows_create_bin (walked _ _ _ lowered)).1 dsts fail rowBody lowered)
    (fun dsts new row rowBody found empty plain lowered =>
      (LiftBitCreateRows.rows_create_bin (walked _ _ _ lowered)).2 dsts new row rowBody found empty plain lowered)
    failCase p.fetched srcsRead
    (fun tvs pairs q same => create_agree runtime _ pairs same)
    (fun tvs _ q exc proc trace ran =>
      ran.elim (create_keeps q exc proc trace) (create_keeps q exc proc trace))
    (fun readRow rowAt later types lits ⟨_, _, _, lowered⟩ => by
      obtain ⟨ready, ran, done, reads, kept⟩ := segments_run p.setting p.site p.linked itemsBelow walk rowAt later
        types lits (ReadDone.start p.site) srcsRead (walked _ _ _ lowered)
      exact ⟨ready, [], ran, done, reads, kept⟩)
    (p.next restEq) p.agree.process (ne_stuck_of_next moves)).continuing

end BeamcProofs.Top.LiftBitCreateSite
