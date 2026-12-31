import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftMapDecode
import BeamcProofs.Top.LiftHeadReads
import BeamcProofs.Top.LiftBitGetSites

/-! # `put_map_assoc` (154) and `put_map_exact` (155) (G4 `map`)

The lifter reads the map, then the list of keys and values, and emits one primitive with a failure edge. The
operands are any the front end accepts, and the failure label may be `0`: then a failure raises
(`fail_prim_site_process`). Neither side changes the process (`put_map_agree`, `put_map_keeps`).
-/

namespace BeamcProofs.Top.LiftMapPutSite

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftMapDecode
open BeamcProofs.Top.LiftRecordFamily (OutcomeAgree)
open BeamcProofs.Top.LiftBitGetSites (RowsTo)
open BeamcProofs.Top.LiftBitReadSites (continue_intro)
open BeamcProofs.Top.LiftRecordFamilySites (dst_of_register arg_at failTarget_cases argInRange_of_item)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private primitiveBlock from BeamcProofs.Sim.BeamToSsa.LiftSsaExt
open private mapPutMany mapGet evalIndependent from BeamcProofs.Spec.FullPrim
open private mapPut lift_map_put_eq from BeamcProofs.Sim.BeamToSsa.LiftRelocData
open private extend_from_slice_valId_val from BeamcProofs.Opt.Extracted.UnboxFloatsVerifyBridge

set_option maxHeartbeats 2000000

variable {World : Type}

/-- The lifted operation of a map update. -/
def putOp : Bool → ssa.PrimOp
  | true => .MapPutExact
  | false => .MapPutAssoc

/-! ## The primitive on two processes -/

theorem put_many_agree {exact : Bool} {p q : Process World} (same : { p with reds := 0 } = { q with reds := 0 }) :
    ∀ (entries : List (FullVal × FullVal)) (args : List FullVal),
      OutcomeAgree 1 (mapPutMany exact p entries args) (mapPutMany exact q entries args)
  | entries, [] => by
    simp only [mapPutMany]
    exact .values _ _ _ rfl same
  | _, [_] => by
    simp only [mapPutMany]
    exact .malformed
  | entries, key :: value :: rest => by
    simp only [mapPutMany]
    split
    · exact .failed _ _ _ same
    · exact put_many_agree same _ rest

theorem put_many_keeps {exact : Bool} {q proc : Process World} {exc : Exception} {trace : Trace} :
    ∀ {entries : List (FullVal × FullVal)} {args : List FullVal},
      mapPutMany exact q entries args = .failed exc proc trace → proc = q
  | _, [], run => by simp [mapPutMany] at run
  | _, [_], run => by simp [mapPutMany] at run
  | _, _ :: _ :: _, run => by
    simp only [mapPutMany] at run
    split at run
    · cases run
      rfl
    · exact put_many_keeps run

/-- A map update depends on neither the process nor its reduction count. -/
theorem put_map_agree (runtime : Runtime World) (caller : Nat) (exact : Bool) (x : FullVal) (xs : List FullVal)
    {p q : Process World} (same : { p with reds := 0 } = { q with reds := 0 }) :
    OutcomeAgree 1 ((putPrim exact).eval runtime caller p (x :: xs))
      ((putPrim exact).eval runtime caller q (x :: xs)) := by
  cases exact <;> cases x
  all_goals simp only [putPrim, Prim.eval, evalIndependent]
  all_goals first
    | exact .failed _ _ _ same
    | exact put_many_agree same _ _

theorem put_map_keeps {runtime : Runtime World} {caller : Nat} {exact : Bool} {x : FullVal} {xs : List FullVal}
    (q : Process World) (exc : Exception) (proc : Process World) (trace : Trace)
    (run : (putPrim exact).eval runtime caller q (x :: xs) = .failed exc proc trace) : proc = q := by
  cases exact <;> cases x
  all_goals simp only [putPrim, Prim.eval, evalIndependent] at run
  all_goals first
    | exact put_many_keeps run
    | (cases run; rfl)

/-! ## The linked row -/

/-- A map update row lowers to the reference map update, in both target programs. A caught row exists only in the
extended one (`noRef`). -/
theorem rows_put_map {program : LiftSsaExt.Program} {core : ssa.SsaProgram} {f : ssa.SsaFunction} {base : Nat}
    {entry : List ssa.ValId} {link : Option CoreToFullSsa.FunIndexTable}
    (noRef : ∀ old, program = .reference old → ∀ edge handler,
      LiftSsaExt.exceptionTarget f base edge = some handler → False) (exact : Bool) :
    RowsTo program core f base entry link (putOp exact) (putPrim exact) := by
  cases exact
  all_goals
    simp only [putOp, putPrim]
    intro argsV dsts
    refine ⟨fun fail rowBody lowered => ⟨fun hf => ?_, fun edge handler hf caught => ?_⟩,
      fun new row rowBody found empty plain lowered => ?_⟩
    · subst hf
      cases program with
      | reference old =>
        simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim,
          CoreToFullSsa.Internal.continuation] at lowered
        subst lowered
        exact .reference _ _ _ _
      | extended tables code =>
        simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr,
          CoreToFullSsa.prim, CoreToFullSsa.Internal.continuation, primitiveBlock, LiftSsaExt.rawFailure] at lowered
        subst lowered
        exact .reference _ _ _ _
    · subst hf
      cases program with
      | reference old => exact (noRef old rfl edge handler caught).elim
      | extended tables code =>
        cases hc : CoreToFullSsa.Internal.continuation f base (some edge) with
        | none =>
          simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr,
            CoreToFullSsa.prim, LiftSsaExt.prim, hc] at lowered
        | some a =>
          simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, LiftSsaExt.callEdge, CoreToFullSsa.instr,
            CoreToFullSsa.prim, hc, LiftSsaExt.rawFailure] at lowered
          subst lowered
          simp [primitiveBlock, caught]
    · have next := LiftSsaExt.continuation_some (base := base) found empty
      cases program with
      | reference old =>
        simp [LiftSsaExt.Program.lowerInstr, CoreToFullSsa.instr, CoreToFullSsa.prim, next] at lowered
        exact lowered.symm
      | extended tables code =>
        simp [LiftSsaExt.Program.lowerInstr, LiftSsaExt.instr, CoreToFullSsa.instr, CoreToFullSsa.prim,
          primitiveBlock, LiftSsaExt.rawFailure, LiftSsaExt.callEdge, next, plain] at lowered
        exact lowered.symm

/-! ## The lifter's steps -/

/-- The parts of a map update: the map and list reads, then the failure edge and the primitive. -/
theorem put_map_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {index : Usize}
    {exact : Bool} {fail map : beam.BeamArg} {changes : alloc.vec.Vec beam.BeamArg}
    (failIs : Slice.index_usize operands 0#usize = ok fail) (mapIs : Slice.index_usize operands 1#usize = ok map)
    (listIs : Slice.index_usize operands 4#usize = ok (.List changes))
    (run : mapPut input operands exact index st = ok (.Ok (), after)) :
    ∃ (v : ssa.ValId) (mid : FnLift) (vs : alloc.vec.Vec ssa.ValId) (readState : FnLift)
      (args : alloc.vec.Vec ssa.ValId),
      FnLift.read st input map index = ok (.Ok v, mid) ∧
      FnLift.read_list mid input changes.deref index = ok (.Ok vs, readState) ∧
      args.val = v :: vs.val ∧
      LiftLiteral.continueLift (FnLift.fail_edge readState input fail index)
        (fun edge ready => LiftLiteral.primitiveWrite ready input operands 2#usize (putOp exact) args edge index) =
          ok (.Ok (), after) := by
  unfold mapPut at run
  obtain ⟨_, mapAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective (mapIs.symm.trans mapAt)
  obtain ⟨v, mid, headRun, run⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨_, listAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective (listIs.symm.trans listAt)
  obtain ⟨_, listed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective ((LiftB0Tuple.list_of_list changes).symm.trans listed)
  obtain ⟨vs, readState, listRun, run⟩ := LiftLiteral.lift_continue_success run
  obtain ⟨args, extended, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, failAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain rfl := Result.ok_injective (failIs.symm.trans failAt)
  obtain ⟨edge, ready, failRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold LiftLiteral.constructWrite at run
  obtain ⟨⟨d, allocated⟩, fresh, run⟩ := (bind_eq_ok _ _ _).mp run
  try simp only [uncurry_apply_pair] at run
  obtain ⟨row, made, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨next, emitted, run⟩ := (bind_eq_ok _ _ _).mp run
  have made' : ssa.lift.result_primitive d (putOp exact) args edge = ok row := by
    cases exact <;>
      simpa only [ssa.lift.map_put_instr, putOp, Bool.false_eq_true, ite_true, ite_false, bind_ok] using made
  refine ⟨v, mid, vs, readState, args, headRun, listRun, extend_from_slice_valId_val extended,
    continue_intro failRun ?_⟩
  simp only [LiftLiteral.primitiveWrite, FnLift.prim1, fresh, bind_ok, uncurry_apply_pair, made', emitted]
  exact run

theorem loop53_edges {self : FnLift} {e e' : BeamcCore.Lift.ssa.lift.Eff} {l : Slice beam.BeamArg}
    {k : Usize} (run : FnLift.effect_of_loop53 self e l k = ok e') : e'.edges = e.edges := by
  unfold FnLift.effect_of_loop53 at run
  exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0TypeTests.slice_step_edges (by
    try simp only [uncurry_apply_pair] at h; unfold FnLift.effect_of_loop53.body at h; exact h)) run

theorem loop54_edges {self : FnLift} {e e' : BeamcCore.Lift.ssa.lift.Eff} {l : Slice beam.BeamArg}
    {k : Usize} (run : FnLift.effect_of_loop54 self e l k = ok e') : e'.edges = e.edges := by
  unfold FnLift.effect_of_loop54 at run
  exact LiftB0Arms.loop_edges (fun ⟨_, _⟩ _ h => LiftB0TypeTests.slice_step_edges (by
    try simp only [uncurry_apply_pair] at h; unfold FnLift.effect_of_loop54.body at h; exact h)) run

/-- The `effect_of` of a map update lists its failure label. -/
theorem put_map_edges {s : FnLift} {input : LiftInput} {j : Usize} {ins : beam.BeamInstr} {exact : Bool}
    (atIndex : input.m.code.val[j.val]? = some ins) (isPut : ins.opcode = if exact then 155#u16 else 154#u16)
    {e0 : BeamcCore.Lift.ssa.lift.Eff} (run : FnLift.effect_of s input j = ok (.Ok e0))
    {label : U32} (failArg : ins.args.val[0]? = some (.Label label)) (nonzero : label ≠ 0#u32) :
    label ∈ e0.edges.val := by
  unfold FnLift.effect_of at run
  rw [LiftRegisters.indexed_of_getElem? _ _ _ atIndex, bind_ok] at run
  obtain ⟨e, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases exact
  all_goals
    simp only [Bool.false_eq_true, ite_true, ite_false] at isPut
    rw [isPut] at run
    reduce_at run
    obtain ⟨a0, a0At, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e1, failed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e2, used, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e3, looped, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨e4, defined, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := core.result.Result.Ok.inj (Result.ok_injective run)
    have same : a0 = .Label label := by
      obtain ⟨inside, a0Val⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ a0At
      have hh : ins.args.val[(0#usize).val]? = some a0 := by rw [List.getElem?_eq_getElem inside, a0Val]
      change ins.args.val[0]? = some a0 at hh
      rw [hh] at failArg
      exact Option.some.inj failArg
    subst same
    have kept : e3.edges = e2.edges := by
      first
        | exact loop53_edges looped
        | exact loop54_edges looped
    rw [LiftB0MapSite.def_arg_edges defined, kept, LiftB0MapSite.use_arg_edges used]
    exact LiftB0BifTrampoline.fail_arg_label nonzero failed

/-! ## The site -/

theorem put_code (exact : Bool) :
    (if exact then 155 else 154 : Nat) = (if exact then 155#u16 else 154#u16 : U16).val := by
  cases exact <;> rfl

/-- A map update is neither a handler instruction, a BIF, `try` nor `jump`. -/
theorem put_plain (exact : Bool) :
    LiftEffectFields.handlerOpcode (if exact then 155#u16 else 154#u16) = false ∧
      LiftBifFields.bifOpcode (if exact then 155#u16 else 154#u16) = false ∧
      (if exact then 155 else 154 : Nat) ≠ 104 ∧ (if exact then 155 else 154 : Nat) ≠ 61 := by
  cases exact <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- **`put_map_assoc`** (154) and **`put_map_exact`** (155). -/
theorem put_map_opcode (exact : Bool) : OpcodeRuns .map (if exact then 155 else 154) := by
  intro World runtime core _ real lifted folded entry s t instruction p family notStuck
  obtain ⟨f, l, rfl, low, restEq, _⟩ := map_lowered p.lowered family
  obtain ⟨fail, mapArg, dstArg, live, changes, sm, srcs, d, fl, args, mapDec, listDec, dDec, target, single⟩ :=
    lower_put_map p.opcode low
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  have opcode : p.ins.opcode = if exact then 155#u16 else 154#u16 :=
    UScalar.eq_of_val_eq (p.opcode.trans (put_code exact))
  obtain ⟨other, noBif, notTry, notJump⟩ := put_plain exact
  obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
  obtain ⟨-, xNarrow, -⟩ := LiftCleanEntry.placed_layout p.setting p.shape.toPlainBytecode p.site
  obtain ⟨dst, names, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec xNarrow (p.below dstArg (by simp [args]))
  obtain ⟨values, srcsRead⟩ := exec_reads_run p.fetched notStuck
  have split := srcsRead
  rw [List.mapM_cons] at split
  obtain ⟨x, headRead, split⟩ := Option.bind_eq_some_iff.mp split
  obtain ⟨xs, listRead, split⟩ := Option.bind_eq_some_iff.mp split
  obtain rfl := Option.some.inj split
  have changesVal : (alloc.vec.Vec.deref changes).val = changes.val := LiftB0Tuple.deref_val changes
  have itemsRange : ∀ a ∈ (alloc.vec.Vec.deref changes).val, ArgInRange p.site.state a := by
    rw [changesVal]
    intro a member
    exact argInRange_of_item (p.below (.List changes) (by simp [args]) a member)
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨mapped, skipZero⟩ := LiftLiteral.data_dispatch_parts (kind := .putMap exact) p.found opcode dispatch
  obtain ⟨v, mid, vs, readState, ids, headRun, listRun, idsVal, body⟩ := put_map_parts
    (arg_at (ins := p.ins) (k := 0#usize) (x := .Label label) (by simp [args]))
    (arg_at (ins := p.ins) (k := 1#usize) (x := mapArg) (by simp [args]))
    (arg_at (ins := p.ins) (k := 4#usize) (x := .List changes) (by simp [args]))
    ((lift_map_put_eq _ _ _ _ exact).symm.trans mapped)
  obtain ⟨headMono, listMono⟩ := head_list_mono headRun listRun p.site.active
  have located := LiftSsaExt.module_function_at_of_callee (uniqueIds core real) p.site.linked
  have row := rows_put_map (program := lifted) (core := core) (f := p.site.fn) (base := p.site.base)
    (entry := p.site.entry.params.val) (link := real.funTable)
    (fun old same _ _ caught => LiftSsaExt.reference_no_handler (same ▸ p.setting.links)
      p.site.lifted.installed located caught) exact
  exact (LiftRecordFamily.fail_prim_site_process edgeArgsRead p.setting p.shape.codeFits p.site p.uncaught p.stopAt
    p.within p.found (by rw [opcode]; exact other) (by rw [opcode]; exact noBif) dispatch skipZero
    (fun nonzero st e0 ran => put_map_edges p.found opcode ran (by simp [args]) nonzero)
    (fun _ => LabelNotTryBlock.site_label_not_try p.setting p.shape.codeFits p.shape.tries p.site p.found
      (by rw [p.opcode]; exact notTry) (by rw [p.opcode]; exact notJump) (by simp [args]))
    (headMono.trans listMono)
    (LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read_list _ _ _ _
      (LiftEmissionGrowth.Worker.read _ _ _ _ held _ headRun).2.1 _ listRun).1)
    ((congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read_list _ _ _ _ _ listRun)).trans
      (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ headRun)))
    ((LiftEmissionEffects.Worker.read_list _ _ _ _ _ listRun).trans
      (LiftEmissionEffects.Worker.read _ _ _ _ _ headRun))
    (arg_at (ins := p.ins) (k := 2#usize) (x := dstArg) (by simp [args])) names body dstRange aliasFree
    (fun dsts => (row _ dsts).1) (fun dsts => (row _ dsts).2) failCase p.fetched srcsRead
    (fun q same => put_map_agree runtime _ exact x xs same)
    (fun q exc proc trace ran => put_map_keeps q exc proc trace ran)
    (fun readRow rowAt later types lits => by
      obtain ⟨ready, ran, done, read, kept⟩ := head_list_reads (runtime := runtime) p.site p.setting.links
        (uniqueIds core real) p.site.lifted.rows headRun listRun mapDec headRead (p.inRange (by simp [args]))
        (by rw [changesVal]; exact listDec) listRead itemsRange p.linked rowAt later types lits
      exact ⟨ready, [], ran, done, by rw [idsVal]; exact read, kept⟩)
    (p.next restEq) p.agree.process notStuck).continuing

end BeamcProofs.Top.LiftMapPutSite
