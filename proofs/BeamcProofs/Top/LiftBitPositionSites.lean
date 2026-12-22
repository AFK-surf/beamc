import Batteries.Tactic.OpenPrivate
import BeamcProofs.Top.LiftBitGetSites
import BeamcProofs.Top.LiftFreeSite

/-! # The match-context instructions without a failure edge, and `bs_start_match4` (G4 `binary`)

* `get_position_opcode`: `bs_get_tail` (165) and `bs_get_position` (167);
* `set_position_opcode`: `bs_set_position` (168);
* `start_match4_opcode`: `bs_start_match4` (170), with a label as `bs_start_match3`, with `no_fail` or `resume` as a
  row without an edge.

The source primitives without a label are defined on a live match context alone, so a source that steps returns.
-/

namespace BeamcProofs.Top.LiftBitPositionSites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Sim.BeamToSsa.LiftLiteral (bitstringOpcode oneValue twoValues)
open BeamcProofs.Sim.BeamToSsa.LiftSelectEdges
open BeamcProofs.Top.LiftHopGeneric
open BeamcProofs.Top.LiftExecOutcome
open BeamcProofs.Top.LiftReadPrefix
open BeamcProofs.Top.LiftOpcodeSites
open BeamcProofs.Top.LiftBitDecode
open BeamcProofs.Top.LiftBitReadSites (continue_intro context_reads)
open BeamcProofs.Top.LiftBitFloatSite (two_reads argInRange_of_lay)
open BeamcProofs.Top.LiftBitReadPrims (heap_of_same set_heap_same)
open BeamcProofs.Top.LiftRecordFamilySites (dst_of_register arg_at failTarget_cases read_one)
open BeamcProofs.Top.LiftBitGetSites (start_edges rows_start_match start_match_agree start_match_keeps)
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok)

open private getCtx evalIndependent from BeamcProofs.Spec.FullPrim
open private bitstringBody readBitOperand emitBitPrimitive getBitPosition setBitPosition startBitMatch
  startBitOperands startWithValue bitstring_dispatch_parts from BeamcProofs.Sim.BeamToSsa.LiftRelocBitstring

set_option maxHeartbeats 2000000

variable {World : Type}

/-! ## The primitives -/

/-- The match context a value names is the same in processes that differ in the reduction count only. -/
theorem ctx_of_same {p q : Process World} (same : { p with reds := 0 } = { q with reds := 0 }) (value : FullVal) :
    getCtx q value = getCtx p value := by
  cases value <;> simp [getCtx, heap_of_same same]

/-- `bs_get_tail` and `bs_get_position` where they are defined: one result, the process kept. -/
theorem get_position_values {runtime : Runtime World} {caller : Nat} {p : Process World} {value : FullVal}
    (tail : Bool)
    (safe : (if tail then Prim.bsGetTail else .bsGetPosition).eval runtime caller p [value] ≠ .malformed) :
    ∃ result, (if tail then Prim.bsGetTail else .bsGetPosition).eval runtime caller p [value] =
        .values [result] p [] ∧
      ∀ q : Process World, { p with reds := 0 } = { q with reds := 0 } →
        (if tail then Prim.bsGetTail else .bsGetPosition).eval runtime caller q [value] = .values [result] q [] := by
  cases tail
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte, Prim.eval, evalIndependent] at safe ⊢
    cases found : getCtx p value with
    | none => rw [found] at safe; exact absurd rfl safe
    | some pair =>
      refine ⟨_, rfl, fun q same => ?_⟩
      rw [ctx_of_same same, found]

/-- `bs_set_position` where it is defined: no result, the same context moved on both sides. -/
theorem set_position_values {runtime : Runtime World} {caller : Nat} {p : Process World} {value pos : FullVal}
    (safe : Prim.bsSetPosition.eval runtime caller p [value, pos] ≠ .malformed) :
    ∃ p', Prim.bsSetPosition.eval runtime caller p [value, pos] = .values [] p' [] ∧
      ∀ q : Process World, { p with reds := 0 } = { q with reds := 0 } →
        ∃ q', Prim.bsSetPosition.eval runtime caller q [value, pos] = .values [] q' [] ∧
          ({ p' with reds := 0 } : Process World) = { q' with reds := 0 } := by
  cases pos
  case int position =>
    simp only [Prim.eval, evalIndependent] at safe ⊢
    cases found : getCtx p value with
    | none => rw [found] at safe; exact absurd rfl safe
    | some pair =>
      obtain ⟨address, ctx⟩ := pair
      rw [found] at safe
      dsimp only at safe ⊢
      by_cases negative : position < 0
      · rw [if_pos negative] at safe; exact absurd rfl safe
      rw [if_neg negative] at safe ⊢
      cases moved : ctx.seek position.toNat with
      | none => rw [moved] at safe; exact absurd rfl safe
      | some next =>
        refine ⟨_, rfl, fun q same =>
          ⟨{ q with heap := q.heap.set! address next }, ?_, set_heap_same same address next⟩⟩
        rw [ctx_of_same same, found]
        dsimp only
        rw [if_neg negative, moved]
  all_goals
    exfalso
    apply safe
    simp only [Prim.eval, evalIndependent]

/-- `bs_start_match4` with `no_fail` or `resume` where it is defined: what `bs_start_match3` returns, on both sides. -/
theorem start_no_fail_values {runtime : Runtime World} {caller : Nat} {p : Process World} {value : FullVal}
    (safe : Prim.bsStartMatchNoFail.eval runtime caller p [value] ≠ .malformed) :
    ∃ result p', Prim.bsStartMatchNoFail.eval runtime caller p [value] = .values [result] p' [] ∧
      ∀ q : Process World, { p with reds := 0 } = { q with reds := 0 } →
        ∃ q', Prim.bsStartMatch.eval runtime caller q [value] = .values [result] q' [] ∧
          ({ p' with reds := 0 } : Process World) = { q' with reds := 0 } := by
  cases value
  case bitstring slice =>
    refine ⟨.matchCtx p.heap.size, { p with heap := p.heap.push ⟨slice, 0⟩ }, ?_, fun q same =>
      ⟨{ q with heap := q.heap.push ⟨slice, 0⟩ }, ?_, ?_⟩⟩
    · simp only [Prim.eval, evalIndependent]
    · simp only [Prim.eval, evalIndependent]
      rw [heap_of_same same]
    · rw [← heap_of_same same]
      exact congrArg (fun r : Process World => { r with heap := p.heap.push ⟨slice, 0⟩ }) same
  all_goals
    simp only [Prim.eval, evalIndependent] at safe ⊢
    split at safe
    · rename_i live
      rw [if_pos live]
      refine ⟨_, _, rfl, fun q same => ⟨q, ?_, same⟩⟩
      rw [ctx_of_same same, if_pos live]
    · exact absurd rfl safe

/-! ## The lifter's steps -/

/-- The parts of `bs_get_tail` and `bs_get_position`: the context read, then the primitive without an edge. -/
theorem get_position_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {index : Usize}
    {tail : Bool} (run : bitstringBody (.getPosition tail) st input operands index = ok (.Ok (), after)) :
    ∃ (container : beam.BeamArg) (v : ssa.ValId) (ready : FnLift),
      Slice.index_usize operands 0#usize = ok container ∧
      FnLift.read st input container index = ok (.Ok v, ready) ∧
      LiftLiteral.primitiveWrite ready input operands 1#usize
        (if tail then .BsGetTail else .BsGetPosition) (oneValue v) none index = ok (.Ok (), after) := by
  simp only [bitstringBody] at run
  unfold getBitPosition at run
  obtain ⟨v, ready, readRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold readBitOperand at readRun
  obtain ⟨container, cAt, readRun⟩ := (bind_eq_ok _ _ _).mp readRun
  exact ⟨container, v, ready, cAt, readRun, run⟩

/-- The parts of `bs_set_position`: the context and position reads, then the primitive without an edge. -/
theorem set_position_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {index : Usize}
    (run : bitstringBody .setPosition st input operands index = ok (.Ok (), after)) :
    ∃ (container pos : beam.BeamArg) (v w : ssa.ValId) (mid ready : FnLift),
      Slice.index_usize operands 0#usize = ok container ∧
      Slice.index_usize operands 1#usize = ok pos ∧
      FnLift.read st input container index = ok (.Ok v, mid) ∧
      FnLift.read mid input pos index = ok (.Ok w, ready) ∧
      FnLift.prim0 ready .BsSetPosition (twoValues v w) none = ok after := by
  simp only [bitstringBody] at run
  unfold setBitPosition at run
  obtain ⟨v, mid, readRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold readBitOperand at readRun
  obtain ⟨container, cAt, readRun⟩ := (bind_eq_ok _ _ _).mp readRun
  obtain ⟨w, ready, posRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold readBitOperand at posRun
  obtain ⟨pos, pAt, posRun⟩ := (bind_eq_ok _ _ _).mp posRun
  unfold emitBitPrimitive at run
  dsimp only at run
  obtain ⟨final, primRun, finished⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective finished)
  exact ⟨container, pos, v, w, mid, ready, cAt, pAt, readRun, posRun, primRun⟩

/-- The parts of `bs_start_match4` with a failure label: the subject read, then the failure edge and the primitive. -/
theorem start4_label_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {index : Usize}
    {label : U32} (failAt : Slice.index_usize operands 0#usize = ok (.Label label))
    (run : bitstringBody (.start true) st input operands index = ok (.Ok (), after)) :
    ∃ (source : beam.BeamArg) (v : ssa.ValId) (ready : FnLift),
      Slice.index_usize operands 2#usize = ok source ∧
      FnLift.read st input source index = ok (.Ok v, ready) ∧
      LiftLiteral.continueLift (FnLift.fail_edge ready input (.Label label) index)
        (fun edge ready' => LiftLiteral.primitiveWrite ready' input operands 3#usize .BsStartMatch (oneValue v) edge
          index) = ok (.Ok (), after) := by
  simp only [bitstringBody] at run
  unfold startBitMatch startBitOperands at run
  simp only [failAt, bind_ok, ite_true, Std.bind_assoc] at run
  obtain ⟨source, sAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dest, dAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, ready, readRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold startWithValue at run
  dsimp only at run
  obtain ⟨edge, post, failRun, run⟩ := LiftLiteral.lift_continue_success run
  refine ⟨source, v, ready, sAt, readRun, continue_intro failRun ?_⟩
  simpa only [LiftLiteral.primitiveWrite, LiftLiteral.writeResult, dAt, bind_ok] using run

/-- The parts of `bs_start_match4` with `no_fail` or `resume`: the subject read, then the primitive without an edge. -/
theorem start4_atom_parts {st after : FnLift} {input : LiftInput} {operands : Slice beam.BeamArg} {index : Usize}
    {name : U32} (failAt : Slice.index_usize operands 0#usize = ok (.Atom name))
    (run : bitstringBody (.start true) st input operands index = ok (.Ok (), after)) :
    ∃ (source : beam.BeamArg) (v : ssa.ValId) (ready : FnLift),
      Slice.index_usize operands 2#usize = ok source ∧
      FnLift.read st input source index = ok (.Ok v, ready) ∧
      LiftLiteral.primitiveWrite ready input operands 3#usize .BsStartMatch (oneValue v) none index =
        ok (.Ok (), after) := by
  simp only [bitstringBody] at run
  unfold startBitMatch startBitOperands at run
  simp only [failAt, bind_ok, ite_true, Std.bind_assoc] at run
  obtain ⟨source, sAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨dest, dAt, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨v, ready, readRun, run⟩ := LiftLiteral.lift_continue_success run
  unfold startWithValue at run
  dsimp only at run
  refine ⟨source, v, ready, sAt, readRun, ?_⟩
  simpa only [LiftLiteral.primitiveWrite, LiftLiteral.writeResult, dAt, bind_ok] using run

/-! ## The sites -/

/-- **`bs_get_tail`** (165) and **`bs_get_position`** (167). -/
theorem get_position_opcode (tail : Bool) : OpcodeSites .binary (if tail then 165 else 167) := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨f, l, rfl, low, restEq, _⟩ := binary_lowered p.lowered family
  obtain ⟨ms, dstArg, live, sv, d, args, msDec, dDec, single⟩ := lower_get_position tail p.opcode low
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  have opcode : p.ins.opcode = bitstringOpcode (.getPosition tail) :=
    UScalar.eq_of_val_eq (by rw [p.opcode]; cases tail <;> rfl)
  obtain ⟨-, xNarrow, -⟩ := LiftCleanEntry.placed_layout p.setting p.shape.toPlainBytecode p.site
  obtain ⟨dst, names, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec xNarrow (p.below dstArg (by simp [args]))
  obtain ⟨x, value⟩ := read_one p.fetched (ne_stuck_of_next moves)
  have srcsRead : [sv].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by
    rw [List.mapM_cons, value]; rfl
  obtain ⟨result, eval, target⟩ := get_position_values tail
    (LiftRecordFamily.not_malformed_of_step_at p.fetched srcsRead (ne_stuck_of_next moves))
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨run, skipZero⟩ := bitstring_dispatch_parts (kind := .getPosition tail) p.found opcode dispatch
  obtain ⟨container, v, readState, cAt, readRun, body⟩ := get_position_parts run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 0#usize) (x := ms) (by simp [args])).symm.trans cAt)
  refine (LiftFreeSite.free_prim_site p.setting p.site p.stopAt p.within dispatch skipZero
    (read_mono readRun p.site.active) (arg_at (ins := p.ins) (k := 1#usize) (x := dstArg) (by simp [args])) names
    body dstRange aliasFree (fun dsts => ?_) p.fetched srcsRead eval (fun q same => ⟨q, target q same, same⟩)
    (fun row at_ later types lits => ?_) (p.next restEq) p.agree.process).continuing
  · cases tail <;> exact LiftSsaExt.Program.lower_reference rfl rfl
  · obtain ⟨ready, events, setup, done, read, _⟩ := context_reads p.setting p.site p.linked readRun
      (p.inRange (by simp [args])) msDec value row at_ later types lits
    exact ⟨ready, events, setup, done, read⟩

/-- **`bs_set_position`** (168). -/
theorem set_position_opcode : OpcodeSites .binary 168 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨f, l, rfl, low, restEq, _⟩ := binary_lowered p.lowered family
  obtain ⟨ms, posArg, sv, posSrc, args, msDec, posDec, single⟩ := lower_set_position p.opcode low
  obtain ⟨rfl, rfl⟩ := List.cons.inj single
  have opcode : p.ins.opcode = 168#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
  obtain ⟨x, y, value, posValue, srcsRead⟩ := LiftTestOpcodes.two_run p.fetched (ne_stuck_of_next moves)
  obtain ⟨p', eval, target⟩ := set_position_values
    (LiftRecordFamily.not_malformed_of_step_at p.fetched srcsRead (ne_stuck_of_next moves))
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨run, skipZero⟩ := bitstring_dispatch_parts (kind := .setPosition) p.found opcode dispatch
  obtain ⟨container, pos, v, w, mid, readState, cAt, pAt, readRun, posRun, body⟩ := set_position_parts run
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 0#usize) (x := ms) (by simp [args])).symm.trans cAt)
  obtain rfl := Result.ok_injective
    ((arg_at (ins := p.ins) (k := 1#usize) (x := posArg) (by simp [args])).symm.trans pAt)
  have firstMono := read_mono readRun p.site.active
  have posMono := read_mono posRun (firstMono.fields.2.2.1.trans p.site.active)
  refine (LiftFreeSite.free_effect_site p.setting p.site p.stopAt p.within dispatch skipZero
    (firstMono.trans posMono) body (fun dsts => LiftSsaExt.Program.lower_reference rfl rfl) p.fetched srcsRead eval
    target (fun row at_ later types lits => ?_) (p.next restEq) p.agree.process).continuing
  obtain ⟨ready, events, setup, done, read, _⟩ := two_reads p.setting p.site p.linked readRun posRun
    (p.inRange (by simp [args])) (argInRange_of_lay firstMono.fields.2.1 (p.inRange (by simp [args]))) msDec value
    posDec posValue row at_ later types lits
  exact ⟨ready, events, setup, done, read⟩

/-- **`bs_start_match4`** (170). -/
theorem start_match4_opcode : OpcodeSites .binary 170 := by
  intro World runtime core _ real lifted folded entry s t s' events instruction p family moves
  obtain ⟨f, l, rfl, low, restEq, _⟩ := binary_lowered p.lowered family
  obtain ⟨fail, live, src, dstArg, sv, d, args, srcDec, dDec, form⟩ := lower_start_match4 p.opcode low
  have opcode : p.ins.opcode = 170#u16 := UScalar.eq_of_val_eq (by rw [p.opcode]; rfl)
  obtain ⟨-, xNarrow, -⟩ := LiftCleanEntry.placed_layout p.setting p.shape.toPlainBytecode p.site
  obtain ⟨dst, names, rfl, dstRange, aliasFree⟩ :=
    dst_of_register dDec xNarrow (p.below dstArg (by simp [args]))
  obtain ⟨skip, after, dispatch⟩ := p.site.lifted.emitsIn_dispatch p.site.emission p.site.active p.stopAt p.within
  obtain ⟨run, skipZero⟩ := bitstring_dispatch_parts (kind := .start true) p.found
    (opcode.trans (by simp [bitstringOpcode])) dispatch
  rcases form with ⟨name, rfl, single⟩ | ⟨fl, target, single⟩
  · -- `no_fail` or `resume`: no edge
    obtain ⟨rfl, rfl⟩ := List.cons.inj single
    obtain ⟨x, value⟩ := read_one p.fetched (ne_stuck_of_next moves)
    have srcsRead : [sv].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by
      rw [List.mapM_cons, value]; rfl
    obtain ⟨result, p', eval, target⟩ := start_no_fail_values
      (LiftRecordFamily.not_malformed_of_step_at p.fetched srcsRead (ne_stuck_of_next moves))
    obtain ⟨source, v, readState, sAt, readRun, body⟩ := start4_atom_parts
      (arg_at (ins := p.ins) (k := 0#usize) (x := .Atom name) (by simp [args])) run
    obtain rfl := Result.ok_injective
      ((arg_at (ins := p.ins) (k := 2#usize) (x := src) (by simp [args])).symm.trans sAt)
    refine (LiftFreeSite.free_prim_site p.setting p.site p.stopAt p.within dispatch skipZero
      (read_mono readRun p.site.active) (arg_at (ins := p.ins) (k := 3#usize) (x := dstArg) (by simp [args])) names
      body dstRange aliasFree (fun dsts => LiftSsaExt.Program.lower_reference rfl rfl) p.fetched srcsRead eval target
      (fun row at_ later types lits => ?_) (p.next restEq) p.agree.process).continuing
    obtain ⟨ready, events, setup, done, read, _⟩ := context_reads p.setting p.site p.linked readRun
      (p.inRange (by simp [args])) srcDec value row at_ later types lits
    exact ⟨ready, events, setup, done, read⟩
  · -- a failure label, as `bs_start_match3`
    obtain ⟨rfl, rfl⟩ := List.cons.inj single
    obtain ⟨label, rfl, failCase⟩ := failTarget_cases target
    obtain ⟨x, value⟩ := read_one p.fetched (ne_stuck_of_next moves)
    have srcsRead : [sv].mapM (FullBeam.Src.read s.frame.regs) = some [x] := by
      rw [List.mapM_cons, value]; rfl
    obtain ⟨source, v, readState, sAt, readRun, body⟩ := start4_label_parts
      (arg_at (ins := p.ins) (k := 0#usize) (x := .Label label) (by simp [args])) run
    obtain rfl := Result.ok_injective
      ((arg_at (ins := p.ins) (k := 2#usize) (x := src) (by simp [args])).symm.trans sAt)
    have located := LiftSsaExt.module_function_at_of_callee (uniqueIds core real) p.site.linked
    have row := rows_start_match (program := lifted) (core := core) (f := p.site.fn) (base := p.site.base)
      (entry := p.site.entry.params.val) (link := real.funTable)
      (fun old same _ _ caught => LiftSsaExt.reference_no_handler (same ▸ p.setting.links)
        p.site.lifted.installed located caught)
    exact (LiftRecordFamily.fail_prim_site_process edgeArgsRead p.setting p.shape.codeFits p.site p.uncaught p.stopAt
      p.within p.found (by rw [opcode]; decide) (by rw [opcode]; decide) dispatch skipZero
      (fun nonzero st e0 ran => start_edges p.found (.inr opcode) ran (by simp [args]) nonzero)
      (fun _ => LabelNotTryBlock.site_label_not_try p.setting p.shape.codeFits p.shape.tries p.site p.found
        (by rw [opcode]; decide) (by rw [opcode]; decide) (by simp [args]))
      (read_mono readRun p.site.active)
      (LiftEmissionGrowth.grows_of_keeps fun _ held => (LiftEmissionGrowth.Worker.read _ _ _ _ held _ readRun).2.1)
      (congrArg (fun x => x.2.2.1) (LiftBoundsFields.Worker.read _ _ _ _ _ readRun))
      (LiftEmissionEffects.Worker.read _ _ _ _ _ readRun)
      (arg_at (ins := p.ins) (k := 3#usize) (x := dstArg) (by simp [args])) names body dstRange aliasFree
      (fun dsts => (row _ dsts).1) (fun dsts => (row _ dsts).2) failCase p.fetched srcsRead
      (fun q same => start_match_agree runtime _ x same)
      (fun q exc proc trace ran => start_match_keeps q exc proc trace ran)
      (context_reads p.setting p.site p.linked readRun (p.inRange (by simp [args])) srcDec value)
      (p.next restEq) p.agree.process (ne_stuck_of_next moves)).continuing

end BeamcProofs.Top.LiftBitPositionSites
