import BeamcProofs.Top.LiftAdmitPlacedFun
import BeamcProofs.Top.LiftAdmitPlacedCall
import BeamcProofs.Top.LiftAdmitPlacedClosureStop
import BeamcProofs.Top.LiftAdmitPlacedFrame
import BeamcProofs.Top.LiftM1Frames
import BeamcProofs.Top.LiftB0Tuples
import BeamcProofs.Top.LiftB0Arms
import BeamcProofs.Top.LiftB0Select
import BeamcProofs.Top.LiftNifLoaded

/-! **The `placed` field of every admitted entry** (`placed_all`) and what the hop takes from it
(`placed_outcome`, `familySitesF0_of_placed`, `stopsF0_of_placed`). The closure opcodes' cases
(`make_fun3` 171, `call_fun` 75, `call_fun2` 178) are assembled here from their continuing and stop
halves (`PlacedOk.of_parts`). -/

namespace BeamcProofs.Top.LiftF0Sites

open Aeneas Aeneas.Std beamc_core BeamcCore.Opt Result Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftMixed
open BeamcProofs.Top.LiftHopGeneric

/-- `call_fun` (75): the continuing half (`placedCont_callFun`) and the stop half (`placedStop_callFun`). -/
theorem placed_callFun : PlacedOk LiftAdmit.specCallFun :=
  PlacedOk.of_parts placedCont_callFun placedStop_callFun

/-- `call_fun2` (178): the continuing half and the stop half. -/
theorem placed_callFun2 : PlacedOk LiftAdmit.specCallFun2 :=
  PlacedOk.of_parts placedCont_callFun2 placedStop_callFun2

/-- `swap` (169) between two x registers: the frame family's register-exchange site
(`LiftM1Frames.swap_register_site`, `RegisterStepSite.swap`, the sibling of `move`'s register step),
with the F0 placement facts in place of the frame family's (`F0Inputs.inside` / `below` / `inBlock`);
an x register below 1024 is unaliased whatever the layout. A swap whose registers both read
continues; one that does not read is stuck, which the safe source excludes. -/
theorem placed_swap : PlacedOk LiftAdmit.specSwap := by
  intro pi World runtime core _inst real lifted folded entry setting allowed noApply tailBif noHandlers uncaught
    empty safe s t reached agree site ins first rest instruction found op shape lowered image fetched
  simp only [LiftAdmit.specSwap] at op shape
  obtain ⟨xa, xb, args⟩ := shape
  obtain ⟨left, right, la, lb, argsEq, hl, hr, hlow⟩ := lowered_swap op lowered
  rw [args] at argsEq
  obtain ⟨rfl, rfl⟩ : left = .XReg xa ∧ right = .XReg xb := by
    simp only [List.cons.injEq, and_true] at argsEq; exact ⟨argsEq.1.symm, argsEq.2.symm⟩
  obtain ⟨rfl, rfl⟩ := List.cons.inj hlow
  have isData : instruction = .data ⟨.swap, [.reg la, .reg lb], [la, lb]⟩ := by
    rw [image]; simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.resolveRecords]
  subst isData
  have opcode16 : ins.opcode = 169#u16 := UScalar.eq_of_val_eq (by simpa using op)
  have notStuck := safe_not_stuck safe reached
  refine ⟨fun events s' moves => ?_, fun noNext => ?_⟩
  · obtain ⟨aR, hopA, rfl, aSmall⟩ := LiftB0Frame.register_of_decoded hl (by intros; simp)
    obtain ⟨bR, hopB, rfl, bSmall⟩ := LiftB0Frame.register_of_decoded hr (by intros; simp)
    obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
      (by rw [opcode16]; with_unfolding_all decide)
    have regs := pi.inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
    have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
    have isX : ∀ (r : LiftFrame.Register) (x : U32), beam.BeamArg.XReg x = r.operand → ∃ i, r = .x i := by
      intro r x h; cases r <;> simp [LiftFrame.Register.operand] at h ⊢
    have unaliased : ∀ r : LiftFrame.Register, LiftB0Frame.Small r → (∃ i, r = .x i) → r.unaliased site.state := by
      rintro r small ⟨i, rfl⟩
      simp only [LiftB0Frame.Small] at small
      simp only [LiftFrame.Register.unaliased]; omega
    have range : ∀ r : LiftFrame.Register, r.operand ∈ ins.args.val → (∃ i, r = .x i) → r.inRange site.state := by
      rintro r mem ⟨i, rfl⟩
      have := regs _ mem
      simpa [LiftFrame.Register.operand, LiftFrame.Register.inRange, RegisterBelow] using this
    have aX := isX aR xa hopA
    have bX := isX bR xb hopB
    have operands : ins.args.val = [aR.operand, bR.operand] := by rw [args, ← hopA, ← hopB]
    have step := moves
    rw [LiftGuard.source_fetch_data runtime folded s fetched] at step
    rcases aRead : s.frame.regs aR.beamSlot with _ | va
    · simp [LiftGuard.SourceData.step, FullBeam.Src.read, aRead] at step
    rcases bRead : s.frame.regs bR.beamSlot with _ | vb
    · simp [LiftGuard.SourceData.step, FullBeam.Src.read, aRead, bRead] at step
    exact LiftM1Frames.swap_register_site site found op operands fetched aRead bRead
      (range aR (by rw [operands]; simp) aX) (range bR (by rw [operands]; simp) bX) aSmall bSmall
      (unaliased aR aSmall aX) (unaliased bR bSmall bX) stopAt within offset
  · -- a swap continues or is stuck
    exfalso
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin =>
      rw [LiftGuard.source_fetch_data runtime folded s fetched] at hstep
      simp only [LiftGuard.SourceData.step] at hstep
      split at hstep <;> cases hstep
    | blocked e s' =>
      rw [LiftGuard.source_fetch_data runtime folded s fetched] at hstep
      simp only [LiftGuard.SourceData.step] at hstep
      split at hstep <;> cases hstep

/-- `get_hd` (162) from an x register into an x register: the cons-head data site
(`LiftB0Tuples.cons_element_site`, `LocalStepSite.data`), with the F0 placement facts. A `get_hd`
of a non-cons does not step (`Prim.eval .consHead` is stuck there), which the safe source excludes. -/
theorem placed_getHd : PlacedOk LiftAdmit.specGetHd := by
  placed_start LiftAdmit.mem_getHd
  obtain ⟨xa, xb, args⟩ := shape
  obtain ⟨a, b, src, dst, argsEq, srcOk, dstOk, rfl⟩ := lowered_getHd op ref
  rw [args] at argsEq
  obtain ⟨rfl, rfl⟩ : a = .XReg xa ∧ b = .XReg xb := by
    simp only [List.cons.injEq, and_true] at argsEq; exact ⟨argsEq.1.symm, argsEq.2.symm⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  have isHd : instruction = .reference (.exec .consHead [src] [dst]) := by
    rw [image]; simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.resolveRecords, LiftSourceNames.canonicalPrimitive]
  subst isHd
  have opcode16 : ins.opcode = 162#u16 := UScalar.eq_of_val_eq (by simpa using op)
  obtain ⟨xaSmall, rfl⟩ : xa.val < 1024 ∧ src = .reg xa.val := by
    by_cases small : xa.val < 1024
    · simp [Frontend.Context.src, Frontend.source, Frontend.register, small] at srcOk
      exact ⟨small, srcOk.symm⟩
    · simp [Frontend.Context.src, Frontend.source, Frontend.register, Frontend.immediate, small] at srcOk
  obtain ⟨dstR, hopB, rfl, bSmall⟩ := LiftB0Frame.register_of_decoded dstOk (by intros; simp)
  obtain ⟨i, rfl⟩ : ∃ i, dstR = .x i := by
    cases dstR <;> simp [LiftFrame.Register.operand] at hopB ⊢
  obtain rfl : xb = i := by simpa [LiftFrame.Register.operand] using hopB
  refine ⟨fun events s' moves => ?_, fun noNext => ?_⟩
  · obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
      (by rw [opcode16]; with_unfolding_all decide)
    have regs := pi.inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
    have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
    have srcRange : xa.val < site.state.lay.nx.val := by
      simpa [RegisterBelow] using regs (.XReg xa) (by simp [args])
    have dstRange : (LiftFrame.Register.x xb).inRange site.state := by
      have := regs (.XReg xb) (by simp [args])
      simpa [LiftFrame.Register.inRange, RegisterBelow] using this
    have unaliased : (LiftFrame.Register.x xb).unaliased site.state := by
      simp only [LiftB0Frame.Small] at bSmall
      simp only [LiftFrame.Register.unaliased]; omega
    have valuesFit : site.state.val_types.val.length < 2 ^ 32 :=
      site.lifted.values_fit (by rw [site.lifted.types]; exact (site.lifted.emitsIn_kept site.emission).1)
    exact ⟨_, .placed site (LiftB0Tuples.cons_element_site (head := true) site setting.links
      (pi.inputs.uniqueIds core real) (pi.inputs.fits runtime core real lifted folded _ _ setting site) found
      (by simpa using opcode16) (by rw [args]; rfl) (by simpa using fetched) moves srcRange dstRange unaliased
      stopAt within offset valuesFit)⟩
  · -- a `get_hd` continues or is stuck
    exfalso
    have stops : ∀ e fin, LiftGuard.sourceStep runtime folded s ≠ .done e fin := by
      intro e fin hstep
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      cases r : FullBeam.Src.read s.frame.regs (.reg xa.val) with
      | none => simp [FullBeam.exec, r] at hstep
      | some v =>
        cases v <;> (try simp [FullBeam.exec, r, Prim.eval] at hstep)
        all_goals first | done | (split at hstep <;> simp_all)
    have blocks : ∀ e s', LiftGuard.sourceStep runtime folded s ≠ .blocked e s' := by
      intro e s' hstep
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      cases r : FullBeam.Src.read s.frame.regs (.reg xa.val) with
      | none => simp [FullBeam.exec, r] at hstep
      | some v =>
        cases v <;> simp [FullBeam.exec, r, Prim.eval] at hstep
        split at hstep <;> cases hstep
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin => exact stops e fin hstep
    | blocked e s' => exact blocks e s' hstep

/-- `is_eq_exact` (43): the comparison site (`LiftB0Arms.comparison_site`), both arms. The exact
comparison always decides, so a placed `is_eq_exact` continues (to the next pc or its fail label) or
is stuck on an unreadable operand, which `SafeFrom` excludes. -/
theorem placed_eqExact : PlacedOk LiftAdmit.specEqExact := by
  placed_start LiftAdmit.mem_eqExact
  obtain ⟨l, a, b, args, nonzero, srcA, srcB⟩ := shape
  obtain ⟨x, y, failure, xOk, yOk, failPc, rfl⟩ := lowered_eqExact op args nonzero ref
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pieces
  obtain ⟨rfl, rfl⟩ := pieces
  have isCmp : instruction = .reference (.exec .requireExact [x, y] [] (some failure)) := by
    rw [image]; simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.resolveRecords, LiftSourceNames.canonicalPrimitive]
  subst isCmp
  have opcode16 : ins.opcode = 43#u16 := UScalar.eq_of_val_eq (by simpa using op)
  refine ⟨fun events s' moves => ?_, fun noNext => ?_⟩
  · obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
      (by rw [opcode16]; with_unfolding_all decide)
    have regs := pi.inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
    have offset := pi.inputs.inBlock runtime core real lifted folded s t ins _ setting allowed site found lowered
    have immediates := pi.immediates runtime core real lifted folded s t setting tailBif site
    have linked : LiftReadPrefix.ImmediatesLinked core site.context site.lifted.input site.lifted.emitted :=
      ⟨immediates.1, immediates.2, site.lifted.pushed⟩
    have rangeOf : ∀ c, LiftF0Rows.F0CmpSrc c → c ∈ ins.args.val → LiftReadPrefix.ArgInRange site.state c := by
      intro c hc mem
      have below := regs c mem
      cases c <;> simp_all [LiftF0Rows.F0CmpSrc, LiftReadPrefix.ArgInRange, RegisterBelow]
    rw [LiftGuard.source_fetch_reference runtime folded s fetched] at moves
    obtain ⟨vx, readX⟩ : ∃ v, FullBeam.Src.read s.frame.regs x = some v := by
      cases r : FullBeam.Src.read s.frame.regs x with
      | some v => exact ⟨v, rfl⟩
      | none => simp [FullBeam.exec, r] at moves
    obtain ⟨vy, readY⟩ : ∃ v, FullBeam.Src.read s.frame.regs y = some v := by
      cases r : FullBeam.Src.read s.frame.regs y with
      | some v => exact ⟨v, rfl⟩
      | none => simp [FullBeam.exec, readX, r] at moves
    exact LiftB0Arms.comparison_site (kind := .EqExact) site setting.links (pi.inputs.uniqueIds core real)
      (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) stopAt within found
      (by simpa [LiftCompare.comparisonOpcode] using op) args linked (rangeOf a srcA (by simp [args]))
      (rangeOf b srcB (by simp [args])) xOk yOk readX readY (by simpa [LiftCompare.comparisonPrim] using fetched)
      (passes := vx.exactEq vy) rfl offset LiftHopGeneric.edgeArgsRead setting tailBif.codeFits
      (by simp [BeamcCore.Lift.ssa.lift.label_of]) failPc
  · -- an `is_eq_exact` continues or is stuck
    exfalso
    have jumpNext : ∀ (st : State World) (target : Nat),
        ∃ tr s', FullMachine.jump runtime st target = .next tr s' := by
      intro st target
      unfold FullMachine.jump
      split
      · cases st.charge runtime 1 with | mk tr nxt => exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      cases rx : FullBeam.Src.read s.frame.regs x <;> cases ry : FullBeam.Src.read s.frame.regs y <;>
        simp [FullBeam.exec, rx, ry, Prim.eval] at hstep <;> (try split at hstep) <;> (try split at hstep) <;>
        (try split at hstep) <;>
        (try (obtain ⟨_, _, hj⟩ := jumpNext _ failure; rw [hj] at hstep)) <;> simp_all [TracedStep.prepend]
    | blocked e s' =>
      rw [LiftGuard.source_fetch_reference runtime folded s fetched] at hstep
      cases rx : FullBeam.Src.read s.frame.regs x <;> cases ry : FullBeam.Src.read s.frame.regs y <;>
        simp [FullBeam.exec, rx, ry, Prim.eval] at hstep <;> (try split at hstep) <;> (try split at hstep) <;>
        (try split at hstep) <;>
        (try (obtain ⟨_, _, hj⟩ := jumpNext _ failure; rw [hj] at hstep)) <;> simp_all [TracedStep.prepend]

/-- `select_val` (59) / `select_tuple_arity` (60), the `.select` opcodes: the select site
(`LiftB0Select.select_site`) on an x register subject with table keys. A placed one continues (to a case label or the fail
label) or is stuck on an unreadable operand, which `SafeFrom` excludes. -/
theorem placed_select {spec : LiftAdmit.OpSpec} (specOp : spec.opcode = 59 ∨ spec.opcode = 60)
    (specShape : spec.shape = LiftAdmit.selectValShape) : PlacedOk spec := by
  intro pi World runtime core _inst real lifted folded entry setting allowed noApply tailBif noHandlers uncaught
    empty safe s t reached agree site ins first rest instruction found op shape lowered image fetched
  rw [specShape] at shape
  rw [← op] at specOp
  obtain ⟨a, r, f, items, args, subj, _, _, _, pairs⟩ := shape
  obtain ⟨sel, decoded, hlow⟩ := lowered_select specOp lowered
  obtain ⟨rfl, rfl⟩ := List.cons.inj hlow
  have isSel : instruction = .select sel := by
    rw [image]; simp [LiftIndirect.foldInstruction, LiftSourceNames.canonicalInstruction,
      LiftSourceNames.resolveRecords]
  subst isSel
  have opcode16 : ins.opcode = 59#u16 ∨ ins.opcode = 60#u16 :=
    specOp.imp (fun o => UScalar.eq_of_val_eq (by simpa using o)) (fun o => UScalar.eq_of_val_eq (by simpa using o))
  have notStuck := safe_not_stuck safe reached
  obtain ⟨_, operandEq⟩ := LiftB0Select.decode_select_x opcode16 args subj decoded
  have jumpNext : ∀ (st : State World) (target : Nat),
      ∃ tr s', FullMachine.jump runtime st target = .next tr s' := by
    intro st target
    unfold FullMachine.jump
    split
    · cases st.charge runtime 1 with | mk tr nxt => exact ⟨_, _, rfl⟩
    · exact ⟨_, _, rfl⟩
  refine ⟨fun events s' moves => ?_, fun noNext => ?_⟩
  · obtain ⟨stop, stopAt, within⟩ := pi.inputs.inside runtime core real lifted folded s t setting site ins found
      (by rcases opcode16 with o | o <;> (rw [o]; with_unfolding_all decide))
    have regs := pi.inputs.below runtime core real lifted folded s t ins setting site stop stopAt within found
    have srcRange : r.val < site.state.lay.nx.val := by
      have below := regs a (by simp [args])
      rcases subj with rfl | ⟨hint, rfl⟩ <;> simpa [RegisterBelow] using below
    rw [LiftGuard.source_fetch_select runtime folded s fetched] at moves
    obtain ⟨value, read⟩ : ∃ v, s.frame.regs r.val = some v := by
      cases hv : s.frame.regs r.val with
      | none => simp [LiftGuard.SourceSelect.step, operandEq, FullBeam.Src.read, hv] at moves
      | some v => exact ⟨v, rfl⟩
    have keys : LiftB0Select.SwitchKeys items.val := by
      intro m a even _ found'
      obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp found'
      have key := (pairs m hm).1 even
      cases h : items.val[m] <;> rw [h] at key <;>
        simp_all [LiftAdmit.F0SwitchKey, LiftB0Select.SwitchKeyShape]
    exact LiftB0Select.select_site setting site setting.links (pi.inputs.uniqueIds core real)
      (pi.inputs.fits runtime core real lifted folded s.frame t.frame setting site) stopAt within found
      opcode16 args subj keys srcRange decoded fetched read LiftHopGeneric.edgeArgsRead tailBif.codeFits
  · -- a table select continues or is stuck
    exfalso
    cases hstep : LiftGuard.sourceStep runtime folded s with
    | next e s' => exact noNext e s' hstep
    | stuck => exact notStuck hstep
    | done e fin =>
      rw [LiftGuard.source_fetch_select runtime folded s fetched] at hstep
      simp only [LiftGuard.SourceSelect.step] at hstep
      split at hstep
      · obtain ⟨_, _, hj⟩ := jumpNext s _
        rw [hj] at hstep
        cases hstep
      · cases hstep
    | blocked e s' =>
      rw [LiftGuard.source_fetch_select runtime folded s fetched] at hstep
      simp only [LiftGuard.SourceSelect.step] at hstep
      split at hstep
      · obtain ⟨_, _, hj⟩ := jumpNext s _
        rw [hj] at hstep
        cases hstep
      · cases hstep

theorem placed_selectVal : PlacedOk LiftAdmit.specSelectVal := placed_select (.inl rfl) rfl

theorem placed_selectArity : PlacedOk LiftAdmit.specSelectArity := placed_select (.inr rfl) rfl

/-- **The `placed` field of every entry.** -/
theorem placed_all : ∀ spec ∈ LiftAdmit.admittedSpecs, PlacedOk spec :=
  LiftAdmit.forall_spec placed_label placed_funcInfo placed_intCodeEnd placed_call placed_callLast
    placed_callOnly placed_return placed_move placed_callExtOnly placed_line placed_testHeap
    placed_callFun placed_makeFun placed_callFun2 placed_jump placed_allocate placed_allocateHeap
    placed_deallocate placed_initYregs placed_swap placed_getHd placed_eqExact placed_selectVal placed_selectArity
    LiftNifLoaded.placed_nifStart_proved

/-- **A placed admitted state** continues as a site or stops as a stop site. -/
theorem placed_outcome (pi : PlacedInputs) {World : Type} {runtime : Runtime World} {core : ssa.SsaProgram}
    [LiftMixed.ProgOf core] {real : RealLift core} {lifted : LiftSsaExt.Program} {folded : LiftGuard.SourceProgram}
    {entry : State World} (setting : Setting runtime core real lifted folded) (allowed : F0Only real)
    (noApply : F0NoApply real) (tailBif : F0TailBif real) (noHandlers : entry.frame.handlers = []) (uncaught : entry.frame.caught = none)
    (empty : entry.stack = []) (safe : SafeFrom (LiftGuard.sourceStep runtime folded) entry)
    {s t : State World} (reached : ProgramSimulation.Reachable (LiftGuard.sourceStep runtime folded) entry s)
    (agree : StatesAgree core lifted s t) (site : FramePlacement core s.frame t.frame)
    {instruction : LiftGuard.SourceInstruction} (fetched : folded.fetch s.frame.point = some instruction) :
    PlacedOutcome runtime core lifted folded s t := by
  obtain ⟨ins, first, rest, found, lowered, image⟩ :=
    pi.bridge runtime core real lifted folded s t instruction setting allowed site fetched
  obtain ⟨spec, mem, op, shape, _⟩ := pi.inputs.placed runtime core real lifted folded s.frame t.frame ins setting
    allowed site found
  exact placed_all spec mem pi runtime core real lifted folded entry setting allowed noApply tailBif noHandlers uncaught
    empty safe s t reached agree site ins first rest instruction found op shape lowered image fetched

/-- **Every family's sites on admitted programs** (`FamilySitesF0`), from the `placed` field: a
placement is `placed_outcome`'s continuing site, a pending block label is `ContinuingSite.blockLabel`. -/
theorem familySitesF0_of_placed (pi : PlacedInputs) (placedOrLabel : F0PlacedOrLabel) :
    ∀ fam, FamilySitesF0 fam := by
  intro fam _ pending World runtime core _ real lifted folded entry linkedEntry setting allowed noApply tailBif
    _codeFits noHandlers uncaught empty safe entryAgree s t s' events instruction reached _ fetched _ agree step
  rcases placedOrLabel runtime core real lifted folded entry linkedEntry setting allowed noHandlers uncaught
      empty entryAgree s t reached agree with placed | label
  · obtain ⟨site⟩ := placed
    exact (placed_outcome pi setting allowed noApply tailBif noHandlers uncaught empty safe reached agree site fetched).1
      events s' step
  · exact ⟨some 0, .blockLabel label (pending runtime core real lifted folded s t setting allowed label)⟩

/-- **`STOPS-F0`**, from the `placed` field: a placement is `placed_outcome`'s stop site, and a
pending block label fetches a jump, which never stops. -/
theorem stopsF0_of_placed (pi : PlacedInputs) (placedOrLabel : F0PlacedOrLabel) : StopsF0 := by
  intro World runtime core _inst real lifted folded entry linkedEntry setting allowed noApply tailBif noHandlers
    uncaught empty safe entryAgree s t reached _targetReached agree noNext
  have notStuck := safe_not_stuck safe reached
  rcases placedOrLabel runtime core real lifted folded entry linkedEntry setting allowed noHandlers uncaught
    empty entryAgree s t reached agree with placed | label
  · obtain ⟨site⟩ := placed
    cases fetchedAt : folded.fetch s.frame.point with
    | none => exact (notStuck (stuck_of_fetch_none fetchedAt)).elim
    | some instruction =>
      exact (placed_outcome pi setting allowed noApply tailBif noHandlers uncaught empty safe reached agree site
        fetchedAt).2 noNext
  · -- a pending block label fetches a jump, which continues
    have fetched := pendingDecodesF0 runtime core real lifted folded s t setting allowed label
    jump_never_stops

end BeamcProofs.Top.LiftF0Sites
