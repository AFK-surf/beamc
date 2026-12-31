import BeamcProofs.Top.NarrowRowsData
import BeamcProofs.Top.NarrowFacts
import BeamcProofs.Sim.BeamToSsa.LiftEmissionSchedule
import BeamcProofs.Sim.BeamToSsa.LiftNarrowRows

/-!
# `NarrowEmit` / `NarrowTermOut` / `NoArithExc` across `FnLift.lift_function`

Assembles `NarrowRowsBase` + `NarrowRowsData` across `lift_named_call`, `lift_instr`,
`lift_block`, `lift_all`, and `lift_function`.

Combines `compacted_loose` (`NInstrLoose` / `NTermLoose`) with
`NarrowFacts.primRowsNarrow_of_narrow` (which upgrades every surviving `Prim` to `NarrowPrim`)
to produce the exact `rows` and `noArithExc` premises of
`NarrowHandlerEdge.narrowFunction_of_rows`.
-/

namespace BeamcProofs.Top.NarrowRowsAll

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

open Aeneas Aeneas.Std Result ControlFlow beamc_core BeamcCore.Opt Lean.Order Aeneas.Data.Coinductive
open BeamcCore.Lift
open BeamcCore.Lift.ssa.lift (FnLift LiftInput)
open BeamcProofs.Ssa (bind_eq_ok deref_val vidx_ok)
open BeamcProofs.Opt.Escape (vidx_mut_ok)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth (Grows lift_instr_grows block_finish_grows)
open BeamcProofs.Top.NarrowRowsBase
open scoped BeamcProofs.Top.NarrowRowsBase.WorkerN

private theorem from_residual_err {α : Type} (e : beamc_core.CompileError) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame beamc_core.CompileError) (core.result.Result.Err e) =
    ok (core.result.Result.Err e) := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  simp [core.convert.FromSame.from, Bind.bind]

private theorem lift_instr_wrap_ok {r : core.result.Result Unit beamc_core.CompileError}
    {s1 after : FnLift} {step : Usize}
    (h : (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok 0#usize, s1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Usize (core.convert.FromSame beamc_core.CompileError) residual
        ok (r1, s1)) = ok (core.result.Result.Ok step, after)) :
    (∃ u, r = .Ok u) ∧ s1 = after := by
  obtain ⟨cf, cfRun, h⟩ := (bind_eq_ok _ _ _).mp h
  cases r with
  | Ok u =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨_, eq⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨⟨u, rfl⟩, eq⟩
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
    obtain rfl := Result.ok_injective cfRun
    obtain ⟨r1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
    rw [from_residual_err] at h1
    obtain rfl := Result.ok_injective h1
    obtain ⟨eq, _⟩ := Prod.mk.inj (Result.ok_injective h)
    cases eq

private theorem call_instr_loose {dst : ssa.ValId} {target : ssa.lift.CallTarget}
    {args : alloc.vec.Vec ssa.ValId} {exc : Option ssa.BlockId} {ins : ssa.SsaInstr}
    (h : ssa.lift.call_instr dst target args exc = ok ins) : NInstrLoose ins := by
  unfold ssa.lift.call_instr at h
  cases target with
  | Direct _ =>
    obtain ⟨dsts, pushed, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain rfl := Result.ok_injective h
    show dsts.val.length = 1
    simp [BeamcProofs.Ssa.push_ok _ _ _ pushed, alloc.vec.Vec.with_capacity]
  | Import _ _ => dsimp only at h; obtain rfl := Result.ok_injective h; trivial
  | Apply _ _ => dsimp only at h; obtain rfl := Result.ok_injective h; trivial
  | Closure _ => dsimp only at h; obtain rfl := Result.ok_injective h; trivial

private theorem finish_tail_call_any (blocks : Slice ssa.SsaBlock) (current : Option U32)
    (target : ssa.lift.CallTarget) (args : alloc.vec.Vec ssa.ValId) :
    HoldsN (ssa.lift.finish_tail_call blocks current target args)
      (fun out => NRowsLoose out.1.val) (NRowsLoose blocks.val) := by
  intro okBlocks out run
  unfold ssa.lift.finish_tail_call at run
  obtain ⟨term, termRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have plain : NTermLoose term := by
    cases target <;> (obtain rfl := Result.ok_injective termRun; trivial)
  exact FinishN.terminate_block blocks current term plain okBlocks out run

theorem _root_.BeamcProofs.Top.NarrowRowsBase.WorkerN.lift_named_call (self : FnLift) (input : LiftInput)
    (a : Slice beam.BeamArg) (op : U16) (idx : Usize) :
    HoldsN (FnLift.lift_named_call self input a op idx) (fun out => NGoodLoose out.2)
      (NGoodLoose self) := by
  by_cases h4 : op = 4#u16
  · subst h4
    intro okS ⟨res, fin⟩ h
    unfold FnLift.lift_named_call at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨r, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact okS
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨r1, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r1 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact okS
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        obtain ⟨⟨r2, s1⟩, edgeRun, h⟩ := (bind_eq_ok _ _ _).mp h
        have ok1 := WorkerN.exc_edge self input idx okS _ edgeRun
        obtain ⟨cf2, cf2Run, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r2 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
          obtain rfl := Result.ok_injective cf2Run
          simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from, bind_ok] at h
          obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ok1
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
          obtain rfl := Result.ok_injective cf2Run
          obtain ⟨⟨_, s2⟩, valRun, h⟩ := (bind_eq_ok _ _ _).mp h
          have ok2 := WorkerN.new_val s1 _ ok1 _ valRun
          obtain ⟨_, siRun, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨s3, emitRun, h⟩ := (bind_eq_ok _ _ _).mp h
          have ok3 := WorkerN.emit s2 _ (call_instr_loose siRun) ok2 _ emitRun
          obtain ⟨s4, clobRun, h⟩ := (bind_eq_ok _ _ _).mp h
          have ok4 := WorkerN.clobber_x s3 ok3 s4 clobRun
          obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ok4
  by_cases h7 : op = 7#u16
  · subst h7
    intro okS ⟨res, fin⟩ h
    unfold FnLift.lift_named_call at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨r1, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok] at h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact okS
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨⟨r2, s1⟩, edgeRun, h⟩ := (bind_eq_ok _ _ _).mp h
      have ok1 := WorkerN.exc_edge self input idx okS _ edgeRun
      obtain ⟨cf2, cf2Run, h⟩ := (bind_eq_ok _ _ _).mp h
      cases r2 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
        obtain rfl := Result.ok_injective cf2Run
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_ok] at h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ok1
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cf2Run
        obtain rfl := Result.ok_injective cf2Run
        obtain ⟨⟨_, s2⟩, valRun, h⟩ := (bind_eq_ok _ _ _).mp h
        have ok2 := WorkerN.new_val s1 _ ok1 _ valRun
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨_, s3⟩, tRun, h⟩ := (bind_eq_ok _ _ _).mp h
        have ok3 := WorkerN.call_target s2 _ ok2 _ tRun
        obtain ⟨_, siRun, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨s4, emitRun, h⟩ := (bind_eq_ok _ _ _).mp h
        have ok4 := WorkerN.emit s3 _ (call_instr_loose siRun) ok3 _ emitRun
        obtain ⟨s5, clobRun, h⟩ := (bind_eq_ok _ _ _).mp h
        have ok5 := WorkerN.clobber_x s4 ok4 s5 clobRun
        obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ok5
  by_cases h5 : op = 5#u16
  · subst h5; unfold FnLift.lift_named_call; narrow_effects
    all_goals (apply holdsN_ok; intro _; first | assumption | exact finish_tail_call_any _ _ _ _ (by assumption) _ (by assumption))
  by_cases h6 : op = 6#u16
  · subst h6; unfold FnLift.lift_named_call; narrow_effects
    all_goals (apply holdsN_ok; intro _; first | assumption | exact finish_tail_call_any _ _ _ _ (by assumption) _ (by assumption))
  by_cases h8 : op = 8#u16
  · subst h8; unfold FnLift.lift_named_call; narrow_effects
    all_goals (apply holdsN_ok; intro _; first | assumption | exact finish_tail_call_any _ _ _ _ (by assumption) _ (by assumption))
  by_cases h78 : op = 78#u16
  · subst h78; unfold FnLift.lift_named_call; narrow_effects
    all_goals (apply holdsN_ok; intro _; first | assumption | exact finish_tail_call_any _ _ _ _ (by assumption) _ (by assumption))
  · unfold FnLift.lift_named_call; narrow_effects

private theorem send_instr_loose {dst pid msg : ssa.ValId} {ins : ssa.SsaInstr}
    (h : ssa.lift.send_instr dst pid msg = ok ins) : NInstrLoose ins := by
  unfold ssa.lift.send_instr at h; obtain rfl := Result.ok_injective h; trivial

/-- `FnLift.lift_receive` for `send` (`20`) preserves `NGoodLoose` on both `.Ok` and `.Err`. -/
private theorem lift_receive_send_ngood (self : FnLift) (input : LiftInput)
    (a : Slice beam.BeamArg) (idx : Usize) :
    HoldsN (FnLift.lift_receive self input a 20#u16 idx) (fun out => NGoodLoose out.2)
      (NGoodLoose self) := by
  intro hg out run
  unfold FnLift.lift_receive at run
  dsimp only at run
  obtain ⟨r, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨cf, _, run⟩ := (bind_eq_ok _ _ _).mp run
  cases cf with
  | Break _ =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
    rw [← hout]; exact hg
  | Continue val =>
    obtain ⟨r1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf1, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf1 with
    | Break _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
      rw [← hout]; exact hg
    | Continue val1 =>
      obtain ⟨⟨r2, s1⟩, hexc, run⟩ := (bind_eq_ok _ _ _).mp run
      have hg1 : NGoodLoose s1 := WorkerN.exc_edge self input idx hg (r2, s1) hexc
      obtain ⟨cf2, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases cf2 with
      | Break _ =>
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
        rw [← hout]; exact hg1
      | Continue val2 =>
        obtain ⟨⟨d, s2⟩, hnv, run⟩ := (bind_eq_ok _ _ _).mp run
        have hg2 : NGoodLoose s2 := WorkerN.new_val s1 ssa.ValType.Term hg1 (d, s2) hnv
        obtain ⟨s3, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
        have hg3 : NGoodLoose s3 := by
          cases val2 with
          | none =>
            obtain ⟨si, hsi, he⟩ := (bind_eq_ok _ _ _).mp hemit
            exact WorkerN.emit s2 si (send_instr_loose hsi) hg2 s3 he
          | some _ =>
            obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
            obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
            simp only [lift, bind_ok] at hemit
            exact WorkerN.emit s2 _ (by trivial) hg2 s3 hemit
        obtain ⟨s4, hclob, run⟩ := (bind_eq_ok _ _ _).mp run
        have hg4 : NGoodLoose s4 := WorkerN.clobber_x s3 hg3 s4 hclob
        obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
        rw [← hout]; exact hg4

private theorem lift_receive_send_ngood_at {self : FnLift} {input : LiftInput}
    {a : Slice beam.BeamArg} {op : U16} {idx : Usize}
    {res : core.result.Result Unit beamc_core.CompileError × FnLift}
    (hop : op = 20#u16) (hg : NGoodLoose self)
    (run : FnLift.lift_receive self input a op idx = ok res) : NGoodLoose res.2 := by
  subst hop
  exact lift_receive_send_ngood self input a idx hg res run

/-- Certified opcodes never invoke `lift_receive` (`21..26`) or `lift_float` (`96..102`).
Opcode `20` (`send`) is certified and handled by `lift_receive_send_ngood`. -/
theorem certified_not_recv_or_float {ins : beam.BeamInstr} (h : LiftAdmit.Certified ins) :
    (ins.opcode ≠ 21#u16 ∧ ins.opcode ≠ 22#u16 ∧ ins.opcode ≠ 23#u16 ∧
     ins.opcode ≠ 24#u16 ∧ ins.opcode ≠ 25#u16 ∧ ins.opcode ≠ 26#u16) ∧
    (ins.opcode ≠ 96#u16 ∧ ins.opcode ≠ 97#u16 ∧ ins.opcode ≠ 98#u16 ∧ ins.opcode ≠ 99#u16 ∧
     ins.opcode ≠ 100#u16 ∧ ins.opcode ≠ 101#u16 ∧ ins.opcode ≠ 102#u16) := by
  have notIn : ∀ target : U16,
      target.val ∉ LiftAdmit.admittedSpecs.map LiftAdmit.OpSpec.opcode →
      target ∉ LiftAdmit.wideOps →
      ins.opcode ≠ target := by
    intro target notAdm notWide eq
    have adm : LiftAdmit.Admitted ins := h.admitted (by rw [eq]; exact notWide)
    have mem := adm.opcode_mem
    rw [eq] at mem
    exact notAdm mem
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals exact notIn _ (by rw [LiftAdmit.opcodes_eq]; decide) (by decide)

/-- Executing one certified instruction preserves `NGoodLoose` whenever it returns `.Ok`. -/
theorem lift_instr_ngood {self after : FnLift} {input : LiftInput} {idx b : Usize}
    {step : Usize} (good : NGoodLoose self)
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (run : FnLift.lift_instr self input idx b = ok (.Ok step, after)) :
    NGoodLoose after := by
  refine (show HoldsN (FnLift.lift_instr self input idx b) (fun out => NGoodLoose out.2)
    (NGoodLoose self) from ?_) good (core.result.Result.Ok step, after) run
  unfold FnLift.lift_instr
  refine holdsN_bind fun _ ins insAt => ?_
  have insMem : ins ∈ input.m.code.val := by
    obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ insAt
    exact List.getElem_mem inside
  obtain ⟨⟨nr21, nr22, nr23, nr24, nr25, nr26⟩,
          ⟨nf96, nf97, nf98, nf99, nf100, nf101, nf102⟩⟩ :=
    certified_not_recv_or_float (code ins insMem)
  narrow_effects
  all_goals first
    | (exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) nr21)
    | (exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) nr22)
    | (exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) nr23)
    | (exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) nr24)
    | (exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) nr25)
    | (exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) nr26)
    | (exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) nf96)
    | (exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) nf97)
    | (exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) nf98)
    | (exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) nf99)
    | (exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) nf100)
    | (exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) nf101)
    | (exact absurd (LiftHandlerOrigin.op_of_bv (by assumption)) nf102)
    | (apply holdsN_ok; intro _; dsimp only; assumption)
    | (apply holdsN_ok; intro _; dsimp only
       exact lift_receive_send_ngood_at (LiftHandlerOrigin.op_of_bv (by assumption)) good (by assumption))

private theorem rowsGrow_length {a b : List ssa.SsaBlock}
    (h : BeamcProofs.Sim.BeamToSsa.LiftEmissionGrowth.RowsGrow a b) : a.length ≤ b.length := by
  by_contra gt
  have lt : b.length < a.length := Nat.lt_of_not_ge gt
  obtain ⟨next, atNext, _⟩ := h.1 b.length a[b.length] (List.getElem?_eq_getElem lt)
  have := (List.getElem?_eq_some_iff.mp atNext).1
  omega

private theorem block_loop2_tail_not_cont {input : LiftInput} {b : Usize} {s : FnLift}
    {i1 : Usize} {out : ControlFlow (FnLift × Usize) ((core.result.Result Unit beamc_core.CompileError) × FnLift)}
    (h : (do
      let b2 := core.option.Option.is_some s.cur
      if b2 then do
        let i2 ← b + 1#usize
        let i3 := alloc.vec.Vec.len s.bstart
        if i2 >= i3 then do
          let ce ← FnLift.err s input (toStr "control falls off the end of the function") i1
          ok (done (core.result.Result.Err ce, s))
        else do
          let i4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.ssa_of i2
          if i4 = ssa.program.NONE then do
            let ce ← FnLift.err s input (toStr "control falls off the end of the function") i1
            ok (done (core.result.Result.Err ce, s))
          else do
            let r ← FnLift.edge_args s input i2 none i1
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val => do
              let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.ssa_of i2
              let self1 ← FnLift.terminate s (ssa.SsaTerm.Jump i5 val)
              ok (done (core.result.Result.Ok (), self1))
            | core.ops.control_flow.ControlFlow.Break residual => do
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame beamc_core.CompileError) residual
              ok (done (r1, s))
      else ok (done (core.result.Result.Ok (), s))) = ok out) :
    ∀ x, out ≠ cont x := by
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      intro x eq; rw [eq] at h; cases Result.ok_injective h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        intro x eq; rw [eq] at h; cases Result.ok_injective h
      · obtain ⟨r, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf, cfRun, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r with
        | Ok val =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          intro x eq; rw [eq] at h; cases Result.ok_injective h
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          intro x eq; rw [eq] at h; cases Result.ok_injective h
  · intro x eq; rw [eq] at h; cases Result.ok_injective h

private theorem block_loop2_tail_done_ok {input : LiftInput} {b : Usize} {s after : FnLift}
    {i1 : Usize} (okS : NGoodLoose s)
    (h : (do
      let b2 := core.option.Option.is_some s.cur
      if b2 then do
        let i2 ← b + 1#usize
        let i3 := alloc.vec.Vec.len s.bstart
        if i2 >= i3 then do
          let ce ← FnLift.err s input (toStr "control falls off the end of the function") i1
          ok (done (core.result.Result.Err ce, s))
        else do
          let i4 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.ssa_of i2
          if i4 = ssa.program.NONE then do
            let ce ← FnLift.err s input (toStr "control falls off the end of the function") i1
            ok (done (core.result.Result.Err ce, s))
          else do
            let r ← FnLift.edge_args s input i2 none i1
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue val => do
              let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s.ssa_of i2
              let self1 ← FnLift.terminate s (ssa.SsaTerm.Jump i5 val)
              ok (done (core.result.Result.Ok (), self1))
            | core.ops.control_flow.ControlFlow.Break residual => do
              let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame beamc_core.CompileError) residual
              ok (done (r1, s))
      else ok (done (core.result.Result.Ok (), s))) =
      ok (ControlFlow.done (α := FnLift × Usize) (core.result.Result.Ok (), after))) :
    NGoodLoose after := by
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    split at h
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      cases (Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))).1
    · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        cases (Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))).1
      · obtain ⟨r, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨cf, cfRun, h⟩ := (bind_eq_ok _ _ _).mp h
        cases r with
        | Ok val =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          obtain ⟨t, _, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨s1, termRun, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))
          exact WorkerN.terminate s (ssa.SsaTerm.Jump t val) (by trivial) okS s1 termRun
        | Err e =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
          obtain rfl := Result.ok_injective cfRun
          obtain ⟨r1, h1, h⟩ := (bind_eq_ok _ _ _).mp h
          rw [from_residual_err] at h1
          obtain rfl := Result.ok_injective h1
          cases (Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))).1
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective h))
    exact okS

private theorem block_loop2_cont {input : LiftInput} {b : Usize} {s s1 : FnLift} {j j1 : Usize}
    (stepRun : FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits b s j =
      ok (cont (s1, j1))) :
    ∃ skip, FnLift.lift_instr s input j b = ok (core.result.Result.Ok skip, s1) := by
  unfold FnLift.lift_block_loop2.body at stepRun
  obtain ⟨_, _, stepRun⟩ := (bind_eq_ok _ _ _).mp stepRun
  split at stepRun
  · dsimp only at stepRun
    split at stepRun
    · obtain ⟨⟨r, s'⟩, instrRun, stepRun⟩ := (bind_eq_ok _ _ _).mp stepRun
      obtain ⟨cf, cfRun, stepRun⟩ := (bind_eq_ok _ _ _).mp stepRun
      cases r with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, stepRun⟩ := (bind_eq_ok _ _ _).mp stepRun
        cases Result.ok_injective stepRun
      | Ok skip =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, stepRun⟩ := (bind_eq_ok _ _ _).mp stepRun
        obtain ⟨_, _, stepRun⟩ := (bind_eq_ok _ _ _).mp stepRun
        obtain ⟨rfl, _⟩ := Prod.mk.inj (ControlFlow.cont.inj (Result.ok_injective stepRun))
        exact ⟨skip, instrRun⟩
    · cases Result.ok_injective stepRun
  · exact absurd rfl (block_loop2_tail_not_cont stepRun (s1, j1))

private theorem block_loop2_done_ok {input : LiftInput} {b : Usize} {s after : FnLift} {j : Usize}
    (okS : NGoodLoose s)
    (doneRun : FnLift.lift_block_loop2.body input.atoms input.extra input.m input.mc input.lits b s j =
      ok (done (core.result.Result.Ok (), after))) :
    NGoodLoose after := by
  unfold FnLift.lift_block_loop2.body at doneRun
  obtain ⟨_, _, doneRun⟩ := (bind_eq_ok _ _ _).mp doneRun
  split at doneRun
  · dsimp only at doneRun
    split at doneRun
    · obtain ⟨⟨r, _⟩, _, doneRun⟩ := (bind_eq_ok _ _ _).mp doneRun
      obtain ⟨cf, cfRun, doneRun⟩ := (bind_eq_ok _ _ _).mp doneRun
      cases r with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, doneRun⟩ := (bind_eq_ok _ _ _).mp doneRun
        obtain ⟨_, _, doneRun⟩ := (bind_eq_ok _ _ _).mp doneRun
        cases Result.ok_injective doneRun
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨r1, h1, doneRun⟩ := (bind_eq_ok _ _ _).mp doneRun
        rw [from_residual_err] at h1
        obtain rfl := Result.ok_injective h1
        cases (Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective doneRun))).1
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ControlFlow.done.inj (Result.ok_injective doneRun))
      exact okS
  · exact block_loop2_tail_done_ok okS doneRun

theorem lift_block_loop2_ngood {input : LiftInput} {b : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    {self after : FnLift} {i : Usize}
    (run : FnLift.lift_block_loop2 self input.atoms input.extra input.m input.mc input.lits b i =
      ok (core.result.Result.Ok (), after)) :
    NGoodLoose self → NGoodLoose after := by
  intro okS
  unfold FnLift.lift_block_loop2 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun c : FnLift × Usize => NGoodLoose c.1)
    (fun out => out.1 = core.result.Result.Ok () → NGoodLoose out.2)
    ?_ ?_ (self, i) (core.result.Result.Ok (), after) okS run rfl
  · rintro ⟨s, j⟩ ⟨s1, j1⟩ inv stepRun
    obtain ⟨_, instrRun⟩ := block_loop2_cont stepRun
    exact lift_instr_ngood inv code instrRun
  · rintro ⟨s, j⟩ ⟨res, fin⟩ inv doneRun hres
    dsimp only at hres; subst hres
    exact block_loop2_done_ok inv doneRun

theorem lift_block_ngood {self after : FnLift} {input : LiftInput} {b : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (run : FnLift.lift_block self input b = ok (core.result.Result.Ok (), after)) :
    NGoodLoose self → NGoodLoose after := by
  intro good
  unfold FnLift.lift_block at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, v7, _, _, _, _⟩, clearRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have hclear : v7 = self.blocks := by
    unfold FnLift.lift_block_loop0 at clearRun
    refine LiftEmissionGrowth.post_loop
      (body := fun (c : FnLift × Usize) => FnLift.lift_block_loop0.body c.1 c.2)
      (invariant := fun (c : FnLift × Usize) => c.1.blocks = self.blocks)
      (property := fun out => out.2.2.2.2.2.2.2.2.2.2.1 = self.blocks)
      rfl ?_ _ clearRun
    rintro ⟨c, r⟩ hc out step
    dsimp only at hc step
    unfold FnLift.lift_block_loop0.body at step
    dsimp only at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := Result.ok_injective step; exact hc
    · obtain rfl := Result.ok_injective step; exact hc
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  exact lift_block_loop2_ngood code run (by dsimp only [NGoodLoose]; rw [hclear]; exact good)

theorem function_emission_ngood {input : LiftInput} {start fin : FnLift × Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (walk : LiftCfgSim.FunctionEmissionSteps input start fin) :
    NGoodLoose start.1 → NGoodLoose fin.1 := by
  induction walk with
  | refl => exact id
  | skip _ _ _ ih => exact ih
  | @emit state emitted _ _ _ _ blockRun _ ih => exact fun good => lift_block_ngood code blockRun (ih good)

theorem lift_all_ngood {ready emitted : FnLift} {input : LiftInput}
    (blocksEmpty : ready.blocks.val = [])
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (run : FnLift.lift_all ready input = ok (core.result.Result.Ok (), emitted)) :
    NRowsLoose emitted.blocks.val := by
  obtain ⟨start, entry, initialized, params, args, before, scheduled, total,
    allocated, arguments, installed, planned, jump, _, walk⟩ :=
    LiftLiteral.lift_all_start_run run
  have entryRows : ∃ bid, initialized.blocks.val =
      [{ id := bid, params := alloc.vec.Vec.new ssa.ValId, instrs := alloc.vec.Vec.new ssa.SsaInstr,
         term := ssa.SsaTerm.Unreachable }] := by
    unfold LiftLiteral.allocateEntryBlock at allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    unfold FnLift.new_block at allocated
    simp only [lift, bind_ok] at allocated
    obtain ⟨eb, pushed, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective allocated)
    exact ⟨_, by simpa [blocksEmpty] using BeamcProofs.Ssa.push_ok _ _ _ pushed⟩
  have paramsBlocks : params.blocks = initialized.blocks := by
    unfold FnLift.lift_all_loop0 at arguments
    refine LiftEmissionGrowth.post_loop
      (body := fun (c : FnLift × alloc.vec.Vec ssa.ValId × U32) =>
        FnLift.lift_all_loop0.body c.1 c.2.1 c.2.2)
      (invariant := fun c => c.1.blocks = initialized.blocks)
      (property := fun out => ∀ f n, out = LiftLiteral.entryParameters f n → f.blocks = initialized.blocks)
      rfl ?_ _ arguments params args rfl
    rintro ⟨c, n, i⟩ hc out step
    dsimp only at hc step
    unfold FnLift.lift_all_loop0.body at step
    split at step
    · obtain ⟨⟨_, a⟩, fresh, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      obtain rfl := Result.ok_injective step
      change (a.blocks = initialized.blocks)
      rw [(LiftStartParams.new_val_shape fresh).1]; exact hc
    · obtain rfl := Result.ok_injective step
      intro f n' eq
      simp only [LiftLiteral.entryParameters, Prod.mk.injEq] at eq
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rowsEq, -⟩ := eq
      exact rowsEq.symm.trans hc
  have beforeOk : NRowsLoose before.blocks.val := by
    unfold LiftLiteral.installEntryParams at installed
    obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨⟨row, _⟩, opened, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨inside, rowEq, rfl⟩ := vidx_mut_ok _ _ _ _ opened
    obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain rfl := Result.ok_injective installed
    have initOk : NRowsLoose params.blocks.val := by
      obtain ⟨bid, hrows⟩ := entryRows
      rw [paramsBlocks, hrows]
      intro k blk atK
      cases k with
      | zero => simp at atK; subst atK; exact ⟨by simp, by trivial⟩
      | succ k => simp at atK
    change NRowsLoose (params.blocks.set _ _).val
    rw [alloc.vec.Vec.set_val_eq]
    have rowFound : params.blocks.val[(UScalar.cast .Usize entry).val]? = some row := by
      rw [rowEq]; exact List.getElem?_eq_getElem inside
    exact nRowsLoose_set_instrs initOk rowFound (initOk _ row rowFound).1 rfl
  have schedOk : NRowsLoose scheduled.blocks.val := by
    unfold LiftLiteral.entrySchedule FnLift.lift_all_loop1 at planned
    refine LiftEmissionGrowth.post_loop
      (body := fun c => FnLift.lift_all_loop1.body _ _ c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1
        c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (invariant := fun c => NRowsLoose c.2.2.2.2.2.2.2.2.2.2.1.val)
      (property := fun out => NRowsLoose out.2.2.2.2.2.2.2.2.2.2.1.val)
      beforeOk ?_ _ planned
    intro c hc out step
    unfold FnLift.lift_all_loop1.body at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      dsimp only at step
      split at step
      · obtain ⟨⟨id, s1⟩, nbRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨s2, _, _⟩, lpRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨sb, _⟩, opened, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := Result.ok_injective step
        have ok1 : NRowsLoose s1.blocks.val :=
          WorkerN.new_block
            { new_lits := c.1, lit_base := c.2.1, fi := c.2.2.1, lay := c.2.2.2.1,
              bstart := c.2.2.2.2.1, bend := c.2.2.2.2.2.1, label_block := c.2.2.2.2.2.2.1,
              effs := c.2.2.2.2.2.2.2.1, entry_state := c.2.2.2.2.2.2.2.2.1,
              live := c.2.2.2.2.2.2.2.2.2.1, blocks := c.2.2.2.2.2.2.2.2.2.2.1,
              val_types := c.2.2.2.2.2.2.2.2.2.2.2.1, ssa_of := c.2.2.2.2.2.2.2.2.2.2.2.2.1,
              param_regs := c.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              regs := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              cur := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hstack := c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }
            hc (id, s1) nbRun
        have hs2 : s2.blocks = s1.blocks := by
          unfold FnLift.lift_all_loop1_loop0 at lpRun
          refine LiftEmissionGrowth.post_loop
            (body := fun x => FnLift.lift_all_loop1_loop0.body total _ x.1 x.2.1 x.2.2.1 x.2.2.2)
            (invariant := fun x => x.1.blocks = s1.blocks)
            (property := fun o => o.1.blocks = s1.blocks)
            rfl ?_ _ lpRun
          rintro ⟨x0, x1, x2, x3⟩ hx out st
          dsimp only at hx st
          unfold FnLift.lift_all_loop1_loop0.body at st
          split at st
          · obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain ⟨⟨self1, _, _⟩, hbranch, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain rfl := Result.ok_injective st
            change self1.blocks = s1.blocks
            split at hbranch
            · obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨⟨_, y⟩, nv, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Result.ok_injective hbranch)
              rw [(LiftStartParams.new_val_shape nv).1]; exact hx
            · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Result.ok_injective hbranch); exact hx
          · obtain rfl := Result.ok_injective st; exact hx
        have ok2 : NRowsLoose s2.blocks.val := by rw [hs2]; exact ok1
        obtain ⟨ins, sbEq, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        change NRowsLoose (s2.blocks.set _ _).val
        rw [alloc.vec.Vec.set_val_eq]
        have sbAt := (List.getElem?_eq_getElem ins).trans (congrArg some sbEq.symm)
        exact nRowsLoose_set_instrs ok2 sbAt (ok2 _ sb sbAt).1 rfl
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := Result.ok_injective step; exact hc
    · obtain rfl := Result.ok_injective step; exact hc
  have startOk : NRowsLoose start.blocks.val := by
    obtain ⟨blocks', regs', cur', _, target, args', started, _, _, finished⟩ := jump
    simp only [ssa.lift.start_entry, lift, bind_ok] at started
    obtain ⟨⟨_, _⟩, eopened, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨einstrs, epushed, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (Result.ok_injective started) |>.imp_right Prod.mk.inj
    unfold Slice.index_mut_usize at eopened
    obtain ⟨picked, read, eopened⟩ := (bind_eq_ok _ _ _).mp eopened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eopened)
    obtain ⟨pickInside, pickEq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
    have pushedOk : NRowsLoose
        (scheduled.blocks.val.set (UScalar.cast .Usize entry).val { picked with instrs := einstrs }) := by
      have pickAt : scheduled.blocks.val[(UScalar.cast .Usize entry).val]? = some picked := by
        simpa only [deref_val, pickEq] using List.getElem?_eq_getElem pickInside
      refine nRowsLoose_set_instrs schedOk pickAt ?_ rfl
      intro ins mem
      rw [BeamcProofs.Ssa.push_ok _ _ _ epushed] at mem
      rcases List.mem_append.mp mem with old | single
      · exact (schedOk _ picked pickAt).1 ins old
      · obtain rfl := List.mem_singleton.mp single; trivial
    have pushedGood : NGoodLoose
        (LiftLiteral.entryWithRegisters scheduled
          (scheduled.blocks.deref.set (UScalar.cast .Usize entry) { picked with instrs := einstrs })
          regs' (some entry)) := by
      dsimp only [NGoodLoose, LiftLiteral.entryWithRegisters]
      change NRowsLoose (scheduled.blocks.deref.set (UScalar.cast .Usize entry)
        { picked with instrs := einstrs }).val
      rw [Slice.set_val_eq, deref_val]
      exact pushedOk
    exact WorkerN.terminate _ (ssa.SsaTerm.Jump target args') (by trivial) pushedGood _ finished
  exact function_emission_ngood code walk startOk

/-- Every compacted block of a `Certified` function satisfies `NarrowEmit`, `NarrowTermOut`,
and `NoArithExc` (using `NarrowFacts.primRowsNarrow_of_narrow` to refine `Prim` to `NarrowPrim`). -/
theorem lift_function_narrow_rows {prog : beam.BeamProgram} {core : ssa.SsaProgram}
    {ctx : ssa.program.ProgCtx} {lits : Slice ssa.LitNode}
    {fid : ssa.FuncId} {f : ssa.SsaFunction} {lits' : alloc.vec.Vec ssa.LitNode}
    (narrow : BeamcCore.Lift.ssa.program.check_narrow prog core true = ok (.Ok ()))
    (fMem : f ∈ core.functions.val)
    (code : ∀ info m, ctx.funcs.val[fid.val]? = some info → prog.modules.val[info.module.val]? = some m →
      ∀ ins ∈ m.code.val, LiftAdmit.Certified ins)
    (lifted : ssa.lift.lift_function prog ctx lits fid = ok (.Ok (f, lits'))) :
    (∀ blk ∈ f.blocks.val,
      (∀ ins ∈ blk.instrs.val, LiftNarrowCompact.NarrowEmit (fun _ _ => True) (fun _ _ => True) ins) ∧
        LiftNarrowCompact.NarrowTermOut (fun _ _ => True) blk.term) ∧
    (∀ blk ∈ f.blocks.val,
      (∀ d l r e, ssa.SsaInstr.Add d l r (some e) ∉ blk.instrs.val) ∧
      (∀ d l r e, ssa.SsaInstr.Sub d l r (some e) ∉ blk.instrs.val) ∧
      (∀ d l r e, ssa.SsaInstr.Mul d l r (some e) ∉ blk.instrs.val)) := by
  obtain ⟨info, m, mc, atInfo, atModule, atMc, _, _, _, _, _, _, _, ready, emitted, prepared, emission,
    compacted, _, _⟩ := LiftFunction.lift_function_emission lifted
  have width : emitted.blocks.val.length < ssa.verify.NONE.val :=
    (LiftFunction.lengths_fit_of_lift_function lifted atInfo atModule atMc prepared emission).2.1
  obtain ⟨_, _, _, _, blocksEmpty, _⟩ := LiftF0Split.prepared_frame prepared
  have rows := lift_all_ngood blocksEmpty (code info m atInfo atModule) emission
  have out := compacted_loose width compacted rows
  refine ⟨fun blk hb => ⟨fun ins hi => ?_, (out blk hb).2⟩, ?_⟩
  · refine narrowEmit_of_loose ((out blk hb).1 ins hi) ?_
    intro d op args exc heq
    subst heq
    rcases NarrowFacts.primRowsNarrow_of_narrow narrow f fMem blk hb d op args exc hi with
      q | ⟨⟨k, rfl⟩, _⟩ | t | mp | ⟨_, rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, _, rfl, _⟩
    · cases op <;> simp_all [BeamcProofs.Opt.Extracted.CoreToFullSsa.NifStartQuery,
        LiftNarrowCompact.NarrowPrim, LiftF0Compact.F0Prim]
    · simp [LiftNarrowCompact.NarrowPrim, LiftF0Compact.F0Prim]
    · cases exc <;> cases op <;> simp_all [BeamcProofs.Opt.Extracted.CoreToFullSsa.TestRow,
        BeamcProofs.Opt.Extracted.CoreToFullSsa.TestOp,
        LiftNarrowCompact.NarrowPrim, LiftF0Compact.F0Prim]
    · cases exc <;> cases op <;> simp_all [BeamcProofs.Opt.Extracted.CoreToFullSsa.MapOp,
        LiftNarrowCompact.NarrowPrim, LiftF0Compact.F0Prim]
    · simp [LiftNarrowCompact.NarrowPrim]
    · simp [LiftNarrowCompact.NarrowPrim]
    · simp [LiftNarrowCompact.NarrowPrim, LiftF0Compact.F0Prim]
  · exact NarrowRowsLift.noArithExc_tuple (fun blk hb ins hi => noArithExc_of_loose ((out blk hb).1 ins hi))

end BeamcProofs.Top.NarrowRowsAll
