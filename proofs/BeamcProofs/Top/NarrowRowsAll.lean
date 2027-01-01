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
          have ok3 := WorkerN.emit s2 _ (call_instr_loose siRun) (MadeN.call_instr_notRecv siRun).1 (MadeN.call_instr_notRecv siRun).2 (MadeN.call_instr_notFloat siRun) ok2 _ emitRun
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
        have ok4 := WorkerN.emit s3 _ (call_instr_loose siRun) (MadeN.call_instr_notRecv siRun).1 (MadeN.call_instr_notRecv siRun).2 (MadeN.call_instr_notFloat siRun) ok3 _ emitRun
        obtain ⟨s5, clobRun, h⟩ := (bind_eq_ok _ _ _).mp h
        have ok5 := WorkerN.clobber_x s4 ok4 s5 clobRun
        obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact ok5
  by_cases h5 : op = 5#u16
  · subst h5; unfold FnLift.lift_named_call; narrow_effects
    all_goals
      intro hp out run
      obtain ⟨_, houtEq⟩ := Prod.mk.inj (Result.ok_injective run)
      rw [← houtEq]
      first
      | exact hp
      | exact ⟨finish_tail_call_any _ _ _ _ hp.1 (_, _) (by assumption),
          FinishN.finish_tail_call_recv _ _ _ hp.2 (by assumption)⟩
  by_cases h6 : op = 6#u16
  · subst h6; unfold FnLift.lift_named_call; narrow_effects
    all_goals
      intro hp out run
      obtain ⟨_, houtEq⟩ := Prod.mk.inj (Result.ok_injective run)
      rw [← houtEq]
      first
      | exact hp
      | exact ⟨finish_tail_call_any _ _ _ _ hp.1 (_, _) (by assumption),
          FinishN.finish_tail_call_recv _ _ _ hp.2 (by assumption)⟩
  by_cases h8 : op = 8#u16
  · subst h8; unfold FnLift.lift_named_call; narrow_effects
    all_goals
      intro hp out run
      obtain ⟨_, houtEq⟩ := Prod.mk.inj (Result.ok_injective run)
      rw [← houtEq]
      first
      | exact hp
      | exact ⟨finish_tail_call_any _ _ _ _ hp.1 (_, _) (by assumption),
          FinishN.finish_tail_call_recv _ _ _ hp.2 (by assumption)⟩
  by_cases h78 : op = 78#u16
  · subst h78; unfold FnLift.lift_named_call; narrow_effects
    all_goals
      intro hp out run
      obtain ⟨_, houtEq⟩ := Prod.mk.inj (Result.ok_injective run)
      rw [← houtEq]
      first
      | exact hp
      | exact ⟨finish_tail_call_any _ _ _ _ hp.1 (_, _) (by assumption),
          FinishN.finish_tail_call_recv _ _ _ hp.2 (by assumption)⟩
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
            have hnr : (∀ msg flag, si ≠ .RecvPeek msg flag) ∧ (∀ tm tb, si ≠ .RecvWait tm tb) := by
              unfold ssa.lift.send_instr at hsi; obtain rfl := Result.ok_injective hsi
              exact And.intro (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            exact WorkerN.emit s2 si (send_instr_loose hsi) hnr.1 hnr.2 (by unfold ssa.lift.send_instr at hsi; obtain rfl := Result.ok_injective hsi; intro _ _ h; cases h) hg2 s3 he
          | some _ =>
            obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
            obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
            simp only [lift, bind_ok] at hemit
            exact WorkerN.emit s2 _ (by trivial) (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ h; cases h) hg2 s3 hemit
        obtain ⟨s4, hclob, run⟩ := (bind_eq_ok _ _ _).mp run
        have hg4 : NGoodLoose s4 := WorkerN.clobber_x s3 hg3 s4 hclob
        obtain ⟨⟨_, _⟩, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
        rw [← hout]; exact hg4

private theorem new_val_at {self after : FnLift} {t : ssa.ValType} {id : ssa.ValId}
    (hvt : self.val_types.val.length < 2 ^ 32)
    (run : FnLift.new_val self t = ok (id, after)) :
    after.val_types.val[id.val]? = some t ∧
    after.blocks = self.blocks ∧
    after.cur = self.cur ∧
    (∀ k, k < self.val_types.val.length → after.val_types.val[k]? = self.val_types.val[k]?) := by
  unfold FnLift.new_val at run
  obtain ⟨vts, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨last, minusOne, run⟩ := (bind_eq_ok _ _ _).mp run
  simp only [lift, bind_ok] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
  have hvts := BeamcProofs.Ssa.push_ok _ _ _ pushed
  have hlast : last.val = self.val_types.val.length := by
    have offset := UScalar.sub_equiv (alloc.vec.Vec.len vts) 1#usize
    rw [minusOne] at offset
    have htotal : vts.val.length = last.val + 1 := offset.2.1
    have hlen : vts.val.length = self.val_types.val.length + 1 := by
      rw [hvts, List.length_append, List.length_singleton]
    omega
  have hid : (UScalar.cast UScalarTy.U32 last).val = self.val_types.val.length := by
    have hnb : UScalarTy.U32.numBits = 32 := rfl
    rw [UScalar.cast_val_eq, hnb, hlast, Nat.mod_eq_of_lt hvt]
  refine ⟨by change vts.val[(UScalar.cast UScalarTy.U32 last).val]? = some t; rw [hvts, hid, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero],
    rfl, rfl, fun k hk => by change vts.val[k]? = _; rw [hvts, List.getElem?_append_left hk]⟩

private theorem emit_recv_peek_good {self after : FnLift} {msg flag : ssa.ValId}
    (hg : NGoodLoose self)
    (hmsg : self.val_types.val[msg.val]? = some .Term)
    (hflag : self.val_types.val[flag.val]? = some .Bool)
    (run : FnLift.emit self (.RecvPeek msg flag) = ok after) :
    NGoodLoose after := by
  unfold FnLift.emit at run
  cases hc : self.cur with
  | none =>
    simp only [hc] at run; obtain rfl := Result.ok_injective run; exact hg
  | some c =>
    simp only [hc, lift, bind_ok] at run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, hsbEq, rfl⟩ := vidx_mut_ok _ _ _ _ idxRun
    obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    have hcast : (UScalar.cast .Usize c : Usize).val = c.val := BeamcProofs.Ssa.cast_usize c
    have hsbAt : self.blocks.val[c.val]? = some sb := by
      have := List.getElem?_eq_getElem inside; rw [← hsbEq, hcast] at this; exact this
    have hv : v.val = sb.instrs.val ++ [.RecvPeek msg flag] := BeamcProofs.Ssa.push_ok _ _ _ pushed
    have hblocks : (self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).val =
        self.blocks.val.set c.val { sb with instrs := v } := by
      rw [alloc.vec.Vec.set_val_eq, hcast]
    refine ⟨?_, fun hfit => ?_⟩
    · change NRowsLoose (self.blocks.set _ _).val; rw [hblocks]
      refine nRowsLoose_set_instrs hg.1 hsbAt ?_ rfl
      intro x mem; change x ∈ v.val at mem; rw [hv] at mem
      rcases List.mem_append.mp mem with old | new
      · exact (hg.1 _ _ hsbAt).1 x old
      · obtain rfl := List.mem_singleton.mp new; trivial
    · have hfit0 : self.blocks.val.length < 2 ^ 32 := by
        change (self.blocks.set _ _).val.length < 2 ^ 32 at hfit
        rwa [hblocks, List.length_set] at hfit
      have hrecv' := hg.2 hfit0
      refine ⟨?_, ?_⟩
      · intro k blk atK
        change (self.blocks.set _ _).val[k]? = some blk at atK; rw [hblocks] at atK
        by_cases hkc : k = c.val
        · subst hkc
          have hlt : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hsbAt).1
          rw [List.getElem?_set_self hlt] at atK
          obtain rfl := Option.some.inj atK
          have hrb := hrecv'.1 c.val sb hsbAt
          have hnoW := (hrecv'.2 c hc).2 sb hsbAt
          refine ⟨?_, ?_, ?_, ?_⟩
          · change WaitOnlyAtEnd v.val; rw [hv]
            exact waitOnlyAtEnd_append_notWait hrb.1 hnoW
          · intro m fl mem; change ssa.SsaInstr.RecvPeek m fl ∈ v.val at mem; rw [hv] at mem
            rcases List.mem_append.mp mem with old | new
            · exact hrb.2.1 m fl old
            · cases List.mem_singleton.mp new; exact ⟨hmsg, hflag⟩
          · intro tm tb mem; change ssa.SsaInstr.RecvWait tm tb ∈ v.val at mem; rw [hv] at mem
            rcases List.mem_append.mp mem with old | new
            · exact hrb.2.2.1 tm tb old
            · cases List.mem_singleton.mp new
          · intro d bits mem; change ssa.SsaInstr.ConstFloatBits d bits ∈ v.val at mem; rw [hv] at mem
            rcases List.mem_append.mp mem with old | new
            · exact hrb.2.2.2 d bits old
            · cases List.mem_singleton.mp new
        · rw [List.getElem?_set_ne (Ne.symm hkc)] at atK
          exact hrecv'.1 k blk atK
      · intro c' hc'
        have hcc' : c' = c := Option.some.inj hc'.symm; rw [hcc']
        have hlt : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hsbAt).1
        refine ⟨by change c.val < (self.blocks.set _ _).val.length; rw [hblocks, List.length_set]; exact hlt, ?_⟩
        intro blk' atK'
        change (self.blocks.set _ _).val[c.val]? = some blk' at atK'
        rw [hblocks, List.getElem?_set_self hlt] at atK'
        obtain rfl := Option.some.inj atK'
        intro i hi tm tb; change i ∈ v.val at hi; rw [hv] at hi
        rcases List.mem_append.mp hi with old | new
        · exact (hrecv'.2 c hc).2 sb hsbAt i old tm tb
        · obtain rfl := List.mem_singleton.mp new; intro heq; cases heq

private theorem emit_recv_wait_terminate_jump_good {self mid after : FnLift}
    {tm : Option ssa.ValId} {tb : Option ssa.BlockId}
    {t : ssa.BlockId} {args : alloc.vec.Vec ssa.ValId}
    (hg : NGoodLoose self)
    (hshape : (tm = none ∧ tb = none) ∨ ∃ d b, tm = some d ∧ tb = some b)
    (hemit : FnLift.emit self (.RecvWait tm tb) = ok mid)
    (hterm : FnLift.terminate mid (.Jump t args) = ok after) :
    NGoodLoose after := by
  unfold FnLift.emit at hemit
  cases hc : self.cur with
  | none =>
    simp only [hc] at hemit; obtain rfl := Result.ok_injective hemit
    exact WorkerN.terminate self (.Jump t args) (by trivial) hg after hterm
  | some c =>
    simp only [hc, lift, bind_ok] at hemit
    obtain ⟨⟨sb, back⟩, idxRun, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
    obtain ⟨inside, hsbEq, rfl⟩ := vidx_mut_ok _ _ _ _ idxRun
    obtain ⟨v, pushed, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
    obtain rfl := Result.ok_injective hemit
    have hcast : (UScalar.cast .Usize c : Usize).val = c.val := BeamcProofs.Ssa.cast_usize c
    have hsbAt : self.blocks.val[c.val]? = some sb := by
      have := List.getElem?_eq_getElem inside; rw [← hsbEq, hcast] at this; exact this
    have hv : v.val = sb.instrs.val ++ [.RecvWait tm tb] := BeamcProofs.Ssa.push_ok _ _ _ pushed
    have hblocks : (self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).val =
        self.blocks.val.set c.val { sb with instrs := v } := by
      rw [alloc.vec.Vec.set_val_eq, hcast]
    have hmid_rows : NRowsLoose ({ self with blocks := self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v } } : FnLift).blocks.val := by
      change NRowsLoose (self.blocks.set _ _).val; rw [hblocks]
      refine nRowsLoose_set_instrs hg.1 hsbAt ?_ rfl
      intro x mem; change x ∈ v.val at mem; rw [hv] at mem
      rcases List.mem_append.mp mem with old | new
      · exact (hg.1 _ _ hsbAt).1 x old
      · obtain rfl := List.mem_singleton.mp new; trivial
    unfold FnLift.terminate at hterm
    simp only [lift, bind_ok] at hterm
    obtain ⟨⟨b1, o1⟩, tr, hterm⟩ := (bind_eq_ok _ _ _).mp hterm
    obtain rfl := Result.ok_injective hterm
    have hafter_rows : NRowsLoose b1.val :=
      FinishN.terminate_block _ (some c) (.Jump t args) (by trivial) hmid_rows (b1, o1) tr
    refine ⟨hafter_rows, fun hfit => ?_⟩
    have hlt_c : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hsbAt).1
    have hlt_mid : c.val < (self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).val.length := by
      rw [hblocks, List.length_set]; exact hlt_c
    obtain ⟨actual', done, rows⟩ :=
      BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec
        (self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).slice c (.Jump t args) hlt_mid
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans tr))
    have hfit0 : self.blocks.val.length < 2 ^ 32 := by
      change actual'.val.length < 2 ^ 32 at hfit
      rw [rows, List.length_set] at hfit
      change (self.blocks.set _ _).val.length < 2 ^ 32 at hfit
      rwa [hblocks, List.length_set] at hfit
    have hrecv' := hg.2 hfit0
    refine ⟨?_, fun _ hc' => by cases hc'⟩
    intro k blk atK
    change actual'.val[k]? = some blk at atK; rw [rows] at atK
    by_cases hkc : k = c.val
    · subst hkc
      have atK' : (((self.blocks.set _ _).val).set c.val _)[c.val]? = some blk := atK
      rw [List.getElem?_set_self hlt_mid] at atK'
      obtain rfl := Option.some.inj atK'
      have hmid_c : (self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).val[c.val] =
          { sb with instrs := v } := by
        have := List.getElem?_set_self (l := self.blocks.val) (a := { sb with instrs := v }) hlt_c
        simpa [hblocks, List.getElem?_eq_getElem hlt_mid] using this
      have hmid_c_val : ((self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).slice.val[c.val]).instrs.val = v.val :=
        congrArg (fun b => b.instrs.val) hmid_c
      have hrb := hrecv'.1 c.val sb hsbAt
      have hnoW := (hrecv'.2 c hc).2 sb hsbAt
      refine ⟨?_, ?_, ?_, ?_⟩
      · change WaitOnlyAtEnd ((self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).slice.val[c.val]).instrs.val
        rw [hmid_c_val, hv]
        exact waitOnlyAtEnd_append_notWait hrb.1 hnoW
      · intro m fl mem
        change ssa.SsaInstr.RecvPeek m fl ∈ ((self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).slice.val[c.val]).instrs.val at mem
        rw [hmid_c_val, hv] at mem
        rcases List.mem_append.mp mem with old | new
        · exact hrb.2.1 m fl old
        · cases List.mem_singleton.mp new
      · intro tm' tb' mem
        change ssa.SsaInstr.RecvWait tm' tb' ∈ ((self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).slice.val[c.val]).instrs.val at mem
        rw [hmid_c_val, hv] at mem
        rcases List.mem_append.mp mem with old | new
        · exact ⟨(hrb.2.2.1 tm' tb' old).1, t, args, rfl⟩
        · cases List.mem_singleton.mp new; exact ⟨hshape, t, args, rfl⟩
      · intro d bits mem
        change ssa.SsaInstr.ConstFloatBits d bits ∈ ((self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).slice.val[c.val]).instrs.val at mem
        rw [hmid_c_val, hv] at mem
        rcases List.mem_append.mp mem with old | new
        · exact hrb.2.2.2 d bits old
        · cases List.mem_singleton.mp new
    · rw [List.getElem?_set_ne (Ne.symm hkc)] at atK
      change (self.blocks.set _ _).val[k]? = some blk at atK
      rw [hblocks, List.getElem?_set_ne (Ne.symm hkc)] at atK
      exact hrecv'.1 k blk atK

private theorem new_block_fresh_empty {s s1 : FnLift} {t : ssa.BlockId}
    (fits : s.blocks.val.length < 2 ^ 32)
    (hnb : FnLift.new_block s = ok (t, s1)) :
    t.val = s.blocks.val.length ∧
    s1.cur = s.cur ∧
    s1.blocks.val.length = s.blocks.val.length + 1 ∧
    (∀ i, i < s.blocks.val.length → s1.blocks.val[i]? = s.blocks.val[i]?) ∧
    ∃ blk0, s1.blocks.val[t.val]? = some blk0 ∧ blk0.instrs.val = [] := by
  unfold FnLift.new_block at hnb
  simp only [lift, bind_ok] at hnb
  obtain ⟨bs, hp, hnb⟩ := (bind_eq_ok _ _ _).mp hnb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
  have hval := BeamcProofs.Ssa.push_ok _ _ _ hp
  have htval : (UScalar.cast UScalarTy.U32 s.blocks.len).val = s.blocks.val.length := by
    have hnb : UScalarTy.U32.numBits = 32 := rfl
    rw [UScalar.cast_val_eq, hnb]; exact Nat.mod_eq_of_lt fits
  exact ⟨htval, rfl, by rw [hval, List.length_append, List.length_singleton],
    fun i hi => by rw [hval, List.getElem?_append_left hi],
    _, by rw [htval, hval, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero], rfl⟩

private theorem terminate_blocks_frame {s s' : FnLift} {t : ssa.SsaTerm}
    (ht : FnLift.terminate s t = ok s') :
    s'.blocks.val.length = s.blocks.val.length ∧
    ∀ k, (∀ c, s.cur = some c → k ≠ c.val) → s'.blocks.val[k]? = s.blocks.val[k]? := by
  unfold FnLift.terminate at ht
  simp only [lift, bind_ok] at ht
  obtain ⟨⟨b1, o1⟩, tr, ht⟩ := (bind_eq_ok _ _ _).mp ht
  obtain rfl := Result.ok_injective ht
  cases hcur : s.cur with
  | none =>
    rw [hcur] at tr; simp only [ssa.lift.terminate_block] at tr
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective tr)
    exact ⟨rfl, fun _ _ => rfl⟩
  | some c0 =>
    rw [hcur] at tr
    by_cases inside : c0.val < s.blocks.val.length
    · obtain ⟨actual', done, rows⟩ :=
        BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec s.blocks.slice c0 t inside
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans tr))
      refine ⟨by change actual'.val.length = _; rw [rows, List.length_set]; rfl, ?_⟩
      intro k hk
      change actual'.val[k]? = _
      rw [rows, List.getElem?_set_ne (Ne.symm (hk c0 rfl))]; rfl
    · exfalso
      simp only [ssa.lift.terminate_block, lift, bind_ok] at tr
      obtain ⟨⟨_, _⟩, rd, _⟩ := (bind_eq_ok _ _ _).mp tr
      unfold Slice.index_mut_usize at rd
      obtain ⟨_, idx, _⟩ := (bind_eq_ok _ _ _).mp rd
      obtain ⟨bound, _⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ idx
      rw [BeamcProofs.Ssa.cast_usize] at bound; exact inside bound

/-- `FnLift.lift_receive` for receive opcodes `21..26` preserves `NGoodLoose` on `.Ok`. -/
private theorem lift_receive_recv_ngood (self : FnLift) (input : LiftInput)
    (a : Slice beam.BeamArg) (op : U16) (idx : Usize)
    (hop : op = 21#u16 ∨ op = 22#u16 ∨ op = 23#u16 ∨ op = 24#u16 ∨ op = 25#u16 ∨ op = 26#u16) :
    HoldsN (FnLift.lift_receive self input a op idx)
      (fun out => (∃ u, out.1 = .Ok u) → out.2.val_types.val.length < 2 ^ 32 → NGoodLoose out.2)
      (NGoodLoose self) := by
  intro hg out run
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  · -- 21: remove_message
    unfold FnLift.lift_receive at run
    dsimp only at run
    obtain ⟨s1, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
    intro _ _; rw [← hout]
    exact WorkerN.emit self _ (by trivial) (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ h; cases h) hg s1 hemit
  · -- 22: timeout
    unfold FnLift.lift_receive at run
    dsimp only at run
    obtain ⟨s1, hp, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
    intro _ _; rw [← hout]
    exact WorkerN.prim0 self _ _ _ hg s1 hp
  · -- 23: loop_rec
    unfold FnLift.lift_receive at run
    dsimp only at run
    obtain ⟨⟨msg, s1⟩, hnv1, run⟩ := (bind_eq_ok _ _ _).mp run
    have hg1 := WorkerN.new_val self .Term hg (msg, s1) hnv1
    have hlen1 : s1.val_types.val.length = self.val_types.val.length + 1 :=
      (LiftStartParams.new_val_shape hnv1).2.1
    obtain ⟨⟨has, s2⟩, hnv2, run⟩ := (bind_eq_ok _ _ _).mp run
    have hg2 := WorkerN.new_val s1 .Bool hg1 (has, s2) hnv2
    have hlen2 : s2.val_types.val.length = s1.val_types.val.length + 1 :=
      (LiftStartParams.new_val_shape hnv2).2.1
    obtain ⟨si, hsi, run⟩ := (bind_eq_ok _ _ _).mp run
    unfold ssa.lift.receive_peek_instr at hsi
    obtain rfl := Result.ok_injective hsi
    obtain ⟨s3, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
    have hs3vt : s3.val_types = s2.val_types := by
      unfold FnLift.emit at hemit
      cases hc : s2.cur with
      | none => simp only [hc] at hemit; obtain rfl := Result.ok_injective hemit; rfl
      | some c =>
        simp only [hc, lift, bind_ok] at hemit
        obtain ⟨⟨_, _⟩, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
        obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
        obtain rfl := Result.ok_injective hemit; rfl
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s4⟩, hbr, run⟩ := (bind_eq_ok _ _ _).mp run
    have hs34 : s4.val_types = s3.val_types := by
      unfold FnLift.branch_on at hbr
      obtain ⟨_, _, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
      obtain ⟨cf', _, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
      cases cf' with
      | Break _ =>
        obtain ⟨_, _, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hbr); rfl
      | Continue val =>
        obtain ⟨⟨_, s'⟩, hnb, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        obtain ⟨_, _, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        obtain ⟨_, _, hbr⟩ := (bind_eq_ok _ _ _).mp hbr
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hbr)
        unfold FnLift.new_block at hnb; simp only [lift, bind_ok] at hnb
        obtain ⟨_, _, hnb⟩ := (bind_eq_ok _ _ _).mp hnb
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb); rfl
    obtain ⟨cf, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Break _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
      intro _ hvt; rw [← hout] at hvt ⊢
      have hvt_s2 : s2.val_types.val.length < 2 ^ 32 := by rwa [hs34, hs3vt] at hvt
      have hvt1 := new_val_at (by omega) hnv1
      have hvt2 := new_val_at (by omega) hnv2
      have hmsg2 : s2.val_types.val[msg.val]? = some .Term := by
        rw [hvt2.2.2.2 msg.val (List.getElem?_eq_some_iff.mp hvt1.1).1]; exact hvt1.1
      have hg3 := emit_recv_peek_good hg2 hmsg2 hvt2.1 hemit
      exact WorkerN.branch_on s3 input has _ idx hg3 (r, s4) hbr
    | Continue _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨r1, s5⟩, hw, run⟩ := (bind_eq_ok _ _ _).mp run
      have hs45 : s5.val_types = s4.val_types := by
        unfold FnLift.write at hw
        obtain ⟨o, _, hw⟩ := (bind_eq_ok _ _ _).mp hw
        cases o with
        | none =>
          obtain ⟨_, _, hw⟩ := (bind_eq_ok _ _ _).mp hw
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hw); rfl
        | some _ =>
          obtain ⟨_, _, hw⟩ := (bind_eq_ok _ _ _).mp hw
          obtain ⟨_, _, hw⟩ := (bind_eq_ok _ _ _).mp hw
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hw); rfl
      have finish_with : out.2 = s5 → (∃ u, out.1 = .Ok u) → out.2.val_types.val.length < 2 ^ 32 → NGoodLoose out.2 := by
        intro hout _ hvt; rw [hout] at hvt ⊢
        have hvt_s2 : s2.val_types.val.length < 2 ^ 32 := by rwa [hs45, hs34, hs3vt] at hvt
        have hvt1 := new_val_at (by omega) hnv1
        have hvt2 := new_val_at (by omega) hnv2
        have hmsg2 : s2.val_types.val[msg.val]? = some .Term := by
          rw [hvt2.2.2.2 msg.val (List.getElem?_eq_some_iff.mp hvt1.1).1]; exact hvt1.1
        have hg3 := emit_recv_peek_good hg2 hmsg2 hvt2.1 hemit
        have hg4 := WorkerN.branch_on s3 input has _ idx hg3 (r, s4) hbr
        exact WorkerN.write s4 input _ msg idx hg4 (r1, s5) hw
      obtain ⟨cf1, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases cf1 with
      | Break _ =>
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
        exact finish_with hout.symm
      | Continue _ =>
        obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
        exact finish_with hout.symm
  · -- 24: loop_rec_end
    unfold FnLift.lift_receive at run
    dsimp only at run
    obtain ⟨s1, hp, run⟩ := (bind_eq_ok _ _ _).mp run
    have hg1 := WorkerN.prim0 self _ _ _ hg s1 hp
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Break _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
      intro _ _; rw [← hout]; exact hg1
    | Continue val =>
      obtain ⟨t, args⟩ := val
      obtain ⟨s2, ht, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
      intro _ _; rw [← hout]
      exact WorkerN.terminate s1 (.Jump t args) (by trivial) hg1 s2 ht
  · -- 25: wait
    unfold FnLift.lift_receive at run
    dsimp only at run
    obtain ⟨si, hsi, run⟩ := (bind_eq_ok _ _ _).mp run
    unfold ssa.lift.receive_wait_instr at hsi
    obtain rfl := Result.ok_injective hsi
    obtain ⟨s1, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨cf, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Break err =>
      obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
      cases err with
      | Ok n => nomatch n
      | Err e =>
        rw [from_residual_err] at hr1
        obtain rfl := Result.ok_injective hr1
        obtain ⟨hres, _⟩ := Prod.mk.inj (Result.ok_injective run)
        rintro ⟨u, hu⟩; rw [← hres] at hu; cases hu
    | Continue val =>
      obtain ⟨t, args⟩ := val
      obtain ⟨s2, ht, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
      intro _ _; rw [← hout]
      exact emit_recv_wait_terminate_jump_good hg (Or.inl ⟨rfl, rfl⟩) hemit ht
  · -- 26: wait_timeout
    unfold FnLift.lift_receive at run
    dsimp only at run
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨⟨r, s1⟩, hrd, run⟩ := (bind_eq_ok _ _ _).mp run
    have hg1 := WorkerN.read self input _ idx hg (r, s1) hrd
    obtain ⟨cf, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases cf with
    | Break _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
      intro _ _; rw [← hout]; exact hg1
    | Continue val =>
      obtain ⟨⟨r1, s2⟩, hexc, run⟩ := (bind_eq_ok _ _ _).mp run
      have hg2 := WorkerN.exc_edge s1 input idx hg1 (r1, s2) hexc
      obtain ⟨cf1, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases cf1 with
      | Break _ =>
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
        intro _ _; rw [← hout]; exact hg2
      | Continue val1 =>
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨s3, hp, run⟩ := (bind_eq_ok _ _ _).mp run
        have hg3 := WorkerN.prim0 s2 _ _ _ hg2 s3 hp
        obtain ⟨⟨cont1, s4⟩, hnb, run⟩ := (bind_eq_ok _ _ _).mp run
        have hg4 := WorkerN.new_block s3 hg3 (cont1, s4) hnb
        obtain ⟨si, hsi, run⟩ := (bind_eq_ok _ _ _).mp run
        unfold ssa.lift.receive_wait_instr at hsi
        obtain rfl := Result.ok_injective hsi
        obtain ⟨s5, hemit, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨cf2, _, run⟩ := (bind_eq_ok _ _ _).mp run
        cases cf2 with
        | Break err =>
          obtain ⟨r1, hr1, run⟩ := (bind_eq_ok _ _ _).mp run
          cases err with
          | Ok n => nomatch n
          | Err e =>
            rw [from_residual_err] at hr1
            obtain rfl := Result.ok_injective hr1
            obtain ⟨hres, _⟩ := Prod.mk.inj (Result.ok_injective run)
            rintro ⟨u, hu⟩; rw [← hres] at hu; cases hu
        | Continue val2 =>
          obtain ⟨t, args⟩ := val2
          obtain ⟨s6, ht, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, hout⟩ := Prod.mk.inj (Result.ok_injective run)
          intro _ _; rw [← hout]
          have hgood6 := emit_recv_wait_terminate_jump_good (self := s4) hg4 (Or.inr ⟨val, cont1, rfl, rfl⟩) hemit ht
          have hemit_frame : s5.blocks.val.length = s4.blocks.val.length ∧
              s5.cur = s4.cur ∧
              (∀ k, (∀ c4, s4.cur = some c4 → k ≠ c4.val) → s5.blocks.val[k]? = s4.blocks.val[k]?) := by
            unfold FnLift.emit at hemit
            cases hc4 : s4.cur with
            | none => simp only [hc4] at hemit; obtain rfl := Result.ok_injective hemit; exact ⟨rfl, hc4, fun _ _ => rfl⟩
            | some c4 =>
              simp only [hc4, lift, bind_ok] at hemit
              obtain ⟨⟨_, _⟩, idx4, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
              obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ idx4
              obtain ⟨_, _, hemit⟩ := (bind_eq_ok _ _ _).mp hemit
              obtain rfl := Result.ok_injective hemit
              refine ⟨by dsimp only; rw [alloc.vec.Vec.set_val_eq, List.length_set], rfl, fun k hk => ?_⟩
              dsimp only
              rw [alloc.vec.Vec.set_val_eq, BeamcProofs.Ssa.cast_usize, List.getElem?_set_ne (Ne.symm (hk c4 rfl))]
          refine ⟨hgood6.1, fun hfit => ?_⟩
          have hfit_s6 : s6.blocks.val.length < 2 ^ 32 := hfit
          have htf := terminate_blocks_frame ht
          have hfit_s5 : s5.blocks.val.length < 2 ^ 32 := by rw [← htf.1]; exact hfit_s6
          have hfit_s4 : s4.blocks.val.length < 2 ^ 32 := by rw [← hemit_frame.1]; exact hfit_s5
          have hfit_s3 : s3.blocks.val.length < 2 ^ 32 := by
            have hnbLen : s4.blocks.val.length = s3.blocks.val.length + 1 := by
              unfold FnLift.new_block at hnb; simp only [lift, bind_ok] at hnb
              obtain ⟨bs, hp, hnb⟩ := (bind_eq_ok _ _ _).mp hnb
              obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hnb)
              change bs.val.length = _
              rw [BeamcProofs.Ssa.push_ok _ _ _ hp, List.length_append, List.length_singleton]
            omega
          obtain ⟨hcont_eq, hs4cur, hlen4, hkeep4, blk1, hblk1, hempty1⟩ := new_block_fresh_empty hfit_s3 hnb
          have hlt_cont : cont1.val < s6.blocks.val.length := by
            rw [htf.1, hemit_frame.1]; omega
          refine ⟨(hgood6.2 hfit_s6).1, fun c hc => ?_⟩
          have hce : c = cont1 := Option.some.inj hc.symm; rw [hce]
          refine ⟨hlt_cont, fun blk atK => ?_⟩
          have hne_cur : ∀ c4, s4.cur = some c4 → cont1.val ≠ c4.val := fun c4 hc4 => by
            have := ((hg3.2 hfit_s3).2 c4 (by rwa [← hs4cur])).1; omega
          have hat5 : s5.blocks.val[cont1.val]? = some blk1 := by
            rw [hemit_frame.2.2 cont1.val hne_cur]; exact hblk1
          have hat6 : s6.blocks.val[cont1.val]? = some blk := atK
          have hne5 : ∀ c5, s5.cur = some c5 → cont1.val ≠ c5.val := fun c5 hc5 =>
            hne_cur c5 (hemit_frame.2.1.symm.trans hc5)
          rw [htf.2 cont1.val hne5] at hat6
          obtain rfl := Option.some.inj (hat6.symm.trans hat5)
          intro i hi; rw [hempty1] at hi; cases hi

private theorem lift_receive_ngood_at {self : FnLift} {input : LiftInput}
    {a : Slice beam.BeamArg} {op : U16} {idx : Usize}
    {res : core.result.Result Unit beamc_core.CompileError × FnLift}
    (hg : NGoodLoose self)
    (hvt : res.2.val_types.val.length < 2 ^ 32)
    (run : FnLift.lift_receive self input a op idx = ok res)
    (hop : op = 20#u16 ∨ op = 21#u16 ∨ op = 22#u16 ∨ op = 23#u16 ∨ op = 24#u16 ∨ op = 25#u16 ∨ op = 26#u16)
    (hok : ∃ u, res.1 = .Ok u) :
    NGoodLoose res.2 := by
  rcases hop with rfl | h
  · exact lift_receive_send_ngood self input a idx hg res run
  · exact lift_receive_recv_ngood self input a op idx h hg res run hok hvt

/-- Emitting `ConstFloatBits dst bits` preserves `NGoodLoose` when `dst` is typed `F64`. -/
private theorem emit_const_float_bits_good {self after : FnLift} {dst : ssa.ValId} {bits : U64}
    (hg : NGoodLoose self)
    (hdst : self.val_types.val[dst.val]? = some .F64)
    (run : FnLift.emit self (.ConstFloatBits dst bits) = ok after) :
    NGoodLoose after := by
  unfold FnLift.emit at run
  cases hc : self.cur with
  | none =>
    simp only [hc] at run; obtain rfl := Result.ok_injective run; exact hg
  | some c =>
    simp only [hc, lift, bind_ok] at run
    obtain ⟨⟨sb, back⟩, idxRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨inside, hsbEq, rfl⟩ := vidx_mut_ok _ _ _ _ idxRun
    obtain ⟨v, pushed, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain rfl := Result.ok_injective run
    have hcast : (UScalar.cast .Usize c : Usize).val = c.val := BeamcProofs.Ssa.cast_usize c
    have hsbAt : self.blocks.val[c.val]? = some sb := by
      have := List.getElem?_eq_getElem inside; rw [← hsbEq, hcast] at this; exact this
    have hv : v.val = sb.instrs.val ++ [.ConstFloatBits dst bits] := BeamcProofs.Ssa.push_ok _ _ _ pushed
    have hblocks : (self.blocks.set (UScalar.cast .Usize c) { sb with instrs := v }).val =
        self.blocks.val.set c.val { sb with instrs := v } := by
      rw [alloc.vec.Vec.set_val_eq, hcast]
    refine ⟨?_, fun hfit => ?_⟩
    · change NRowsLoose (self.blocks.set _ _).val; rw [hblocks]
      refine nRowsLoose_set_instrs hg.1 hsbAt ?_ rfl
      intro x mem; change x ∈ v.val at mem; rw [hv] at mem
      rcases List.mem_append.mp mem with old | new
      · exact (hg.1 _ _ hsbAt).1 x old
      · obtain rfl := List.mem_singleton.mp new; trivial
    · have hfit0 : self.blocks.val.length < 2 ^ 32 := by
        change (self.blocks.set _ _).val.length < 2 ^ 32 at hfit
        rwa [hblocks, List.length_set] at hfit
      have hrecv' := hg.2 hfit0
      refine ⟨?_, ?_⟩
      · intro k blk atK
        change (self.blocks.set _ _).val[k]? = some blk at atK; rw [hblocks] at atK
        by_cases hkc : k = c.val
        · subst hkc
          have hlt : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hsbAt).1
          rw [List.getElem?_set_self hlt] at atK
          obtain rfl := Option.some.inj atK
          have hrb := hrecv'.1 c.val sb hsbAt
          have hnoW := (hrecv'.2 c hc).2 sb hsbAt
          refine ⟨?_, ?_, ?_, ?_⟩
          · change WaitOnlyAtEnd v.val; rw [hv]
            exact waitOnlyAtEnd_append_notWait hrb.1 hnoW
          · intro m fl mem; change ssa.SsaInstr.RecvPeek m fl ∈ v.val at mem; rw [hv] at mem
            rcases List.mem_append.mp mem with old | new
            · exact hrb.2.1 m fl old
            · cases List.mem_singleton.mp new
          · intro tm tb mem; change ssa.SsaInstr.RecvWait tm tb ∈ v.val at mem; rw [hv] at mem
            rcases List.mem_append.mp mem with old | new
            · exact hrb.2.2.1 tm tb old
            · cases List.mem_singleton.mp new
          · intro d bits' mem; change ssa.SsaInstr.ConstFloatBits d bits' ∈ v.val at mem; rw [hv] at mem
            rcases List.mem_append.mp mem with old | new
            · exact hrb.2.2.2 d bits' old
            · cases List.mem_singleton.mp new; exact hdst
        · rw [List.getElem?_set_ne (Ne.symm hkc)] at atK
          exact hrecv'.1 k blk atK
      · intro c' hc'
        have hcc' : c' = c := Option.some.inj hc'.symm; rw [hcc']
        have hlt : c.val < self.blocks.val.length := (List.getElem?_eq_some_iff.mp hsbAt).1
        refine ⟨by change c.val < (self.blocks.set _ _).val.length; rw [hblocks, List.length_set]; exact hlt, ?_⟩
        intro blk' atK'
        change (self.blocks.set _ _).val[c.val]? = some blk' at atK'
        rw [hblocks, List.getElem?_set_self hlt] at atK'
        obtain rfl := Option.some.inj atK'
        intro i hi tm tb; change i ∈ v.val at hi; rw [hv] at hi
        rcases List.mem_append.mp hi with old | new
        · exact (hrecv'.2 c hc).2 sb hsbAt i old tm tb
        · obtain rfl := List.mem_singleton.mp new; intro h; cases h

private theorem vt_len_new_val {s s1 : FnLift} {t : ssa.ValType} {d : ssa.ValId}
    (h : FnLift.new_val s t = ok (d, s1)) :
    s.val_types.val.length + 1 = s1.val_types.val.length := by
  unfold FnLift.new_val at h
  obtain ⟨vts, pushed, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  simp only [lift, bind_ok] at h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  change _ = vts.val.length; rw [BeamcProofs.Ssa.push_ok _ _ _ pushed, List.length_append, List.length_singleton]

private theorem vt_len_emit {s s1 : FnLift} {ins : ssa.SsaInstr}
    (h : FnLift.emit s ins = ok s1) : s1.val_types = s.val_types := by
  unfold FnLift.emit at h
  cases hc : s.cur with
  | none => simp only [hc] at h; obtain rfl := Result.ok_injective h; rfl
  | some c =>
    simp only [hc, lift, bind_ok] at h
    obtain ⟨⟨_, _⟩, idxRun, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ idxRun
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain rfl := Result.ok_injective h; rfl

private theorem vt_len_prim1 {s s1 : FnLift} {op : ssa.PrimOp} {args : alloc.vec.Vec ssa.ValId}
    {t : ssa.ValType} {fail : Option ssa.BlockId} {d : ssa.ValId}
    (h : FnLift.prim1 s op args t fail = ok (d, s1)) :
    s.val_types.val.length + 1 = s1.val_types.val.length := by
  unfold FnLift.prim1 at h
  obtain ⟨⟨_, sm⟩, nv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨se, em, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rw [vt_len_emit em]; exact vt_len_new_val nv

private theorem vt_len_write {s s1 : FnLift} {input : LiftInput} {a : beam.BeamArg}
    {v : ssa.ValId} {idx : Usize} {r : core.result.Result Unit beamc_core.CompileError}
    (h : FnLift.write s input a v idx = ok (r, s1)) : s1.val_types = s.val_types := by
  unfold FnLift.write at h
  obtain ⟨rid, _, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rid with
  | none =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
  | some _ =>
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl

private theorem vt_len_new_block {s s1 : FnLift} {t : ssa.BlockId}
    (h : FnLift.new_block s = ok (t, s1)) : s1.val_types = s.val_types := by
  unfold FnLift.new_block at h
  simp only [lift, bind_ok] at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl

private theorem vt_len_emit_in {s s1 : FnLift} {b : U32} {ins : ssa.SsaInstr}
    (h : FnLift.emit_in s b ins = ok s1) : s1.val_types = s.val_types := by
  unfold FnLift.emit_in at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain rfl := Result.ok_injective h; rfl

private theorem vt_len_trampoline {s s1 : FnLift} {input : LiftInput} {lab : U32} {idx : Usize}
    {r : core.result.Result ssa.BlockId beamc_core.CompileError}
    (h : FnLift.trampoline s input lab idx = ok (r, s1)) : s1.val_types = s.val_types := by
  unfold FnLift.trampoline at h
  obtain ⟨rt, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
  cases rt with
  | Err _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    obtain rfl := Result.ok_injective hcf
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl
  | Ok _ =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
    obtain rfl := Result.ok_injective hcf
    obtain ⟨⟨_, s2⟩, nb, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [lift, bind_ok] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    dsimp only; exact vt_len_new_block nb

private theorem vt_len_exc_edge {s s1 : FnLift} {input : LiftInput} {idx : Usize}
    {r : core.result.Result (Option ssa.BlockId) beamc_core.CompileError}
    (h : FnLift.exc_edge s input idx = ok (r, s1)) : s.val_types.val.length ≤ s1.val_types.val.length := by
  cases he : s.hstack.val with
  | nil =>
    have he' := BeamcProofs.Sim.BeamToSsa.LiftF0Rows.exc_edge_empty s input idx he
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective (he'.symm.trans h)); exact Nat.le_refl _
  | cons _ _ =>
    unfold FnLift.exc_edge at h
    simp only [alloc.vec.Vec.is_empty, bind_ok] at h
    have hne : decide (s.hstack.length = 0) = false := by simp [alloc.vec.Vec.length, he]
    rw [hne] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, lab, is_catch⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
    simp only [uncurry_apply_pair] at h
    cases is_catch
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨m', s2⟩, tr, h⟩ := (bind_eq_ok _ _ _).mp h
      have htr := vt_len_trampoline tr
      obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
      cases m' with
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rw [htr]
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rw [htr]
    · simp only [↓reduceIte] at h
      obtain ⟨res, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨cf, hcf, h⟩ := (bind_eq_ok _ _ _).mp h
      cases res with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact Nat.le_refl _
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        split at h
        · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact Nat.le_refl _
        · obtain ⟨⟨_, s2⟩, nb, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨⟨_, s3⟩, nv, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨s4, ei, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨r1, _, h⟩ := (bind_eq_ok _ _ _).mp h
          obtain ⟨cf1, hcf1, h⟩ := (bind_eq_ok _ _ _).mp h
          have hle4 : s.val_types.val.length ≤ s4.val_types.val.length := by
            rw [vt_len_emit_in ei]
            have := vt_len_new_val nv
            rw [vt_len_new_block nb] at this; omega
          cases r1 with
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
            obtain rfl := Result.ok_injective hcf1
            obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
            simp only [lift, bind_ok] at h
            obtain ⟨⟨_, _⟩, _, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hle4
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
            obtain rfl := Result.ok_injective hcf1
            obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hle4

private theorem vt_len_push_lit {s s1 : FnLift} {n : ssa.LitNode} {lit : U32}
    (h : FnLift.push_lit s n = ok (lit, s1)) : s1.val_types = s.val_types := by
  unfold FnLift.push_lit at h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); rfl

private theorem vt_len_emit_const {s s1 : FnLift} {c : ssa.lift.TermConstant} {v : ssa.ValId}
    (h : FnLift.emit_constant s c = ok (v, s1)) : s.val_types.val.length ≤ s1.val_types.val.length := by
  unfold FnLift.emit_constant at h
  obtain ⟨⟨_, sm⟩, nv, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨se, em, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  rw [vt_len_emit em]; have := vt_len_new_val nv; omega

private theorem vt_len_const_small {s s1 : FnLift} {v : I64} {vi : ssa.ValId}
    (h : FnLift.const_small s v = ok (vi, s1)) : s.val_types.val.length ≤ s1.val_types.val.length := by
  unfold FnLift.const_small at h
  obtain ⟨b, _, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · exact vt_len_emit_const h
  · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨⟨_, sl⟩, pl, h⟩ := (bind_eq_ok _ _ _).mp h
    have := vt_len_emit_const h; rw [vt_len_push_lit pl] at this; exact this

private theorem vt_len_const_atom_g {s s1 : FnLift} {g : U32} {vi : ssa.ValId}
    (h : FnLift.const_atom_g s g = ok (vi, s1)) : s.val_types.val.length ≤ s1.val_types.val.length := by
  unfold FnLift.const_atom_g at h; exact vt_len_emit_const h

private theorem vt_len_read {s s1 : FnLift} {input : LiftInput} {a : beam.BeamArg} {idx : Usize}
    {r : core.result.Result ssa.ValId beamc_core.CompileError}
    (h : FnLift.read s input a idx = ok (r, s1)) : s.val_types.val.length ≤ s1.val_types.val.length := by
  unfold FnLift.read at h
  obtain ⟨o, _, h⟩ := (bind_eq_ok _ _ _).mp h
  cases o with
  | some _ =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact Nat.le_refl _
  | none =>
    cases a with
    | LiteralInt _ =>
      obtain ⟨⟨_, _⟩, cs, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact vt_len_const_small cs
    | BigInt _ =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, sl⟩, pl, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, ec, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have := vt_len_emit_const ec; rw [vt_len_push_lit pl] at this; exact this
    | Atom _ =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, ca, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact vt_len_const_atom_g ca
    | LiteralRef _ =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, ec, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact vt_len_emit_const ec
    | FloatBits _ =>
      obtain ⟨⟨_, sl⟩, pl, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, ec, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have := vt_len_emit_const ec; rw [vt_len_push_lit pl] at this; exact this
    | Unsigned _ =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      split at h
      · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact Nat.le_refl _
      · obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨⟨_, _⟩, cs, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact vt_len_const_small cs
    | Nil =>
      obtain ⟨⟨_, _⟩, ec, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact vt_len_emit_const ec
    | Char _ =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨⟨_, _⟩, cs, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact vt_len_const_small cs
    | _ =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact Nat.le_refl _

private theorem vt_len_read_f {s s1 : FnLift} {input : LiftInput} {a : beam.BeamArg} {idx : Usize}
    {r : core.result.Result ssa.ValId beamc_core.CompileError}
    (h : FnLift.read_f s input a idx = ok (r, s1)) : s.val_types.val.length ≤ s1.val_types.val.length := by
  unfold FnLift.read_f at h
  cases a with
  | FReg _ =>
    simp only at h
    obtain ⟨rid, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases rid with
    | none =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact Nat.le_refl _
    | some _ =>
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact Nat.le_refl _
  | FloatBits _ =>
    simp only [bind_ok] at h
    obtain ⟨⟨_, sm⟩, nv, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨se, em, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    rw [vt_len_emit em]; have := vt_len_new_val nv; omega
  | LiteralRef _ =>
    obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
    obtain ⟨node, _, h⟩ := (bind_eq_ok _ _ _).mp h
    cases node with
    | FloatBits _ =>
      simp only [bind_ok] at h
      obtain ⟨⟨_, sm⟩, nv, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨se, em, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      rw [vt_len_emit em]; have := vt_len_new_val nv; omega
    | _ =>
      simp only [bind_ok] at h
      obtain ⟨⟨rr, sr⟩, rd, h⟩ := (bind_eq_ok _ _ _).mp h
      have hsr := vt_len_read rd
      obtain ⟨cf, cfRun, h⟩ := (bind_eq_ok _ _ _).mp h
      cases rr with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hsr
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [lift, bind_ok] at h
        obtain ⟨⟨_, sp⟩, pr, h⟩ := (bind_eq_ok _ _ _).mp h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have := vt_len_prim1 pr; omega
  | _ =>
    simp only [bind_ok] at h
    obtain ⟨⟨rr, sr⟩, rd, h⟩ := (bind_eq_ok _ _ _).mp h
    have hsr := vt_len_read rd
    obtain ⟨cf, cfRun, h⟩ := (bind_eq_ok _ _ _).mp h
    cases rr with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h); exact hsr
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      simp only [lift, bind_ok] at h
      obtain ⟨⟨_, sp⟩, pr, h⟩ := (bind_eq_ok _ _ _).mp h
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      have := vt_len_prim1 pr; omega

/-- `FnLift.read_f` preserves `NGoodLoose` (handling both `ConstFloatBits` with `F64` typing
and the `FloatUnbox` fallback). -/
private theorem read_f_ngood {self after : FnLift} {input : LiftInput} {a : beam.BeamArg}
    {idx : Usize} {res : core.result.Result ssa.ValId beamc_core.CompileError}
    (hg : NGoodLoose self) (hvt : after.val_types.val.length < 2 ^ 32)
    (run : FnLift.read_f self input a idx = ok (res, after)) : NGoodLoose after := by
  unfold FnLift.read_f at run
  cases a with
  | FReg _ =>
    simp only at run
    obtain ⟨rid, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases rid with
    | none =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact hg
    | some _ =>
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact hg
  | FloatBits b =>
    simp only [bind_ok] at run
    obtain ⟨⟨d, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨s2, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    have hvt0 : self.val_types.val.length < 2 ^ 32 := by
      have := vt_len_new_val valRun; rw [vt_len_emit emitRun] at hvt; omega
    exact emit_const_float_bits_good (WorkerN.new_val self .F64 hg _ valRun) (new_val_at hvt0 valRun).1 emitRun
  | LiteralRef i =>
    obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
    obtain ⟨node, _, run⟩ := (bind_eq_ok _ _ _).mp run
    cases node with
    | FloatBits b =>
      simp only [bind_ok] at run
      obtain ⟨⟨d, s1⟩, valRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨s2, emitRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      have hvt0 : self.val_types.val.length < 2 ^ 32 := by
        have := vt_len_new_val valRun; rw [vt_len_emit emitRun] at hvt; omega
      exact emit_const_float_bits_good (WorkerN.new_val self .F64 hg _ valRun) (new_val_at hvt0 valRun).1 emitRun
    | _ =>
      simp only [bind_ok] at run
      obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
      have hg1 := WorkerN.read self input (.LiteralRef i) idx hg _ readRun
      obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact hg1
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
        obtain rfl := Result.ok_injective cfRun
        simp only [lift, bind_ok] at run
        obtain ⟨⟨_, s2⟩, primRun, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact WorkerN.prim1 s1 .FloatUnbox _ .F64 none hg1 _ primRun
  | _ =>
    simp only [bind_ok] at run
    obtain ⟨⟨r, s1⟩, readRun, run⟩ := (bind_eq_ok _ _ _).mp run
    have hg1 := WorkerN.read self input _ idx hg _ readRun
    obtain ⟨cf, cfRun, run⟩ := (bind_eq_ok _ _ _).mp run
    cases r with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact hg1
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      simp only [lift, bind_ok] at run
      obtain ⟨⟨_, s2⟩, primRun, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      exact WorkerN.prim1 s1 .FloatUnbox _ .F64 none hg1 _ primRun

/-- `FnLift.lift_float` (`96..102`) preserves `NGoodLoose` when the final `val_types` fits in `u32`. -/
private theorem lift_float_ngood (self : FnLift) (input : LiftInput) (a : Slice beam.BeamArg)
    (op : U16) (idx : Usize) :
    HoldsN (FnLift.lift_float self input a op idx)
      (fun out => out.2.val_types.val.length < 2 ^ 32 → NGoodLoose out.2)
      (NGoodLoose self) := by
  intro hg out run hvt
  have hrf_ok : ∀ {s s1 : FnLift} {arg : beam.BeamArg}
      {r : core.result.Result ssa.ValId beamc_core.CompileError},
      FnLift.read_f s input arg idx = ok (r, s1) →
      NGoodLoose s → s1.val_types.val.length < 2 ^ 32 → NGoodLoose s1 :=
    fun r hgs hv => read_f_ngood hgs hv r
  have hwrap : ∀ {s : FnLift} {r : core.result.Result Unit beamc_core.CompileError}
      {out' : core.result.Result Unit beamc_core.CompileError × FnLift},
      (do
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok (), s)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame beamc_core.CompileError) residual
          ok (r2, s)) = ok out' → out'.2 = s := by
    intro s r out' h
    obtain ⟨cf, cfRun, h⟩ := (bind_eq_ok _ _ _).mp h
    cases r with
    | Ok _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch] at cfRun
      obtain rfl := Result.ok_injective cfRun
      obtain ⟨_, _, h⟩ := (bind_eq_ok _ _ _).mp h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  have hstep_write : ∀ {s s1 : FnLift} {arg : beam.BeamArg} {v : ssa.ValId}
      {out' : core.result.Result Unit beamc_core.CompileError × FnLift},
      FnLift.write s input arg v idx = ok (out'.1, s1) → out'.2 = s1 → True := fun _ _ => trivial
  unfold FnLift.lift_float at run
  have hdone : out.2.val_types.val.length < 2 ^ 32 → NGoodLoose out.2 := by
    intro hvt'
    by_cases h96 : op = 96#u16
    · subst h96; dsimp only at run
      obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨src_f, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨ba1, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨dst_f, _, run⟩ := (bind_eq_ok _ _ _).mp run
      cases src_f <;> cases dst_f <;> simp only [↓reduceIte, Bool.false_eq_true] at run
      · obtain ⟨⟨r0, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r0 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact WorkerN.read self input ba idx hg _ rd
        | Ok v =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨⟨rw0, s2⟩, wr, run⟩ := (bind_eq_ok _ _ _).mp run
          have hs2 := hwrap run; rw [hs2]
          exact WorkerN.write s1 input ba1 v idx (WorkerN.read self input ba idx hg _ rd) (rw0, s2) wr
      · obtain ⟨⟨r0, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r0 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact read_f_ngood hg hvt' rd
        | Ok v =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨⟨rw0, s2⟩, wr, run⟩ := (bind_eq_ok _ _ _).mp run
          have hs2 := hwrap run; rw [hs2] at hvt' ⊢
          have hvt1 : s1.val_types.val.length < 2 ^ 32 := by rw [← vt_len_write wr]; exact hvt'
          exact WorkerN.write s1 input ba1 v idx (read_f_ngood hg hvt1 rd) (rw0, s2) wr
      · obtain ⟨⟨r0, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r0 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact read_f_ngood hg hvt' rd
        | Ok v =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨d, s2⟩, pr, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨rw0, s3⟩, wr, run⟩ := (bind_eq_ok _ _ _).mp run
          have hs3 := hwrap run; rw [hs3] at hvt' ⊢
          have hvt2 : s2.val_types.val.length < 2 ^ 32 := by rw [← vt_len_write wr]; exact hvt'
          have hvt1 : s1.val_types.val.length < 2 ^ 32 := by have := vt_len_prim1 pr; omega
          exact WorkerN.write s2 input ba1 d idx
            (WorkerN.prim1 s1 .FloatBox _ .Term none (read_f_ngood hg hvt1 rd) _ pr) (rw0, s3) wr
      · obtain ⟨⟨r0, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r0 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          exact read_f_ngood hg hvt' rd
        | Ok v =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
          obtain rfl := Result.ok_injective hcf
          obtain ⟨⟨rw0, s2⟩, wr, run⟩ := (bind_eq_ok _ _ _).mp run
          have hs2 := hwrap run; rw [hs2] at hvt' ⊢
          have hvt1 : s1.val_types.val.length < 2 ^ 32 := by rw [← vt_len_write wr]; exact hvt'
          exact WorkerN.write s1 input ba1 v idx (read_f_ngood hg hvt1 rd) (rw0, s2) wr
    by_cases h97 : op = 97#u16
    · subst h97; dsimp only at run
      obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨r0, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
      have hg1 := WorkerN.read self input ba idx hg _ rd
      obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact hg1
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨⟨r1, s2⟩, ex, run⟩ := (bind_eq_ok _ _ _).mp run
        have hg2 := WorkerN.exc_edge s1 input idx hg1 _ ex
        obtain ⟨cf1, hcf1, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r1 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run); exact hg2
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨d, s3⟩, pr, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨ba1, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨rw0, s4⟩, wr, run⟩ := (bind_eq_ok _ _ _).mp run
          have hs4 := hwrap run; rw [hs4]
          exact WorkerN.write s3 input ba1 d idx (WorkerN.prim1 s2 .FloatFromTerm _ .F64 _ hg2 _ pr) (rw0, s4) wr
    by_cases h102 : op = 102#u16
    · subst h102; dsimp only at run
      obtain ⟨ba, _, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨⟨r0, s1⟩, rd, run⟩ := (bind_eq_ok _ _ _).mp run
      obtain ⟨cf, hcf, run⟩ := (bind_eq_ok _ _ _).mp run
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
        exact read_f_ngood hg hvt' rd
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨⟨r1, s2⟩, ex, run⟩ := (bind_eq_ok _ _ _).mp run
        obtain ⟨cf1, hcf1, run⟩ := (bind_eq_ok _ _ _).mp run
        cases r1 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective run)
          have hvt1 : s1.val_types.val.length < 2 ^ 32 := by have := vt_len_exc_edge ex; omega
          exact WorkerN.exc_edge s1 input idx (read_f_ngood hg hvt1 rd) _ ex
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨d, s3⟩, pr, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨ba1, _, run⟩ := (bind_eq_ok _ _ _).mp run
          obtain ⟨⟨rw0, s4⟩, wr, run⟩ := (bind_eq_ok _ _ _).mp run
          have hs4 := hwrap run; rw [hs4] at hvt' ⊢
          have hvt3 : s3.val_types.val.length < 2 ^ 32 := by rw [← vt_len_write wr]; exact hvt'
          have hvt2 : s2.val_types.val.length < 2 ^ 32 := by have := vt_len_prim1 pr; omega
          have hvt1 : s1.val_types.val.length < 2 ^ 32 := by have := vt_len_exc_edge ex; omega
          exact WorkerN.write s3 input ba1 d idx
            (WorkerN.prim1 s2 (.FloatArith .Neg) _ .F64 _
              (WorkerN.exc_edge s1 input idx (read_f_ngood hg hvt1 rd) _ ex) _ pr) (rw0, s4) wr
    have hbin : ∀ {fop : ssa.FloatOp},
        (do
          let ba ← Slice.index_usize a 1#usize
          let (r, s1) ← FnLift.read_f self input ba idx
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue val => do
            let ba1 ← Slice.index_usize a 2#usize
            let (r1, s2) ← FnLift.read_f s1 input ba1 idx
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | .Continue val1 => do
              let (r2, s3) ← FnLift.exc_edge s2 input idx
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | .Continue val2 => do
                let y ← lift (Std.Array.to_slice (Array.make 2#usize [val, val1] : Array ssa.ValId 2#usize))
                let ret := alloc.slice.Slice.into_vec y
                let (d, s4) ← FnLift.prim1 s3 (ssa.PrimOp.FloatArith fop) ret ssa.ValType.F64 val2
                let ba2 ← Slice.index_usize a 3#usize
                let (r3, s5) ← FnLift.write s4 input ba2 d idx
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | .Continue _ => ok (.Ok (), s5)
                | .Break res => do
                  let r4 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Unit (core.convert.FromSame beamc_core.CompileError) res
                  ok (r4, s5)
              | .Break res => do
                let r3 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Unit (core.convert.FromSame beamc_core.CompileError) res
                ok (r3, s3)
            | .Break res => do
              let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                Unit (core.convert.FromSame beamc_core.CompileError) res
              ok (r2, s2)
          | .Break res => do
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Unit (core.convert.FromSame beamc_core.CompileError) res
            ok (r1, s1)) = ok out → NGoodLoose out.2 := by
      intro fop br
      obtain ⟨ba, _, br⟩ := (bind_eq_ok _ _ _).mp br
      obtain ⟨⟨r0, s1⟩, rd, br⟩ := (bind_eq_ok _ _ _).mp br
      obtain ⟨cf, hcf, br⟩ := (bind_eq_ok _ _ _).mp br
      cases r0 with
      | Err _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective br)
        exact read_f_ngood hg hvt' rd
      | Ok _ =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
        obtain rfl := Result.ok_injective hcf
        obtain ⟨ba1, _, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨⟨r1, s2⟩, rd1, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨cf1, hcf1, br⟩ := (bind_eq_ok _ _ _).mp br
        cases r1 with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective br)
          have hvt1 : s1.val_types.val.length < 2 ^ 32 := by have := vt_len_read_f rd1; omega
          exact read_f_ngood (read_f_ngood hg hvt1 rd) hvt' rd1
        | Ok _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf1
          obtain rfl := Result.ok_injective hcf1
          obtain ⟨⟨r2, s3⟩, ex, br⟩ := (bind_eq_ok _ _ _).mp br
          obtain ⟨cf2, hcf2, br⟩ := (bind_eq_ok _ _ _).mp br
          cases r2 with
          | Err _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
            obtain rfl := Result.ok_injective hcf2
            obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective br)
            have hvt2 : s2.val_types.val.length < 2 ^ 32 := by have := vt_len_exc_edge ex; omega
            have hvt1 : s1.val_types.val.length < 2 ^ 32 := by have := vt_len_read_f rd1; omega
            exact WorkerN.exc_edge s2 input idx (read_f_ngood (read_f_ngood hg hvt1 rd) hvt2 rd1) _ ex
          | Ok _ =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf2
            obtain rfl := Result.ok_injective hcf2
            obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
            obtain ⟨⟨d, s4⟩, pr, br⟩ := (bind_eq_ok _ _ _).mp br
            obtain ⟨ba2, _, br⟩ := (bind_eq_ok _ _ _).mp br
            obtain ⟨⟨rw0, s5⟩, wr, br⟩ := (bind_eq_ok _ _ _).mp br
            have hs5 := hwrap br; rw [hs5] at hvt' ⊢
            have hvt4 : s4.val_types.val.length < 2 ^ 32 := by rw [← vt_len_write wr]; exact hvt'
            have hvt3 : s3.val_types.val.length < 2 ^ 32 := by have := vt_len_prim1 pr; omega
            have hvt2 : s2.val_types.val.length < 2 ^ 32 := by have := vt_len_exc_edge ex; omega
            have hvt1 : s1.val_types.val.length < 2 ^ 32 := by have := vt_len_read_f rd1; omega
            exact WorkerN.write s4 input ba2 d idx
              (WorkerN.prim1 s3 (.FloatArith fop) _ .F64 _
                (WorkerN.exc_edge s2 input idx (read_f_ngood (read_f_ngood hg hvt1 rd) hvt2 rd1) _ ex) _ pr) (rw0, s5) wr
    by_cases h98 : op = 98#u16
    · subst h98; dsimp only at run
      obtain ⟨fop, _, run⟩ := (bind_eq_ok _ _ _).mp run; exact hbin run
    by_cases h99 : op = 99#u16
    · subst h99; dsimp only at run
      obtain ⟨fop, _, run⟩ := (bind_eq_ok _ _ _).mp run; exact hbin run
    by_cases h100 : op = 100#u16
    · subst h100; dsimp only at run
      obtain ⟨fop, _, run⟩ := (bind_eq_ok _ _ _).mp run; exact hbin run
    by_cases h101 : op = 101#u16
    · subst h101; dsimp only at run
      obtain ⟨fop, _, run⟩ := (bind_eq_ok _ _ _).mp run; exact hbin run
    have b96 : op.bv ≠ 96#16 := fun e => h96 (by cases op; exact congrArg UScalar.mk e)
    have b97 : op.bv ≠ 97#16 := fun e => h97 (by cases op; exact congrArg UScalar.mk e)
    have b98 : op.bv ≠ 98#16 := fun e => h98 (by cases op; exact congrArg UScalar.mk e)
    have b99 : op.bv ≠ 99#16 := fun e => h99 (by cases op; exact congrArg UScalar.mk e)
    have b100 : op.bv ≠ 100#16 := fun e => h100 (by cases op; exact congrArg UScalar.mk e)
    have b101 : op.bv ≠ 101#16 := fun e => h101 (by cases op; exact congrArg UScalar.mk e)
    have b102 : op.bv ≠ 102#16 := fun e => h102 (by cases op; exact congrArg UScalar.mk e)
    split at run <;> first | (exfalso; simp_all) | (cases run)
  exact hdone hvt

private theorem lift_float_ngood_at {self : FnLift} {input : LiftInput}
    {a : Slice beam.BeamArg} {op : U16} {idx : Usize}
    {res : core.result.Result Unit beamc_core.CompileError × FnLift}
    (hg : NGoodLoose self)
    (run : FnLift.lift_float self input a op idx = ok res)
    (hvt : res.2.val_types.val.length < 2 ^ 32) : NGoodLoose res.2 :=
  lift_float_ngood self input a op idx hg res run hvt

private theorem ok_of_branch_continue {r : core.result.Result Unit beamc_core.CompileError} {u : Unit}
    (h : core.result.Result.Insts.CoreOpsTry.branch r = ok (core.ops.control_flow.ControlFlow.Continue u)) :
    ∃ v, r = .Ok v := by
  cases r with
  | Ok v => exact ⟨v, rfl⟩
  | Err _ => simp [core.result.Result.Insts.CoreOpsTry.branch] at h

private theorem not_ok_of_from_residual {residual : core.result.Result Never beamc_core.CompileError} {w : Usize}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Usize
      (core.convert.FromSame beamc_core.CompileError) residual = ok (core.result.Result.Ok w)) : False := by
  cases residual with
  | Ok n => nomatch n
  | Err _ => rw [from_residual_err] at h; cases Result.ok_injective h

/-- Executing one certified instruction preserves `NGoodLoose` whenever it returns `.Ok`. -/
private theorem holdsN_qmono {α : Type} {act : Result α} {P : Prop} {Q Q' : α → Prop}
    (h : HoldsN act Q P) (hq : ∀ x, Q x → Q' x) : HoldsN act Q' P :=
  fun hp x hr => hq x (h hp x hr)

private theorem holdsN_lift_fun_call_any {self : FnLift} {input : LiftInput} {a : Slice beam.BeamArg}
    {op : U16} {idx b : Usize} :
    HoldsN (FnLift.lift_fun_call self input a op idx b)
      (fun out => (∃ s, out.1 = .Ok s) → out.2.val_types.val.length < 2 ^ 32 → NGoodLoose out.2)
      (NGoodLoose self) :=
  fun hg out hr _ _ => WorkerN.lift_fun_call self input a op idx b hg out hr

theorem lift_instr_ngood {self after : FnLift} {input : LiftInput} {idx b : Usize}
    {step : Usize} (good : NGoodLoose self)
    (hvt : after.val_types.val.length < 2 ^ 32)
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (run : FnLift.lift_instr self input idx b = ok (.Ok step, after)) :
    NGoodLoose after := by
  refine (show HoldsN (FnLift.lift_instr self input idx b)
    (fun out => (∃ s, out.1 = .Ok s) → out.2.val_types.val.length < 2 ^ 32 → NGoodLoose out.2)
    (NGoodLoose self) from ?_) good (core.result.Result.Ok step, after) run ⟨step, rfl⟩ hvt
  unfold FnLift.lift_instr
  refine holdsN_bind fun _ ins insAt => ?_
  have insMem : ins ∈ input.m.code.val := by
    obtain ⟨inside, rfl⟩ := vidx_ok _ _ _ insAt
    exact List.getElem_mem inside
  repeat' first
    | (apply holdsN_ok; intro hp _ _; exact hp)
    | (apply holdsN_ok; intro _ ⟨_, h⟩ _; cases h)
    | (dsimp only; exact holdsN_lift_fun_call_any)
    | narrow_step
  all_goals first
    | assumption
    | (apply holdsN_ok; intro hp _ _; exact hp)
    | (apply holdsN_ok; intro _ ⟨_, h⟩ _; cases h)
    | (first
       | (exact ⟨And.right (by assumption), FinishN.finish_return_recv _ _ (And.right (And.left (by assumption))) (by assumption)⟩)
       | (exact ⟨And.right (by assumption), FinishN.finish_raise_recv _ _ _ (And.right (And.left (by assumption))) (by assumption)⟩)
       | (exact ⟨And.right (by assumption), FinishN.finish_jump_recv _ _ _ (And.right (And.left (by assumption))) (by assumption)⟩)
       | (exact ⟨And.right (by assumption), FinishN.finish_switch_recv _ _ _ _ _ _ (And.right (And.left (by assumption))) (by assumption)⟩)
       | (exact ⟨And.right (by assumption), FinishN.finish_tail_call_recv _ _ _ (And.right (And.left (by assumption))) (by assumption)⟩))
    | (exact False.elim (not_ok_of_from_residual (by assumption)))
    | (exact lift_float_ngood_at good (by assumption) (by assumption))
    | (exact fun hg out hr _ hvt => lift_float_ngood_at hg hr hvt)
    | (refine lift_receive_ngood_at good ?_ (by assumption) ?_ ?_
       · assumption
       · have ho : ins.opcode = _ := LiftHandlerOrigin.op_of_bv (by assumption)
         rw [ho]; decide
       · dsimp only; exact ok_of_branch_continue (by assumption))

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

private theorem vt_le_of_lift_block_loop2 {input : LiftInput} {b : Usize}
    {self after : FnLift} {i : Usize} {res : core.result.Result Unit beamc_core.CompileError}
    (run : FnLift.lift_block_loop2 self input.atoms input.extra input.m input.mc input.lits b i =
      ok (res, after)) :
    self.val_types.val.length ≤ after.val_types.val.length := by
  unfold FnLift.lift_block_loop2 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun c : FnLift × Usize => self.val_types.val.length ≤ c.1.val_types.val.length)
    (fun out => self.val_types.val.length ≤ out.2.val_types.val.length)
    ?_ ?_ (self, i) (res, after) (Nat.le_refl _) run
  · rintro ⟨s, j⟩ ⟨s1, j1⟩ inv stepRun
    obtain ⟨_, instrRun⟩ := block_loop2_cont stepRun
    exact Nat.le_trans inv (lift_instr_grows instrRun).types.length_le
  · rintro ⟨s, j⟩ ⟨r, fin⟩ inv doneRun
    exact Nat.le_trans inv (block_finish_grows doneRun).types.length_le

private theorem vt_le_of_lift_block {self after : FnLift} {input : LiftInput} {b : Usize}
    (run : FnLift.lift_block self input b = ok (core.result.Result.Ok (), after)) :
    self.val_types.val.length ≤ after.val_types.val.length := by
  unfold FnLift.lift_block at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, v8, _, _, _⟩, clearRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have hclear : v8 = self.val_types := by
    unfold FnLift.lift_block_loop0 at clearRun
    refine LiftEmissionGrowth.post_loop
      (body := fun (c : FnLift × Usize) => FnLift.lift_block_loop0.body c.1 c.2)
      (invariant := fun (c : FnLift × Usize) => c.1.val_types = self.val_types)
      (property := fun out => out.2.2.2.2.2.2.2.2.2.2.2.1 = self.val_types)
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
  have h := vt_le_of_lift_block_loop2 run
  dsimp only at h
  rwa [hclear] at h

theorem lift_block_loop2_ngood {input : LiftInput} {b : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    {self after : FnLift} {i : Usize}
    (hvt : after.val_types.val.length < 2 ^ 32)
    (run : FnLift.lift_block_loop2 self input.atoms input.extra input.m input.mc input.lits b i =
      ok (core.result.Result.Ok (), after)) :
    NGoodLoose self → NGoodLoose after := by
  intro okS
  unfold FnLift.lift_block_loop2 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun c : FnLift × Usize => c.1.val_types.val.length < 2 ^ 32 → NGoodLoose c.1)
    (fun out => out.1 = core.result.Result.Ok () → out.2.val_types.val.length < 2 ^ 32 → NGoodLoose out.2)
    ?_ ?_ (self, i) (core.result.Result.Ok (), after)
    (fun _ => okS) run rfl hvt
  · rintro ⟨s, j⟩ ⟨s1, j1⟩ inv stepRun hs1Vt
    obtain ⟨_, instrRun⟩ := block_loop2_cont stepRun
    have hsVt : s.val_types.val.length < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (lift_instr_grows instrRun).types.length_le hs1Vt
    exact lift_instr_ngood (inv hsVt) hs1Vt code instrRun
  · rintro ⟨s, j⟩ ⟨res, fin⟩ inv doneRun hres hfinVt
    dsimp only at hres; subst hres
    have hsVt : s.val_types.val.length < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (block_finish_grows doneRun).types.length_le hfinVt
    exact block_loop2_done_ok (inv hsVt) doneRun

private def PendingNoWait (s : FnLift) (b : Nat) : Prop :=
  (∀ (b1 b2 : Nat) (id : U32), b1 ≠ b2 →
    s.ssa_of.val[b1]? = some id → id ≠ ssa.program.NONE → s.ssa_of.val[b2]? ≠ some id) ∧
  (∀ (b' : Nat) (id : U32), b ≤ b' →
    s.ssa_of.val[b']? = some id → id ≠ ssa.program.NONE →
    id.val < s.blocks.val.length ∧
    ∀ (blk : ssa.SsaBlock), s.blocks.val[id.val]? = some blk →
      ∀ i ∈ blk.instrs.val, ∀ tm tb, i ≠ .RecvWait tm tb)

private theorem lift_block_loop2_grows {input : LiftInput} {b : Usize}
    {self after : FnLift} {i : Usize} {res : core.result.Result Unit beamc_core.CompileError}
    (run : FnLift.lift_block_loop2 self input.atoms input.extra input.m input.mc input.lits b i =
      ok (res, after)) : Grows self after := by
  unfold FnLift.lift_block_loop2 at run
  refine BeamcProofs.Opt.Escape.loop_success _
    (fun c : FnLift × Usize => Grows self c.1)
    (fun out => Grows self out.2)
    ?_ ?_ (self, i) (res, after) (Grows.refl self) run
  · rintro ⟨s, j⟩ ⟨s1, j1⟩ inv stepRun
    obtain ⟨_, instrRun⟩ := block_loop2_cont stepRun
    exact inv.trans (lift_instr_grows instrRun)
  · rintro ⟨s, j⟩ ⟨r, fin⟩ inv doneRun
    exact inv.trans (block_finish_grows doneRun)

theorem lift_block_ngood {self after : FnLift} {input : LiftInput} {b : Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (hvt : after.val_types.val.length < 2 ^ 32)
    (hcur : ∀ (c : U32), self.ssa_of.val[b.val]? = some c →
      self.blocks.val.length < 2 ^ 32 →
      c.val < self.blocks.val.length ∧
      ∀ (blk : ssa.SsaBlock), self.blocks.val[c.val]? = some blk →
        ∀ i ∈ blk.instrs.val, ∀ tm tb, i ≠ .RecvWait tm tb)
    (run : FnLift.lift_block self input b = ok (core.result.Result.Ok (), after)) :
    NGoodLoose self → NGoodLoose after ∧
      after.ssa_of = self.ssa_of ∧
      self.blocks.val.length ≤ after.blocks.val.length ∧
      (2 ^ 32 ≤ after.blocks.val.length ∨
        ∀ (c : U32), c.val < self.blocks.val.length → self.ssa_of.val[b.val]? ≠ some c →
          after.blocks.val[c.val]? = self.blocks.val[c.val]?) := by
  intro good
  unfold FnLift.lift_block at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, v7, v8, v9, _, _⟩, clearRun, run⟩ := (bind_eq_ok _ _ _).mp run
  have hclear : v7 = self.blocks ∧ v8 = self.val_types ∧ v9 = self.ssa_of := by
    unfold FnLift.lift_block_loop0 at clearRun
    refine LiftEmissionGrowth.post_loop
      (body := fun (c : FnLift × Usize) => FnLift.lift_block_loop0.body c.1 c.2)
      (invariant := fun (c : FnLift × Usize) =>
        c.1.blocks = self.blocks ∧ c.1.val_types = self.val_types ∧ c.1.ssa_of = self.ssa_of)
      (property := fun out =>
        out.2.2.2.2.2.2.2.2.2.2.1 = self.blocks ∧
        out.2.2.2.2.2.2.2.2.2.2.2.1 = self.val_types ∧
        out.2.2.2.2.2.2.2.2.2.2.2.2.1 = self.ssa_of)
      ⟨rfl, rfl, rfl⟩ ?_ _ clearRun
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
  obtain ⟨i3, i3Run, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  obtain ⟨_, _, run⟩ := (bind_eq_ok _ _ _).mp run
  have hi3 : self.ssa_of.val[b.val]? = some i3 := by
    obtain ⟨inside, eq⟩ := vidx_ok _ _ _ i3Run
    have h : v9.val[b.val]? = some i3 := by
      rw [List.getElem?_eq_getElem inside, eq]
    exact hclear.2.2 ▸ h
  have hgr := lift_block_loop2_grows run
  have hgood' : NGoodLoose after := by
    refine lift_block_loop2_ngood code hvt run ⟨by dsimp only [NGoodLoose]; rw [hclear.1]; exact good.1, ?_⟩
    intro hfit
    have hfit0 : self.blocks.val.length < 2 ^ 32 := by
      change v7.val.length < 2 ^ 32 at hfit; rwa [hclear.1] at hfit
    refine ⟨by simpa [hclear.1, hclear.2.1] using (good.2 hfit0).1, fun c hc => ?_⟩
    have hceq : c = i3 := Option.some.inj hc.symm; rw [hceq]
    obtain ⟨hlt, hnw⟩ := hcur i3 hi3 hfit0
    refine ⟨by change i3.val < v7.val.length; rwa [hclear.1], fun blk atK => ?_⟩
    change v7.val[i3.val]? = some blk at atK; rw [hclear.1] at atK
    exact hnw blk atK
  refine ⟨hgood', hgr.numbers.trans hclear.2.2, by rw [← hclear.1]; exact hgr.rows.length_le, ?_⟩
  rcases hgr.frozen with hfull | hfr
  · exact Or.inl hfull
  · refine Or.inr fun c hlt hne => ?_
    have hne' : some i3 ≠ some c := fun h => hne (by cases h; exact hi3)
    have heq := (hfr c (by rwa [hclear.1]) hne').2
    simpa only [hclear.1] using heq

theorem function_emission_ngood {input : LiftInput} {start fin : FnLift × Usize}
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (walk : LiftCfgSim.FunctionEmissionSteps input start fin) :
    NGoodLoose start.1 → PendingNoWait start.1 start.2.val →
    fin.1.val_types.val.length < 2 ^ 32 → fin.1.blocks.val.length < 2 ^ 32 →
      NGoodLoose fin.1 ∧ PendingNoWait fin.1 fin.2.val := by
  induction walk with
  | refl => exact fun g p _ _ => ⟨g, p⟩
  | @skip state b next _ _ hnext ih =>
    intro g p hvt hbfit
    obtain ⟨hg, hp⟩ := ih g p hvt hbfit
    exact ⟨hg, hp.1, fun b' id hle => hp.2 b' id (Nat.le_trans (by omega : b.val ≤ next.val) hle)⟩
  | @emit state emitted b next _ hid blockRun hnext ih =>
    intro g p hvt hbfit
    have hvt_s : state.val_types.val.length < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (vt_le_of_lift_block blockRun) hvt
    have hbfit_s : state.blocks.val.length < 2 ^ 32 := by
      have hlen : state.blocks.val.length ≤ emitted.blocks.val.length := by
        unfold FnLift.lift_block at blockRun
        obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, v7, _, _, _, _⟩, clearRun, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
        have hcb : v7 = state.blocks := by
          unfold FnLift.lift_block_loop0 at clearRun
          refine LiftEmissionGrowth.post_loop
            (body := fun (c : FnLift × Usize) => FnLift.lift_block_loop0.body c.1 c.2)
            (invariant := fun (c : FnLift × Usize) => c.1.blocks = state.blocks)
            (property := fun out => out.2.2.2.2.2.2.2.2.2.2.1 = state.blocks)
            rfl ?_ _ clearRun
          rintro ⟨c, r⟩ hc out step
          dsimp only at hc step; unfold FnLift.lift_block_loop0.body at step; dsimp only at step
          split at step
          · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain rfl := Result.ok_injective step; exact hc
          · obtain rfl := Result.ok_injective step; exact hc
        obtain ⟨_, _, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
        obtain ⟨_, _, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
        obtain ⟨_, _, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
        obtain ⟨_, _, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
        obtain ⟨_, _, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
        obtain ⟨_, _, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
        obtain ⟨_, _, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
        obtain ⟨_, _, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
        obtain ⟨_, _, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
        obtain ⟨_, _, blockRun⟩ := (bind_eq_ok _ _ _).mp blockRun
        have := (lift_block_loop2_grows blockRun).rows.length_le
        dsimp only at this; rwa [hcb] at this
      exact Nat.lt_of_le_of_lt hlen hbfit
    obtain ⟨hg, hp⟩ := ih g p hvt_s hbfit_s
    obtain ⟨id0, hid0, hne0⟩ := hid
    have hcur : ∀ (c : U32), state.ssa_of.val[b.val]? = some c →
        state.blocks.val.length < 2 ^ 32 →
        c.val < state.blocks.val.length ∧
        ∀ (blk : ssa.SsaBlock), state.blocks.val[c.val]? = some blk →
          ∀ i ∈ blk.instrs.val, ∀ tm tb, i ≠ .RecvWait tm tb := by
      intro c hc _
      obtain rfl := Option.some.inj (hc.symm.trans hid0)
      exact hp.2 b.val c (Nat.le_refl _) hc hne0
    obtain ⟨hg', hnum, hlen, hfr⟩ := lift_block_ngood code hvt hcur blockRun hg
    refine ⟨hg', ?_, ?_⟩
    · intro b1 b2 id hne h1 hidn h2
      rw [hnum] at h1 h2; exact hp.1 b1 b2 id hne h1 hidn h2
    · intro b' id hle h1 hidn
      rw [hnum] at h1
      have hblt : b.val < b' := by dsimp only at hle hnext; omega
      have hble : b.val ≤ b' := Nat.le_of_lt hblt
      have hlt0 := (hp.2 b' id hble h1 hidn).1
      refine ⟨Nat.lt_of_lt_of_le hlt0 hlen, fun blk atK => ?_⟩
      rcases hfr with hfull | hfr
      · exact absurd hfull (Nat.not_le_of_lt hbfit)
      · have hne_b : state.ssa_of.val[b.val]? ≠ some id :=
          hp.1 b' b.val id (Nat.ne_of_gt hblt) h1 hidn
        have heq := hfr id hlt0 hne_b
        rw [heq] at atK
        exact (hp.2 b' id hble h1 hidn).2 blk atK

theorem lift_all_ngood {ready emitted : FnLift} {input : LiftInput}
    (blocksEmpty : ready.blocks.val = [])
    (ssaOfEmpty : ready.ssa_of.val = [])
    (code : ∀ ins ∈ input.m.code.val, LiftAdmit.Certified ins)
    (hvt : emitted.val_types.val.length < 2 ^ 32)
    (hbfit : emitted.blocks.val.length < 2 ^ 32)
    (run : FnLift.lift_all ready input = ok (core.result.Result.Ok (), emitted)) :
    NGoodLoose emitted := by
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
  have beforeOk : NRowsLoose before.blocks.val ∧
      ∀ (k : Nat) (blk : ssa.SsaBlock), before.blocks.val[k]? = some blk → blk.instrs.val = [] := by
    unfold LiftLiteral.installEntryParams at installed
    obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨⟨row, _⟩, opened, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain ⟨inside, rowEq, rfl⟩ := vidx_mut_ok _ _ _ _ opened
    obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
    obtain rfl := Result.ok_injective installed
    have initOk : NRowsLoose params.blocks.val ∧
        ∀ (k : Nat) (blk : ssa.SsaBlock), params.blocks.val[k]? = some blk → blk.instrs.val = [] := by
      obtain ⟨bid, hrows⟩ := entryRows
      rw [paramsBlocks, hrows]
      refine ⟨fun k blk atK => by cases k with | zero => simp at atK; subst atK; exact ⟨by simp, by trivial⟩ | succ k => simp at atK,
        fun k (blk : ssa.SsaBlock) atK => by cases k with | zero => simp at atK; subst atK; rfl | succ k => simp at atK⟩
    have rowFound : params.blocks.val[(UScalar.cast .Usize entry).val]? = some row := by
      rw [rowEq]; exact List.getElem?_eq_getElem inside
    refine ⟨by change NRowsLoose (params.blocks.set _ _).val; rw [alloc.vec.Vec.set_val_eq]; exact nRowsLoose_set_instrs initOk.1 rowFound (initOk.1 _ row rowFound).1 rfl, ?_⟩
    intro k blk atK
    change (params.blocks.set _ _).val[k]? = some blk at atK
    rw [alloc.vec.Vec.set_val_eq] at atK
    by_cases hke : k = (UScalar.cast .Usize entry).val
    · subst hke; rw [List.getElem?_set_self inside] at atK; obtain rfl := Option.some.inj atK
      exact initOk.2 _ row rowFound
    · rw [List.getElem?_set_ne (Ne.symm hke)] at atK; exact initOk.2 k blk atK
  have schedOkPair : NRowsLoose scheduled.blocks.val ∧
      ∀ (k : Nat) (blk : ssa.SsaBlock), scheduled.blocks.val[k]? = some blk → blk.instrs.val = [] := by
    unfold LiftLiteral.entrySchedule FnLift.lift_all_loop1 at planned
    refine LiftEmissionGrowth.post_loop
      (body := fun c => FnLift.lift_all_loop1.body _ _ c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1
        c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (invariant := fun c => NRowsLoose c.2.2.2.2.2.2.2.2.2.2.1.val ∧
        ∀ (k : Nat) (blk : ssa.SsaBlock), c.2.2.2.2.2.2.2.2.2.2.1.val[k]? = some blk → blk.instrs.val = [])
      (property := fun out => NRowsLoose out.2.2.2.2.2.2.2.2.2.2.1.val ∧
        ∀ (k : Nat) (blk : ssa.SsaBlock), out.2.2.2.2.2.2.2.2.2.2.1.val[k]? = some blk → blk.instrs.val = [])
      beforeOk ?_ _ planned
    intro c ⟨hc, hcEmpty⟩ out step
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
        have ok1 : NRowsLoose s1.blocks.val ∧
            ∀ (k : Nat) (blk : ssa.SsaBlock), s1.blocks.val[k]? = some blk → blk.instrs.val = [] := by
          unfold FnLift.new_block at nbRun; simp only [lift, bind_ok] at nbRun
          obtain ⟨bs, hp, nbRun⟩ := (bind_eq_ok _ _ _).mp nbRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective nbRun)
          have hpush := BeamcProofs.Ssa.push_ok _ _ _ hp
          refine ⟨by change NRowsLoose bs.val; rw [hpush]; exact nRowsLoose_append hc (fun _ h => nomatch h) trivial, ?_⟩
          intro k blk atK
          change bs.val[k]? = some blk at atK; rw [hpush] at atK
          by_cases hlt : k < c.2.2.2.2.2.2.2.2.2.2.1.val.length
          · rw [List.getElem?_append_left hlt] at atK; exact hcEmpty k blk atK
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at atK
            cases hkn : k - c.2.2.2.2.2.2.2.2.2.2.1.val.length with
            | zero => rw [hkn, List.getElem?_cons_zero] at atK; obtain rfl := Option.some.inj atK; rfl
            | succ _ => simp [hkn] at atK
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
        have ok2 : NRowsLoose s2.blocks.val := by rw [hs2]; exact ok1.1
        have ok2E : ∀ (k : Nat) (blk : ssa.SsaBlock), s2.blocks.val[k]? = some blk → blk.instrs.val = [] := by
          rw [hs2]; exact ok1.2
        obtain ⟨ins, sbEq, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        have sbAt := (List.getElem?_eq_getElem ins).trans (congrArg some sbEq.symm)
        refine ⟨by change NRowsLoose (s2.blocks.set _ _).val; rw [alloc.vec.Vec.set_val_eq]; exact nRowsLoose_set_instrs ok2 sbAt (ok2 _ sb sbAt).1 rfl, ?_⟩
        intro k blk atK
        change (s2.blocks.set _ _).val[k]? = some blk at atK
        rw [alloc.vec.Vec.set_val_eq] at atK
        rw [List.getElem?_set] at atK
        split at atK
        · obtain rfl := Option.some.inj atK
          exact ok2E _ sb sbAt
        · exact ok2E k blk atK
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := Result.ok_injective step; exact ⟨hc, hcEmpty⟩
    · obtain rfl := Result.ok_injective step; exact ⟨hc, hcEmpty⟩
  have schedOk := schedOkPair.1
  have schedEmpty := schedOkPair.2
  have startOk : NGoodLoose start := by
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
      have pickAt : scheduled.blocks.val[(UScalar.cast .Usize entry).val]? = some picked := by
        simpa only [deref_val, pickEq] using List.getElem?_eq_getElem pickInside
      have hpickedEmpty : picked.instrs.val = [] := schedEmpty _ picked pickAt
      refine ⟨?_, ?_⟩
      · dsimp only [NGoodLoose, LiftLiteral.entryWithRegisters]
        change NRowsLoose (scheduled.blocks.deref.set (UScalar.cast .Usize entry)
          { picked with instrs := einstrs }).val
        rw [Slice.set_val_eq, deref_val]
        exact pushedOk
      · intro hfit
        refine ⟨fun k blk atK => ?_, fun c hc => ?_⟩
        · change (scheduled.blocks.deref.set _ _).val[k]? = some blk at atK
          rw [Slice.set_val_eq, deref_val] at atK
          by_cases hke : k = (UScalar.cast .Usize entry).val
          · subst hke
            have hlt : (UScalar.cast .Usize entry).val < scheduled.blocks.val.length := by
              simpa only [deref_val] using pickInside
            rw [List.getElem?_set_self hlt] at atK
            obtain rfl := Option.some.inj atK
            refine ⟨?_, ?_, ?_, ?_⟩
            · change WaitOnlyAtEnd einstrs.val
              rw [BeamcProofs.Ssa.push_ok _ _ _ epushed, hpickedEmpty]; trivial
            · intro m fl hm
              rw [BeamcProofs.Ssa.push_ok _ _ _ epushed, hpickedEmpty] at hm
              cases List.mem_singleton.mp hm
            · intro tm tb hm
              rw [BeamcProofs.Ssa.push_ok _ _ _ epushed, hpickedEmpty] at hm
              cases List.mem_singleton.mp hm
            · intro d bits hm
              rw [BeamcProofs.Ssa.push_ok _ _ _ epushed, hpickedEmpty] at hm
              cases List.mem_singleton.mp hm
          · rw [List.getElem?_set_ne (Ne.symm hke)] at atK
            have hemp := schedEmpty k blk atK
            exact ⟨by rw [hemp]; trivial, (fun _ _ h => by rw [hemp] at h; cases h),
              (fun _ _ h => by rw [hemp] at h; cases h),
              (fun _ _ h => by rw [hemp] at h; cases h)⟩
        · have hce : c = entry := Option.some.inj hc.symm
          rw [hce]
          have hlt : entry.val < scheduled.blocks.val.length := by
            rw [← BeamcProofs.Ssa.cast_usize entry]; simpa only [deref_val] using pickInside
          refine ⟨by change entry.val < (scheduled.blocks.deref.set _ _).val.length; rw [Slice.set_val_eq, deref_val, List.length_set]; exact hlt, ?_⟩
          intro blk atK
          change (scheduled.blocks.deref.set _ _).val[entry.val]? = some blk at atK
          rw [Slice.set_val_eq, deref_val, ← BeamcProofs.Ssa.cast_usize entry, List.getElem?_set_self (by simpa only [deref_val] using pickInside)] at atK
          obtain rfl := Option.some.inj atK
          intro i hi tm tb
          change i ∈ einstrs.val at hi
          rw [BeamcProofs.Ssa.push_ok _ _ _ epushed, hpickedEmpty] at hi
          obtain rfl := List.mem_singleton.mp hi; intro h; cases h
    exact WorkerN.terminate _ (ssa.SsaTerm.Jump target args') (by trivial) pushedGood _ finished
  have hstart_ssa : start.ssa_of = scheduled.ssa_of := by
    obtain ⟨_, _, _, _, _, _, started, _, _, finished⟩ := jump
    simp only [ssa.lift.start_entry, lift, bind_ok] at started
    obtain ⟨⟨_, _⟩, _, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨rfl, -, -⟩ := Prod.mk.inj (Result.ok_injective started) |>.imp_right Prod.mk.inj
    unfold FnLift.terminate at finished
    simp only [lift, bind_ok] at finished
    obtain ⟨⟨_, _⟩, _, finished⟩ := (bind_eq_ok _ _ _).mp finished
    obtain rfl := Result.ok_injective finished; rfl
  have hsched_ssa :
      scheduled.blocks.val.length < 2 ^ 32 →
      (∀ (b1 b2 : Nat) (id : U32), b1 ≠ b2 →
        scheduled.ssa_of.val[b1]? = some id → id ≠ ssa.program.NONE →
        scheduled.ssa_of.val[b2]? ≠ some id) ∧
      (∀ (b' : Nat) (id : U32),
        scheduled.ssa_of.val[b']? = some id → id ≠ ssa.program.NONE →
        id.val < scheduled.blocks.val.length) := by
    have hbefore_none : ∀ (k : Nat) (id : U32), before.ssa_of.val[k]? = some id → id = ssa.program.NONE := by
      have hparams_ssa : params.ssa_of = initialized.ssa_of := by
        unfold FnLift.lift_all_loop0 at arguments
        refine LiftEmissionGrowth.post_loop
          (body := fun (c : FnLift × alloc.vec.Vec ssa.ValId × U32) =>
            FnLift.lift_all_loop0.body c.1 c.2.1 c.2.2)
          (invariant := fun c => c.1.ssa_of = initialized.ssa_of)
          (property := fun out => ∀ f n, out = LiftLiteral.entryParameters f n → f.ssa_of = initialized.ssa_of)
          rfl ?_ _ arguments params args rfl
        rintro ⟨c, n, i⟩ hc out step
        dsimp only at hc step; unfold FnLift.lift_all_loop0.body at step
        split at step
        · obtain ⟨⟨_, a⟩, fresh, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
          obtain rfl := Result.ok_injective step
          change a.ssa_of = initialized.ssa_of
          rw [(LiftStartParams.new_val_shape fresh).1]; exact hc
        · obtain rfl := Result.ok_injective step
          intro f n' eq
          simp only [LiftLiteral.entryParameters, Prod.mk.injEq] at eq
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ssaEq, -⟩ := eq
          exact ssaEq.symm.trans hc
      have hinit_ssa : initialized.ssa_of = ready.ssa_of := by
        unfold LiftLiteral.allocateEntryBlock at allocated
        obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
        obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
        unfold FnLift.new_block at allocated; simp only [lift, bind_ok] at allocated
        obtain ⟨_, _, allocated⟩ := (bind_eq_ok _ _ _).mp allocated
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective allocated); rfl
      unfold LiftLiteral.installEntryParams at installed
      obtain ⟨_, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
      obtain ⟨⟨_, _⟩, _, installed⟩ := (bind_eq_ok _ _ _).mp installed
      obtain ⟨nums, hres, installed⟩ := (bind_eq_ok _ _ _).mp installed
      obtain rfl := Result.ok_injective installed
      intro k id atK
      have hspec := alloc.vec.Vec.resize_spec core.clone.CloneU32 params.ssa_of ready.bstart.len
        ssa.program.NONE rfl
      have ⟨nums', hnums', hmem⟩ := (BeamcProofs.Ssa.spec_iff_ok _ _).mp hspec
      cases Result.ok_injective (hnums'.symm.trans hres)
      change nums.val[k]? = some id at atK
      simp only [hparams_ssa, hinit_ssa, ssaOfEmpty, List.resize, List.nil_append] at hmem
      rw [hmem] at atK
      simp only [Nat.zero_le, if_pos, List.take_nil, List.nil_append, List.length_nil, Nat.sub_zero] at atK
      exact List.eq_of_mem_replicate (List.mem_of_getElem? atK)
    unfold LiftLiteral.entrySchedule FnLift.lift_all_loop1 at planned
    refine LiftEmissionGrowth.post_loop
      (body := fun c => FnLift.lift_all_loop1.body _ _ c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1
        c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
      (invariant := fun c =>
        c.2.2.2.2.2.2.2.2.2.2.1.val.length < 2 ^ 32 →
        (∀ (b1 b2 : Nat) (id : U32), b1 ≠ b2 →
          c.2.2.2.2.2.2.2.2.2.2.2.2.1.val[b1]? = some id → id ≠ ssa.program.NONE →
          c.2.2.2.2.2.2.2.2.2.2.2.2.1.val[b2]? ≠ some id) ∧
        (∀ (b' : Nat) (id : U32),
          c.2.2.2.2.2.2.2.2.2.2.2.2.1.val[b']? = some id → id ≠ ssa.program.NONE →
          id.val < c.2.2.2.2.2.2.2.2.2.2.1.val.length))
      (property := fun out =>
        out.2.2.2.2.2.2.2.2.2.2.1.val.length < 2 ^ 32 →
        (∀ (b1 b2 : Nat) (id : U32), b1 ≠ b2 →
          out.2.2.2.2.2.2.2.2.2.2.2.2.1.val[b1]? = some id → id ≠ ssa.program.NONE →
          out.2.2.2.2.2.2.2.2.2.2.2.2.1.val[b2]? ≠ some id) ∧
        (∀ (b' : Nat) (id : U32),
          out.2.2.2.2.2.2.2.2.2.2.2.2.1.val[b']? = some id → id ≠ ssa.program.NONE →
          id.val < out.2.2.2.2.2.2.2.2.2.2.1.val.length))
      (fun _ => ⟨fun b1 _ id _ h1 hn _ => absurd (hbefore_none b1 id h1) hn,
       fun b' id h1 hn => absurd (hbefore_none b' id h1) hn⟩) ?_ _ planned
    intro c hinv out step
    unfold FnLift.lift_all_loop1.body at step
    split at step
    · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
      dsimp only at step
      split at step
      · obtain ⟨⟨id, s1⟩, nbRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, idxSsa, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨insS, _, rfl⟩ := vidx_mut_ok _ _ _ _ idxSsa
        obtain ⟨⟨s2, _, _⟩, lpRun, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨⟨_, _⟩, opened, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, rfl⟩ := vidx_mut_ok _ _ _ _ opened
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := Result.ok_injective step
        have hlen0 : s1.blocks.val.length = c.2.2.2.2.2.2.2.2.2.2.1.val.length + 1 := by
          unfold FnLift.new_block at nbRun; simp only [lift, bind_ok] at nbRun
          obtain ⟨bs, hp, nbRun⟩ := (bind_eq_ok _ _ _).mp nbRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective nbRun)
          change bs.val.length = _
          rw [BeamcProofs.Ssa.push_ok _ _ _ hp, List.length_append, List.length_singleton]
        have hs2 : s2.blocks.val.length = s1.blocks.val.length ∧
            s2.ssa_of = s1.ssa_of.set c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 id := by
          unfold FnLift.lift_all_loop1_loop0 at lpRun
          refine LiftEmissionGrowth.post_loop
            (body := fun x => FnLift.lift_all_loop1_loop0.body total _ x.1 x.2.1 x.2.2.1 x.2.2.2)
            (invariant := fun x => x.1.blocks = s1.blocks ∧ x.1.ssa_of = s1.ssa_of.set c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 id)
            (property := fun o => o.1.blocks.val.length = s1.blocks.val.length ∧ o.1.ssa_of = s1.ssa_of.set c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 id)
            ⟨rfl, rfl⟩ ?_ _ lpRun
          rintro ⟨x0, x1, x2, x3⟩ hx out st
          dsimp only at hx st; unfold FnLift.lift_all_loop1_loop0.body at st
          split at st
          · obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain ⟨⟨self1, _, _⟩, hbranch, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain ⟨_, _, st⟩ := (bind_eq_ok _ _ _).mp st
            obtain rfl := Result.ok_injective st
            split at hbranch
            · obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨⟨_, y⟩, nv, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨_, _, hbranch⟩ := (bind_eq_ok _ _ _).mp hbranch
              obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Result.ok_injective hbranch)
              have hs := (LiftStartParams.new_val_shape nv).1
              exact ⟨by rw [hs]; exact hx.1, by rw [hs]; exact hx.2⟩
            · obtain ⟨rfl, _, _⟩ := Prod.mk.inj (Result.ok_injective hbranch); exact hx
          · obtain rfl := Result.ok_injective st; exact ⟨by rw [hx.1], hx.2⟩
        have hs1_ssa : s1.ssa_of = c.2.2.2.2.2.2.2.2.2.2.2.2.1 := by
          unfold FnLift.new_block at nbRun; simp only [lift, bind_ok] at nbRun
          obtain ⟨_, _, nbRun⟩ := (bind_eq_ok _ _ _).mp nbRun
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective nbRun); rfl
        have hfin_len : s2.blocks.val.length = c.2.2.2.2.2.2.2.2.2.2.1.val.length + 1 := by
          rw [hs2.1, hlen0]
        intro hfit_out
        have hfit_c : c.2.2.2.2.2.2.2.2.2.2.1.val.length < 2 ^ 32 := by
          dsimp only at hfit_out; rw [alloc.vec.Vec.set_val_eq, List.length_set, hfin_len] at hfit_out
          omega
        obtain ⟨hinj, hlt⟩ := hinv hfit_c
        have hid_val : id.val = c.2.2.2.2.2.2.2.2.2.2.1.val.length := by
          unfold FnLift.new_block at nbRun; simp only [lift, bind_ok] at nbRun
          obtain ⟨_, _, nbRun⟩ := (bind_eq_ok _ _ _).mp nbRun
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective nbRun)
          have hnb : UScalarTy.U32.numBits = 32 := rfl
          rw [UScalar.cast_val_eq, hnb]
          exact Nat.mod_eq_of_lt hfit_c
        have hid_ne : ∀ (b' : Nat) (old : U32),
            c.2.2.2.2.2.2.2.2.2.2.2.2.1.val[b']? = some old → old ≠ ssa.program.NONE →
            old ≠ id := fun b' old h1 hn heq => by
          have := hlt b' old h1 hn; rw [heq, hid_val] at this; omega
        refine ⟨?_, ?_⟩
        · intro b1 b2 x hne h1 hx h2
          rw [hs2.2, hs1_ssa, alloc.vec.Vec.set_val_eq, List.getElem?_set] at h1 h2
          by_cases hb1 : c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val = b1
          · rw [if_pos hb1] at h1
            have hnb2 : ¬(c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val = b2) := by omega
            rw [if_neg hnb2] at h2
            by_cases hlt1 : c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val < c.2.2.2.2.2.2.2.2.2.2.2.2.1.val.length
            · rw [if_pos hlt1] at h1; obtain rfl := Option.some.inj h1
              exact hid_ne b2 id h2 hx rfl
            · rw [if_neg hlt1] at h1; cases h1
          · rw [if_neg hb1] at h1
            by_cases hb2 : c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val = b2
            · rw [if_pos hb2] at h2
              by_cases hlt2 : c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val < c.2.2.2.2.2.2.2.2.2.2.2.2.1.val.length
              · rw [if_pos hlt2] at h2; obtain rfl := Option.some.inj h2
                exact hid_ne b1 id h1 hx rfl
              · rw [if_neg hlt2] at h2; cases h2
            · rw [if_neg hb2] at h2
              exact hinj b1 b2 x hne h1 hx h2
        · intro b' x h1 hx
          rw [hs2.2, hs1_ssa, alloc.vec.Vec.set_val_eq, List.getElem?_set] at h1
          dsimp only
          rw [alloc.vec.Vec.set_val_eq, List.length_set, hfin_len]
          by_cases hb' : c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val = b'
          · rw [if_pos hb'] at h1
            by_cases hlt' : c.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.val < c.2.2.2.2.2.2.2.2.2.2.2.2.1.val.length
            · rw [if_pos hlt'] at h1; obtain rfl := Option.some.inj h1; omega
            · rw [if_neg hlt'] at h1; cases h1
          · rw [if_neg hb'] at h1
            exact Nat.lt_succ_of_lt (hlt b' x h1 hx)
      · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
        obtain rfl := Result.ok_injective step; exact hinv
    · obtain rfl := Result.ok_injective step; exact hinv
  have hsched_ssa_ok := hsched_ssa (by
    have hstart_len : start.blocks.val.length = scheduled.blocks.val.length := by
      obtain ⟨_, _, _, _, _, _, started, _, _, finished⟩ := jump
      simp only [ssa.lift.start_entry, lift, bind_ok] at started
      obtain ⟨⟨_, _⟩, eopened, started⟩ := (bind_eq_ok _ _ _).mp started
      obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp started
      obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp started
      obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (Result.ok_injective started) |>.imp_right Prod.mk.inj
      unfold Slice.index_mut_usize at eopened
      obtain ⟨_, _, eopened⟩ := (bind_eq_ok _ _ _).mp eopened
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eopened)
      have htf := terminate_blocks_frame finished
      rw [htf.1]; simp only [LiftLiteral.entryWithRegisters, alloc.slice.Slice.into_vec]
      change (scheduled.blocks.deref.set _ _).val.length = scheduled.blocks.val.length
      rw [Slice.set_val_eq, List.length_set, deref_val]
    have hwalk_len : ∀ {s0 s1 : FnLift × Usize},
        LiftCfgSim.FunctionEmissionSteps input s0 s1 →
        s0.1.blocks.val.length ≤ s1.1.blocks.val.length := by
      intro s0 s1 w
      induction w with
      | refl => exact Nat.le_refl _
      | skip _ _ _ ih => exact ih
      | @emit st em _ _ _ _ br _ ih =>
        refine Nat.le_trans ih ?_
        unfold FnLift.lift_block at br
        obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, v7, _, _, _, _⟩, cr, br⟩ := (bind_eq_ok _ _ _).mp br
        have hcb : v7 = st.blocks := by
          unfold FnLift.lift_block_loop0 at cr
          refine LiftEmissionGrowth.post_loop
            (body := fun (c : FnLift × Usize) => FnLift.lift_block_loop0.body c.1 c.2)
            (invariant := fun (c : FnLift × Usize) => c.1.blocks = st.blocks)
            (property := fun out => out.2.2.2.2.2.2.2.2.2.2.1 = st.blocks)
            rfl ?_ _ cr
          rintro ⟨c, r⟩ hc out step
          dsimp only at hc step; unfold FnLift.lift_block_loop0.body at step; dsimp only at step
          split at step
          · obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain ⟨_, _, step⟩ := (bind_eq_ok _ _ _).mp step
            obtain rfl := Result.ok_injective step; exact hc
          · obtain rfl := Result.ok_injective step; exact hc
        obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
        obtain ⟨_, _, br⟩ := (bind_eq_ok _ _ _).mp br
        have := (lift_block_loop2_grows br).rows.length_le
        dsimp only at this; rwa [hcb] at this
    have hlen_walk : start.blocks.val.length ≤ emitted.blocks.val.length := hwalk_len walk
    omega)
  have startPending : PendingNoWait start 0 := by
    refine ⟨by simpa [hstart_ssa] using hsched_ssa_ok.1, fun b' id _ h1 hn => ?_⟩
    rw [hstart_ssa] at h1
    have hlt_sched : id.val < scheduled.blocks.val.length := hsched_ssa_ok.2 b' id h1 hn
    obtain ⟨_, _, _, _, _, _, started, _, _, finished⟩ := jump
    simp only [ssa.lift.start_entry, lift, bind_ok] at started
    obtain ⟨⟨_, _⟩, eopened, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨einstrs, epushed, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨_, _, started⟩ := (bind_eq_ok _ _ _).mp started
    obtain ⟨rfl, -, rfl⟩ := Prod.mk.inj (Result.ok_injective started) |>.imp_right Prod.mk.inj
    unfold Slice.index_mut_usize at eopened
    obtain ⟨picked, read, eopened⟩ := (bind_eq_ok _ _ _).mp eopened
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective eopened)
    obtain ⟨pickInside, pickEq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ read
    have htf := terminate_blocks_frame finished
    have hlen_mid : (scheduled.blocks.deref.set (UScalar.cast .Usize entry) { picked with instrs := einstrs }).val.length =
        scheduled.blocks.val.length := by
      rw [Slice.set_val_eq, List.length_set, deref_val]
    refine ⟨by rw [htf.1]; change id.val < (scheduled.blocks.deref.set _ _).val.length; rw [hlen_mid]; exact hlt_sched, fun blk atK => ?_⟩
    have hsame_nw : ∀ (k : Nat) (bk : ssa.SsaBlock),
        (scheduled.blocks.deref.set (UScalar.cast .Usize entry) { picked with instrs := einstrs }).val[k]? = some bk →
        ∀ i ∈ bk.instrs.val, ∀ tm tb, i ≠ .RecvWait tm tb := by
      intro k bk atKb
      rw [Slice.set_val_eq, deref_val, List.getElem?_set] at atKb
      by_cases hk_eq : (UScalar.cast .Usize entry : Usize).val = k
      · rw [if_pos hk_eq] at atKb
        have hlt_entry : (UScalar.cast .Usize entry : Usize).val < scheduled.blocks.val.length := by
          simpa only [deref_val] using pickInside
        rw [if_pos hlt_entry] at atKb
        obtain rfl := Option.some.inj atKb
        have pickAt : scheduled.blocks.val[(UScalar.cast .Usize entry).val]? = some picked := by
          simpa only [deref_val, pickEq] using List.getElem?_eq_getElem pickInside
        have hpickedEmpty : picked.instrs.val = [] := schedEmpty _ picked pickAt
        intro i hi tm tb
        rw [BeamcProofs.Ssa.push_ok _ _ _ epushed, hpickedEmpty] at hi
        obtain rfl := List.mem_singleton.mp hi; intro h; cases h
      · rw [if_neg hk_eq] at atKb
        have hemp := schedEmpty k bk atKb
        intro i hi; rw [hemp] at hi; cases hi
    by_cases heq : id.val = entry.val
    · have hmid_at : (scheduled.blocks.deref.set (UScalar.cast .Usize entry) { picked with instrs := einstrs }).val[id.val]? =
          some { picked with instrs := einstrs } := by
        rw [heq, Slice.set_val_eq, deref_val, ← BeamcProofs.Ssa.cast_usize entry, List.getElem?_set_self (by simpa only [deref_val] using pickInside)]
      have hsame_instrs : blk.instrs.val = einstrs.val := by
        unfold FnLift.terminate at finished; simp only [lift, bind_ok] at finished
        obtain ⟨⟨b1, o1⟩, tr, finished⟩ := (bind_eq_ok _ _ _).mp finished
        obtain rfl := Result.ok_injective finished
        have hlt_m : entry.val < (scheduled.blocks.deref.set (UScalar.cast .Usize entry) { picked with instrs := einstrs }).val.length := by
          rw [hlen_mid]; rw [← BeamcProofs.Ssa.cast_usize entry]; simpa only [deref_val] using pickInside
        obtain ⟨actual', done, rows⟩ :=
          BeamcProofs.Opt.Extracted.LiftEmission.terminate_block_spec
            (scheduled.blocks.deref.set (UScalar.cast .Usize entry) { picked with instrs := einstrs }) entry _ hlt_m
        obtain ⟨rfl, _⟩ := Prod.mk.inj (Result.ok_injective (done.symm.trans tr))
        change actual'.val[id.val]? = some blk at atK
        rw [heq, rows, List.getElem?_set_self hlt_m] at atK
        obtain rfl := Option.some.inj atK
        have hmid_at_e : (scheduled.blocks.deref.set (UScalar.cast .Usize entry) { picked with instrs := einstrs }).val[entry.val]? =
            some { picked with instrs := einstrs } := by rwa [heq] at hmid_at
        have hm := List.getElem?_eq_getElem hlt_m
        rw [hmid_at_e] at hm
        exact (congrArg (fun b => b.instrs.val) (Option.some.inj hm)).symm
      have pickAt : scheduled.blocks.val[(UScalar.cast .Usize entry).val]? = some picked := by
        simpa only [deref_val, pickEq] using List.getElem?_eq_getElem pickInside
      have hpickedEmpty : picked.instrs.val = [] := schedEmpty _ picked pickAt
      intro i hi tm tb; rw [hsame_instrs, BeamcProofs.Ssa.push_ok _ _ _ epushed, hpickedEmpty] at hi
      obtain rfl := List.mem_singleton.mp hi; intro h; cases h
    · have hne : ∀ c, (some entry : Option U32) = some c → id.val ≠ c.val := fun c hc => by
        cases hc; exact heq
      rw [htf.2 id.val hne] at atK
      exact hsame_nw id.val blk atK
  exact (function_emission_ngood code walk startOk startPending hvt hbfit).1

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
      (∀ d l r e, ssa.SsaInstr.Mul d l r (some e) ∉ blk.instrs.val)) ∧
    (∀ blk ∈ f.blocks.val, RecvBlockOk f.val_types.val blk) := by
  obtain ⟨info, m, mc, atInfo, atModule, atMc, _, _, _, _, _, _, _, ready, emitted, prepared, emission,
    compacted, fvtEq, vtEq⟩ := LiftFunction.lift_function_emission lifted
  have fits := LiftFunction.lengths_fit_of_lift_function lifted atInfo atModule atMc prepared emission
  have vtFit : emitted.val_types.val.length < 2 ^ 32 := fits.1
  have width : emitted.blocks.val.length < ssa.verify.NONE.val := fits.2.1
  obtain ⟨_, _, _, _, blocksEmpty, ssaOfEmpty, _⟩ := LiftF0Split.prepared_frame prepared
  have hnone : ssa.verify.NONE.val < 2 ^ 32 := by
    have h := ssa.verify.NONE.hmax
    change ssa.verify.NONE.val < 2 ^ 32 at h
    exact h
  have bFit : emitted.blocks.val.length < 2 ^ 32 := Nat.lt_trans width hnone
  have good := lift_all_ngood blocksEmpty ssaOfEmpty (code info m atInfo atModule) vtFit bFit emission
  have out := compacted_loose width compacted good.1
  have recvOut := compacted_recv width compacted ((good.2 bFit).1)
  refine ⟨fun blk hb => ⟨fun ins hi => ?_, (out blk hb).2⟩, ?_, fun blk hb => by rw [fvtEq]; exact recvOut blk hb⟩
  · refine narrowEmit_of_loose ((out blk hb).1 ins hi) ?_
    intro d op args exc heq
    subst heq
    rcases NarrowFacts.primRowsNarrow_of_narrow narrow f fMem blk hb d op args exc hi with
      q | ⟨⟨k, rfl⟩, _⟩ | t | mp | ⟨_, rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨_, _, _, rfl, _⟩ | hrecv | hflt | hbsm | htail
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
    · rcases hrecv with ⟨_, h⟩
      rcases h with ⟨h | h, _⟩ | ⟨h | h | h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> subst h <;>
        simp [LiftNarrowCompact.NarrowPrim, LiftF0Compact.F0Prim]
    · rcases hflt with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h | h | h | h, _⟩ <;> subst h <;>
        simp [LiftNarrowCompact.NarrowPrim, LiftF0Compact.F0Prim]
    · rcases hbsm with ⟨h | h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ |
        ⟨⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩, _⟩ <;> subst h <;>
        simp [LiftNarrowCompact.NarrowPrim, LiftF0Compact.F0Prim]
    · rcases htail with ⟨_, h, _⟩ | ⟨h | h | ⟨_, _, _, h⟩, _⟩ | ⟨h, _⟩ <;> subst h <;>
        simp [LiftNarrowCompact.NarrowPrim, LiftF0Compact.F0Prim]
  · exact NarrowRowsLift.noArithExc_tuple (fun blk hb ins hi => noArithExc_of_loose ((out blk hb).1 ins hi))

end BeamcProofs.Top.NarrowRowsAll
