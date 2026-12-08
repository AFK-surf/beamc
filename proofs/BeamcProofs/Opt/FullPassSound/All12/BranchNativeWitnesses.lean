import BeamcProofs.Opt.FullPassSound.All12.EmittedIsaCharging
import BeamcProofs.Opt.FullPassSound.All12.BranchStages
import BeamcProofs.Opt.FullPassSound.All12.WitnessLayout

namespace BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open BeamcProofs.Ssa (bind_eq_ok)
open Frontend Spec FullMachine
open Sim (EventABI EventReductionRun EventState redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace)
open Opt.Extracted
open WitnessInputs

/-- Real 7-op conditional-branch machine-code sequence with 2 backpatched labels:
- `pc 0`: `CmpRI 0 0` (compare register 0 with immediate 0)
- `pc 1`: `Jcc .Ne 0` (real `B.ne` on AArch64 / `JNE` on x86-64 → `Label 0` at `pc 4`)
- `pc 2`: `MovRI 0 10` (fallthrough path: `r0 := 10`)
- `pc 3`: `Jmp 1` (unconditional branch → `Label 1` at `pc 6`)
- `pc 4`: `Label 0` (taken target)
- `pc 5`: `MovRI 0 15` (taken path: `r0 := 15`)
- `pc 6`: `Label 1` (join point; `pc = 7` returns) -/
def branchMachOps : Slice mach.MachOp :=
  Slice.from
    [ .CmpRI 0#u8 0#i32,
      .Jcc .Ne 0#u32,
      .MovRI 0#u8 10#u64,
      .Jmp 1#u32,
      .Label 0#u32,
      .MovRI 0#u8 15#u64,
      .Label 1#u32 ] (by scalar_tac)

theorem branch_ops_get {i : Nat} {op : mach.MachOp} (h : branchMachOps.val[i]? = some op) :
    (i = 0 ∧ op = .CmpRI 0#u8 0#i32) ∨
    (i = 1 ∧ op = .Jcc .Ne 0#u32) ∨
    (i = 2 ∧ op = .MovRI 0#u8 10#u64) ∨
    (i = 3 ∧ op = .Jmp 1#u32) ∨
    (i = 4 ∧ op = .Label 0#u32) ∨
    (i = 5 ∧ op = .MovRI 0#u8 15#u64) ∨
    (i = 6 ∧ op = .Label 1#u32) := by
  change ([mach.MachOp.CmpRI 0#u8 0#i32, .Jcc .Ne 0#u32, .MovRI 0#u8 10#u64, .Jmp 1#u32,
    .Label 0#u32, .MovRI 0#u8 15#u64, .Label 1#u32] : List mach.MachOp)[i]? = some op at h
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · exact Or.inl ⟨rfl, Option.some.inj h.symm⟩
  · exact Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Option.some.inj h.symm⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Option.some.inj h.symm⟩)))))
  · simp at h

theorem branch_labels : Sim.LocalLabels branchMachOps.val 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i l h
    rcases branch_ops_get h with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ | ⟨_, h6⟩
    · cases h0
    · cases h1
    · cases h2
    · cases h3
    · cases h4; decide
    · cases h5
    · cases h6; decide
  · intro i j l hi hj
    rcases branch_ops_get hi with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨rfl, h4⟩ | ⟨_, h5⟩ | ⟨rfl, h6⟩
    · cases h0
    · cases h1
    · cases h2
    · cases h3
    · cases h4
      rcases branch_ops_get hj with ⟨_, g0⟩ | ⟨_, g1⟩ | ⟨_, g2⟩ | ⟨_, g3⟩ | ⟨rfl, _⟩ | ⟨_, g5⟩ | ⟨_, g6⟩
      · cases g0
      · cases g1
      · cases g2
      · cases g3
      · rfl
      · cases g5
      · cases g6
    · cases h5
    · cases h6
      rcases branch_ops_get hj with ⟨_, g0⟩ | ⟨_, g1⟩ | ⟨_, g2⟩ | ⟨_, g3⟩ | ⟨_, g4⟩ | ⟨_, g5⟩ | ⟨rfl, _⟩
      · cases g0
      · cases g1
      · cases g2
      · cases g3
      · cases g4
      · cases g5
      · rfl
  · intro i cc l h
    rcases branch_ops_get h with ⟨_, h0⟩ | ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨_, h4⟩ | ⟨_, h5⟩ | ⟨_, h6⟩
    · cases cc <;> cases h0
    · cases cc <;> cases h1
      exact ⟨4, rfl⟩
    · cases cc <;> cases h2
    · cases cc <;> cases h3
      exact ⟨6, rfl⟩
    · cases cc <;> cases h4
    · cases cc <;> cases h5
    · cases cc <;> cases h6

def branchMachInit (arg : BitVec 64) : Sim.MState :=
  { pc := 0, regs := fun r => if r = 0 then arg else 0, flags := none }

def branchFallthroughFinal : Sim.MState :=
  ((((branchMachInit 0).setFlags (some (0#64, 0#64))).adv.adv.set 0 10#64).adv.goto 6).adv

theorem branchFallthroughFinal_pc : branchFallthroughFinal.pc = 7 := rfl
theorem branchFallthroughFinal_r0 : branchFallthroughFinal.regs 0 = 10 := by decide

/-- Machine-level **fallthrough** execution (`r0 = 0`):
`CmpRI 0 0` → `jccNot` (falls through!) → `MovRI 0 10` → `Jmp 1` → `Label 1` → `pc = 7, r0 = 10`. -/
theorem branch_fallthrough_run :
    Mach.Star (Sim.machLTS branchMachOps.val) (branchMachInit 0) [] branchFallthroughFinal := by
  let m0 := branchMachInit 0
  let m1 := (m0.setFlags (some (0#64, 0#64))).adv
  let m2 := m1.adv
  let m3 := (m2.set 0 10#64).adv
  let m4 := m3.goto 6
  have s0 : (Sim.machLTS branchMachOps.val).step m0 none m1 :=
    ⟨rfl, Sim.MachStep.cmpRI (a := 0#u8) (imm := 0#i32) rfl (by unfold Sim.IsGpr; decide)⟩
  have s1 : (Sim.machLTS branchMachOps.val).step m1 none m2 :=
    ⟨rfl, Sim.MachStep.jccNot (c := .Ne) (l := 0#u32) rfl (by decide)⟩
  have s2 : (Sim.machLTS branchMachOps.val).step m2 none m3 :=
    ⟨rfl, Sim.MachStep.movRI (d := 0#u8) (imm := 10#u64) rfl (by unfold Sim.IsGpr; decide)⟩
  have s3 : (Sim.machLTS branchMachOps.val).step m3 none m4 :=
    ⟨rfl, Sim.MachStep.jmp (l := 1#u32) (k := 6) rfl rfl⟩
  have s4 : (Sim.machLTS branchMachOps.val).step m4 none branchFallthroughFinal :=
    ⟨rfl, Sim.MachStep.label (l := 1#u32) rfl⟩
  exact Mach.Star.step s0 (Mach.Star.step s1 (Mach.Star.step s2
    (Mach.Star.step s3 (Mach.Star.step s4 (Mach.Star.refl _)))))

def branchTakenFinal : Sim.MState :=
  ((((branchMachInit 1).setFlags (some (1#64, 0#64))).adv.goto 4).adv.set 0 15#64).adv.adv

theorem branchTakenFinal_pc : branchTakenFinal.pc = 7 := rfl
theorem branchTakenFinal_r0 : branchTakenFinal.regs 0 = 15 := by decide

/-- Machine-level **taken** execution (`r0 = 1`):
`CmpRI 0 0` → `jccTaken 0` (branches to `Label 0`!) → `Label 0` → `MovRI 0 15` → `Label 1` → `pc = 7, r0 = 15`. -/
theorem branch_taken_run :
    Mach.Star (Sim.machLTS branchMachOps.val) (branchMachInit 1) [] branchTakenFinal := by
  let m0 := branchMachInit 1
  let m1 := (m0.setFlags (some (1#64, 0#64))).adv
  let m2 := m1.goto 4
  let m3 := m2.adv
  let m4 := (m3.set 0 15#64).adv
  have s0 : (Sim.machLTS branchMachOps.val).step m0 none m1 :=
    ⟨rfl, Sim.MachStep.cmpRI (a := 0#u8) (imm := 0#i32) rfl (by unfold Sim.IsGpr; decide)⟩
  have s1 : (Sim.machLTS branchMachOps.val).step m1 none m2 :=
    ⟨rfl, Sim.MachStep.jccTaken (c := .Ne) (l := 0#u32) (k := 4) rfl (by decide) rfl⟩
  have s2 : (Sim.machLTS branchMachOps.val).step m2 none m3 :=
    ⟨rfl, Sim.MachStep.label (l := 0#u32) rfl⟩
  have s3 : (Sim.machLTS branchMachOps.val).step m3 none m4 :=
    ⟨rfl, Sim.MachStep.movRI (d := 0#u8) (imm := 15#u64) rfl (by unfold Sim.IsGpr; decide)⟩
  have s4 : (Sim.machLTS branchMachOps.val).step m4 none branchTakenFinal :=
    ⟨rfl, Sim.MachStep.label (l := 1#u32) rfl⟩
  exact Mach.Star.step s0 (Mach.Star.step s1 (Mach.Star.step s2
    (Mach.Star.step s3 (Mach.Star.step s4 (Mach.Star.refl _)))))

private def branchSingleReturnAbi {S : Type} (retVal : FullVal) (done : S → Prop) : EventABI S Unit :=
  { definingModule := fun _ => 0
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun _ _ => False
    returnAt := fun s v => done s ∧ v = retVal
    otherEvent := fun _ _ _ _ _ => False }

private def branchCall0 : ExportedCall := ⟨0, 1, [.int 0]⟩
private def branchCall1 : ExportedCall := ⟨0, 1, [.int 1]⟩

/-- 2-step lowered branching `FullSsa.Program` at the end of the branching
`ProductionPipeline`: `pc = 0` checks `requireExact x0 0` (succeeding to `pc = 1`
or failing to `pc = 2`), `pc = 1` returns `10`, `pc = 2` returns `15`. -/
def branchTwoStepFullSsa : FullSsa.Program where
  blocks m :=
    if m = 0 then
      #[ .prim { op := .requireExact, args := [.param 1, .constant (.int 0)],
                 replacements := [], failBlock := some 2 },
         .control (.ret (.constant (.int 10))),
         .control (.ret (.constant (.int 15))) ]
    else #[]
  exports m n a := if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined
  atomTable := identityLinkage.names
  funs _ _ := none

private theorem branchTwoStep_step0_zero {World : Type} (runtime : Runtime World)
    (process : Process World) :
    FullSsa.step runtime branchTwoStepFullSsa (State.initial ⟨0, 0⟩ process [.int 0]) =
      .next [] ((State.initial ⟨0, 0⟩ process [.int 0]).atPc 1) := by
  unfold FullSsa.step
  have hb0 : (branchTwoStepFullSsa.blocks 0)[0]? =
      some (.prim { op := .requireExact, args := [.param 1, .constant (.int 0)],
                    replacements := [], failBlock := some 2 }) := rfl
  change (match (branchTwoStepFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime branchTwoStepFullSsa (State.initial ⟨0, 0⟩ process [.int 0]) b) = _
  rw [hb0]
  have hreq : Prim.eval runtime 0 process .requireExact [.int 0, .int 0] =
      .values [] process [] := by simp [Prim.eval, FullVal.exactEq]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
    State.initial, State.withRegs, State.atPc, hreq, FullSsa.bindResults, State.advance]

private theorem branchTwoStep_step1_zero {World : Type} (runtime : Runtime World)
    (process : Process World) :
    FullSsa.step runtime branchTwoStepFullSsa ((State.initial ⟨0, 0⟩ process [.int 0]).atPc 1) =
      .done [.evReturn (.int 10)] (.returned (.int 10)) := by
  unfold FullSsa.step
  have hb1 : (branchTwoStepFullSsa.blocks 0)[1]? = some (.control (.ret (.constant (.int 10)))) := rfl
  change (match (branchTwoStepFullSsa.blocks 0)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime branchTwoStepFullSsa ((State.initial ⟨0, 0⟩ process [.int 0]).atPc 1) b) = _
  rw [hb1]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, State.initial, State.atPc,
    returnValue, returnValues]

private theorem branchTwoStep_step0_ne {World : Type} (runtime : Runtime World)
    (process : Process World) {v : FullVal} (hv : v.exactEq (.int 0) = false) :
    FullSsa.step runtime branchTwoStepFullSsa (State.initial ⟨0, 0⟩ process [v]) =
      .next [] ((State.initial ⟨0, 0⟩ process [v]).atPc 2) := by
  unfold FullSsa.step
  have hb0 : (branchTwoStepFullSsa.blocks 0)[0]? =
      some (.prim { op := .requireExact, args := [.param 1, .constant (.int 0)],
                    replacements := [], failBlock := some 2 }) := rfl
  change (match (branchTwoStepFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime branchTwoStepFullSsa (State.initial ⟨0, 0⟩ process [v]) b) = _
  rw [hb0]
  obtain ⟨exc, hreq⟩ : ∃ exc, Prim.eval runtime 0 process .requireExact [v, .int 0] =
      .failed exc process [] := by
    simp [Prim.eval, hv]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
    State.initial, State.atPc, hreq, jump, TracedStep.prepend]

private theorem branchTwoStep_step1_ne {World : Type} (runtime : Runtime World)
    (process : Process World) (v : FullVal) :
    FullSsa.step runtime branchTwoStepFullSsa ((State.initial ⟨0, 0⟩ process [v]).atPc 2) =
      .done [.evReturn (.int 15)] (.returned (.int 15)) := by
  unfold FullSsa.step
  have hb2 : (branchTwoStepFullSsa.blocks 0)[2]? = some (.control (.ret (.constant (.int 15)))) := rfl
  change (match (branchTwoStepFullSsa.blocks 0)[2]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime branchTwoStepFullSsa ((State.initial ⟨0, 0⟩ process [v]).atPc 2) b) = _
  rw [hb2]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, State.initial, State.atPc,
    returnValue, returnValues]

/-- `branchTwoStepFullSsa` unconditionally has a `PreemptionCertificate` with
bound `R = 1` (every local step strictly moves `pc` from `0` to `1` or `2`,
and `pc ∈ {1, 2}` immediately terminates). -/
private noncomputable def branchTwoStep_preemption {World : Type} (runtime : Runtime World) :
    PreemptionCertificate (reachableLocalStep runtime branchTwoStepFullSsa) where
  pointId s := s.frame.point.pc
  edges p q := p = 0 ∧ (q = 1 ∨ q = 2)
  checks _ := False
  rankBound := 1
  rank :=
    { rank := fun p => if p = 0 then 1 else 0
      bounded := fun n => by split <;> omega
      decreasing := fun _ _ h _ => by rcases h with ⟨rfl, rfl | rfl⟩ <;> decide }
  contract := by
    refine ⟨?_, ?_, ?_⟩
    · intro s _ s' hstep
      obtain ⟨trace, hreach, _⟩ := hstep
      have hloc := (reachableLocalStep_next.mp hreach).2
      have ⟨hssa, hact⟩ := scopedStep_next.mp hloc
      unfold FullSsa.step at hssa
      by_cases hm : s.frame.point.modAtom = 0
      · simp only [branchTwoStepFullSsa, State.currentModule, hm, ↓reduceIte] at hssa
        match hpc : s.frame.point.pc with
        | 0 =>
          simp only [hpc] at hssa
          change FullSsa.execPrim runtime s
            ({ op := .requireExact, args := [.param 1, .constant (.int 0)],
               replacements := [], failBlock := some 2 } : FullSsa.PrimBlock) = _ at hssa
          unfold FullSsa.execPrim at hssa
          cases hread : s.frame.regs 0 with
          | none => simp [FullSsa.Operand.read, hread] at hssa
          | some v =>
            simp [FullSsa.Operand.read, hread] at hssa
            cases hv : v.exactEq (.int 0) with
            | true =>
              have hreq : Prim.eval runtime s.currentModule s.process .requireExact [v, .int 0] =
                  .values [] s.process [] := by simp [Prim.eval, hv]
              simp [hreq, FullSsa.bindResults, State.advance] at hssa
              rcases hssa with ⟨_, rfl⟩
              exact ⟨hpc, Or.inl (by simp [Sim.BeamToSsa.FullTrace.reductionMachine, hpc, State.atPc, State.withRegs])⟩
            | false =>
              obtain ⟨exc, hreq⟩ : ∃ exc, Prim.eval runtime s.currentModule s.process .requireExact [v, .int 0] =
                  .failed exc s.process [] := by
                simp [Prim.eval, hv]
              simp [hreq, jump, hpc, TracedStep.prepend] at hssa
              rcases hssa with ⟨_, rfl⟩
              exact ⟨hpc, Or.inr rfl⟩
        | 1 =>
          have hlocal := hact.1
          simp [ssaLocalPoint, branchTwoStepFullSsa, State.currentModule, hm, hpc, ssaLocalBlock] at hlocal
        | 2 =>
          have hlocal := hact.1
          simp [ssaLocalPoint, branchTwoStepFullSsa, State.currentModule, hm, hpc, ssaLocalBlock] at hlocal
        | n + 3 =>
          simp [hpc] at hssa
      · simp [branchTwoStepFullSsa, State.currentModule, hm] at hssa
    · intro _ _ _ h; exact h.elim
    · intro s s' hstep _
      obtain ⟨trace, hreach, _⟩ := hstep
      have hloc := (reachableLocalStep_next.mp hreach).2
      have ⟨hssa, hact⟩ := scopedStep_next.mp hloc
      unfold FullSsa.step at hssa
      by_cases hm : s.frame.point.modAtom = 0
      · simp only [branchTwoStepFullSsa, State.currentModule, hm, ↓reduceIte] at hssa
        match hpc : s.frame.point.pc with
        | 0 =>
          simp only [hpc] at hssa
          change FullSsa.execPrim runtime s
            ({ op := .requireExact, args := [.param 1, .constant (.int 0)],
               replacements := [], failBlock := some 2 } : FullSsa.PrimBlock) = _ at hssa
          unfold FullSsa.execPrim at hssa
          cases hread : s.frame.regs 0 with
          | none => simp [FullSsa.Operand.read, hread] at hssa
          | some v =>
            simp [FullSsa.Operand.read, hread] at hssa
            cases hv : v.exactEq (.int 0) with
            | true =>
              have hreq : Prim.eval runtime s.currentModule s.process .requireExact [v, .int 0] =
                  .values [] s.process [] := by simp [Prim.eval, hv]
              simp [hreq, FullSsa.bindResults, State.advance] at hssa
              rcases hssa with ⟨_, rfl⟩
              rfl
            | false =>
              obtain ⟨exc, hreq⟩ : ∃ exc, Prim.eval runtime s.currentModule s.process .requireExact [v, .int 0] =
                  .failed exc s.process [] := by
                simp [Prim.eval, hv]
              simp [hreq, jump, hpc, TracedStep.prepend] at hssa
              rcases hssa with ⟨_, rfl⟩
              rfl
        | 1 =>
          have hlocal := hact.1
          simp [ssaLocalPoint, branchTwoStepFullSsa, State.currentModule, hm, hpc, ssaLocalBlock] at hlocal
        | 2 =>
          have hlocal := hact.1
          simp [ssaLocalPoint, branchTwoStepFullSsa, State.currentModule, hm, hpc, ssaLocalBlock] at hlocal
        | n + 3 => simp [hpc] at hssa
      · simp [branchTwoStepFullSsa, State.currentModule, hm] at hssa

/-- Stage 3: lower `branchAfterFullSsa` (output of `opt.rewrite.remove_unreachable`)
into the 2-step `branchTwoStepFullSsa` matching the emitted branch machine code. -/
theorem branchToTwoStepStage :
    ProductionOptStage (fun _ => True) branchAfterFullSsa branchTwoStepFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, branchAfterFullSsa_exports_eq, branchTwoStepFullSsa]
      signatures := by simp [branchAfterFullSsa_funs_eq, branchTwoStepFullSsa]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, branchAfterFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, branchTwoStepFullSsa] at ht
      by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons v xs =>
            cases xs with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              have ⟨_, ⟨kp, hPdone⟩, _⟩ := branchCoreFullSsa_steps runtime branchAfterFullSsa
                rfl rfl rfl rfl rfl rfl rfl rfl process v
              refine branch_refines_of_quiet_return runtime hPdone ?_
              intro fuel
              cases hv : v.exactEq (.int 0) with
              | true =>
                have hveq : v = .int 0 := (exactEq_int_zero_iff v).mp hv
                subst hveq
                cases fuel with
                | zero => exact Or.inl ⟨_, rfl⟩
                | succ m => cases m with
                  | zero => exact Or.inl ⟨(State.initial ⟨0, 0⟩ process [.int 0]).atPc 1, by simp [TracedStep.run, branchTwoStep_step0_zero]⟩
                  | succ _ => exact Or.inr (by simp [branchReturnVal, hv, TracedStep.run,
                      branchTwoStep_step0_zero, branchTwoStep_step1_zero])
              | false =>
                cases fuel with
                | zero => exact Or.inl ⟨_, rfl⟩
                | succ m => cases m with
                  | zero => exact Or.inl ⟨(State.initial ⟨0, 0⟩ process [v]).atPc 2, by simp [TracedStep.run, branchTwoStep_step0_ne runtime process hv]⟩
                  | succ _ => exact Or.inr (by simp [branchReturnVal, hv, TracedStep.run,
                      branchTwoStep_step0_ne runtime process hv, branchTwoStep_step1_ne])
        · simp [hacc] at hs
      · simp [h] at hs)
    { infinite := fun {_} runtime _ _ call process {_ _} _ ht _ => by
        simp only [ExportedCall.entry, branchTwoStepFullSsa] at ht
        by_cases h : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
        · rcases h with ⟨hm, hf, ha⟩
          simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
          by_cases hacc : call.args.all CallRep.term.accepts = true
          · simp only [hacc, ↓reduceIte] at ht
            cases ht
            cases hargs : call.args with
            | nil => simp [hargs] at ha
            | cons v xs =>
              cases xs with
              | cons _ _ => simp [hargs] at ha
              | nil =>
                intro states events ⟨h0, hstep⟩
                cases hv : v.exactEq (.int 0) with
                | true =>
                  have hveq : v = .int 0 := (exactEq_int_zero_iff v).mp hv
                  subst hveq
                  have h1 := hstep 0; rw [h0, branchTwoStep_step0_zero] at h1; injection h1 with _ h1s
                  have h2 := hstep 1; rw [← h1s, branchTwoStep_step1_zero] at h2; cases h2
                | false =>
                  have h1 := hstep 0; rw [h0, branchTwoStep_step0_ne runtime process hv] at h1
                  injection h1 with _ h1s
                  have h2 := hstep 1; rw [← h1s, branchTwoStep_step1_ne] at h2; cases h2
          · simp [hacc] at ht
        · simp [h] at ht
      preemption := fun {_} runtime _ _ _ => ⟨branchTwoStep_preemption runtime⟩ }

private theorem branchTwoStep_linked :
    (optimizePrograms [] branchTwoStepFullSsa).RuntimeLinked identityRuntime :=
  Or.inr ⟨rfl, rfl⟩
private theorem branchTwoStep_entry0 :
    branchCall0.entry (optimizePrograms [] branchTwoStepFullSsa) = some ⟨0, 0⟩ := rfl
private theorem branchTwoStep_entry1 :
    branchCall1.entry (optimizePrograms [] branchTwoStepFullSsa) = some ⟨0, 0⟩ := rfl
private theorem branchTwoStep_valid0 :
    branchCall0.ValidFor (optimizePrograms [] branchTwoStepFullSsa) := by
  intro v hv; simp only [branchCall0, List.mem_singleton] at hv; subst hv; exact .int 0
private theorem branchTwoStep_valid1 :
    branchCall1.ValidFor (optimizePrograms [] branchTwoStepFullSsa) := by
  intro v hv; simp only [branchCall1, List.mem_singleton] at hv; subst hv; exact .int 1

private noncomputable def branchFallthroughSelection :
    MachOpSelection branchMachOps.val identityRuntime
      (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] branchTwoStepFullSsa) witnessRegisterPlacement) where
  represents src s :=
    (src = State.initial ⟨0, 0⟩ identityProcess [.int 0] ∧ s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = ()) ∨
    (src = (State.initial ⟨0, 0⟩ identityProcess [.int 0]).atPc 1 ∧ s.1.pc = 7 ∧ s.1.regs 0 = 10 ∧ s.2 = ())
  group s tr t :=
    s.1 = branchMachInit 0 ∧ t.1 = branchFallthroughFinal ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 7 ∧ s.1.regs 0 = 10 ∧ s.2 = () ∧ tr = [.evReturn (.int 10)] ∧ final = .returned (.int 10)
  groupPath s tr t h := by
    obtain ⟨hs, ht, hw, hw', rfl⟩ := h
    exact ⟨rfl, hw.trans hw'.symm, by rw [hs, ht]; exact branch_fallthrough_run⟩
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, rfl, rfl⟩ := h; exact Or.inl ⟨.int 10, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    obtain ⟨hs, ht, _, hw', rfl⟩ := hgrp
    rcases hrep with ⟨rfl, _, _, _⟩ | ⟨rfl, hpc, _, _⟩
    · refine ⟨(State.initial ⟨0, 0⟩ identityProcess [.int 0]).atPc 1, [], ?_, ?_, rfl⟩
      · rw [Sim.SsaToMach.FullTrace.step_correct]; exact branchTwoStep_step0_zero identityRuntime identityProcess
      · exact Or.inr ⟨rfl, by rw [ht]; exact branchFallthroughFinal_pc,
          by rw [ht]; exact branchFallthroughFinal_r0, hw'⟩
    · rw [hs] at hpc; cases hpc
  finish src s tr final hrep hstop := by
    obtain ⟨hpc, _, _, rfl, rfl⟩ := hstop
    rcases hrep with ⟨rfl, hpc0, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [hpc0] at hpc; cases hpc
    · refine ⟨[.evReturn (.int 10)], ?_, rfl⟩
      rw [Sim.SsaToMach.FullTrace.step_correct]; exact branchTwoStep_step1_zero identityRuntime identityProcess

private noncomputable def branchTakenSelection :
    MachOpSelection branchMachOps.val identityRuntime
      (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] branchTwoStepFullSsa) witnessRegisterPlacement) where
  represents src s :=
    (src = State.initial ⟨0, 0⟩ identityProcess [.int 1] ∧ s.1.pc = 0 ∧ s.1.regs 0 = 1 ∧ s.2 = ()) ∨
    (src = (State.initial ⟨0, 0⟩ identityProcess [.int 1]).atPc 2 ∧ s.1.pc = 7 ∧ s.1.regs 0 = 15 ∧ s.2 = ())
  group s tr t :=
    s.1 = branchMachInit 1 ∧ t.1 = branchTakenFinal ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 7 ∧ s.1.regs 0 = 15 ∧ s.2 = () ∧ tr = [.evReturn (.int 15)] ∧ final = .returned (.int 15)
  groupPath s tr t h := by
    obtain ⟨hs, ht, hw, hw', rfl⟩ := h
    exact ⟨rfl, hw.trans hw'.symm, by rw [hs, ht]; exact branch_taken_run⟩
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, rfl, rfl⟩ := h; exact Or.inl ⟨.int 15, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    obtain ⟨hs, ht, _, hw', rfl⟩ := hgrp
    rcases hrep with ⟨rfl, _, _, _⟩ | ⟨rfl, hpc, _, _⟩
    · refine ⟨(State.initial ⟨0, 0⟩ identityProcess [.int 1]).atPc 2, [], ?_, ?_, rfl⟩
      · rw [Sim.SsaToMach.FullTrace.step_correct]
        exact branchTwoStep_step0_ne identityRuntime identityProcess (by simp [FullVal.exactEq])
      · exact Or.inr ⟨rfl, by rw [ht]; exact branchTakenFinal_pc,
          by rw [ht]; exact branchTakenFinal_r0, hw'⟩
    · rw [hs] at hpc; cases hpc
  finish src s tr final hrep hstop := by
    obtain ⟨hpc, _, _, rfl, rfl⟩ := hstop
    rcases hrep with ⟨rfl, hpc0, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [hpc0] at hpc; cases hpc
    · refine ⟨[.evReturn (.int 15)], ?_, rfl⟩
      rw [Sim.SsaToMach.FullTrace.step_correct]
      exact branchTwoStep_step1_ne identityRuntime identityProcess (.int 1)

private theorem branchMachOps_fragA64 :
    ∀ (i : Nat) op, branchMachOps.val[i]? = some op → Sim.FragA64 op := by
  intro i op h
  rcases branch_ops_get h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · change Sim.A64Reg 0; unfold Sim.A64Reg; decide
  · exact Or.inr (fun _ _ => rfl)
  · change Sim.A64Reg 0; unfold Sim.A64Reg; decide
  · trivial
  · trivial
  · change Sim.A64Reg 0; unfold Sim.A64Reg; decide
  · trivial

private theorem branchMachOps_fragX86 :
    ∀ (i : Nat) op, branchMachOps.val[i]? = some op → Sim.FragX86 op := by
  intro i op h
  rcases branch_ops_get h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · simp [Sim.FragX86]
  · exact Or.inr (fun _ _ => rfl)
  · simp [Sim.FragX86]
  · trivial
  · trivial
  · simp [Sim.FragX86]
  · trivial

private theorem branchFullPipeline :
    ProductionPipeline (fun _ => True) branchFullSsa branchTwoStepFullSsa :=
  ProductionPipeline.cons bridgeBranchToCoreStage
    (ProductionPipeline.cons branchRemoveUnreachableStage
      (ProductionPipeline.cons branchToTwoStepStage (ProductionPipeline.nil _)))

/-- **AArch64 fallthrough path** (`x0 = 0` → `cpu.x 0 = 10`) on concrete
116-byte `branchBeamBytes` (zero `decodeOk`), real `opt.rewrite.remove_unreachable`,
and real emitted `CmpRI + B.ne + MovRI + B + Label` machine code with `x27` bound. -/
theorem example_branch_fallthrough_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := branchSingleReturnAbi (.int 10) (fun s : Sim.A64St => s.x 0 = 10)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi identityRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] branchTwoStepFullSsa) witnessRegisterPlacement))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 branchMachOps 2#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending branchMachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS branchMachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage branchBeamBytes original ∧
      branchCall0.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage branchBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess branchCall0.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage branchBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess branchCall0.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] branchTwoStepFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  exact beam_bytes_after_production_pipeline_to_a64_charging
    branchFullPipeline [] identityLinkage branchBeamBytes identityRuntime trivial
    branchBeamModule branchBeamBytes_decode
    ⟨branchFullBeam, branchBeamModule_representable⟩ branchBeamBytes_decodeToFullSsa
    e0 branchMachOps 2#u32 0#usize 0#u32 branchMachOps_fragA64 branch_labels
    (by change 140 < U32.max; scalar_tac) (by decide)
    (branchSingleReturnAbi (.int 10) (fun s : Sim.A64St => s.x 0 = 10)) positiveCosts witnessRegisterPlacement
    branchCall0 identityProcess branchTwoStep_linked branchTwoStep_valid0 branchTwoStep_entry0
    branchFallthroughSelection.toCharging (branchMachInit 0) rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr pending m₀ m₁ _ cpu tr w₁ _ hfirst hlast hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = branchMachInit 0 at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      have hm1Match := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hfirst)).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, hw⟩ | ⟨rfl, hm0Pc, h10, _⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hfirst)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hlast)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 10 := by rw [← hm1r, ← hreg, h10]
        exact ((by decide : (0 : BitVec 64) ≠ 10) hEq).elim)
    (fun addr pending m₀ m₁ cpu tr fin w hfirst hlast hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      have hm1Match := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hlast)).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hfirst)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hEq : (0 : BitVec 64) = 10 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 10) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr pending m cpu w v hlast hm hstop => by
      obtain ⟨hmPc, hm10, _, htr, _⟩ := hstop
      cases htr
      have hmMatch := ((Sim.a64_fused_match_boundary (hmPc ▸ hlast)).mp hm).2
      exact ⟨(hmMatch.regs 0 (by unfold Sim.A64Reg; decide)).trans hm10, rfl⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-- **AArch64 taken path** (`x0 = 1` → `cpu.x 0 = 15`) on the EXACT SAME
116-byte `branchBeamBytes` and emitted `branchMachOps` with `x27` bound. -/
theorem example_branch_taken_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := branchSingleReturnAbi (.int 15) (fun s : Sim.A64St => s.x 0 = 15)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi identityRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] branchTwoStepFullSsa) witnessRegisterPlacement))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 branchMachOps 2#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending branchMachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS branchMachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage branchBeamBytes original ∧
      branchCall1.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage branchBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess branchCall1.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage branchBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess branchCall1.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] branchTwoStepFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  exact beam_bytes_after_production_pipeline_to_a64_charging
    branchFullPipeline [] identityLinkage branchBeamBytes identityRuntime trivial
    branchBeamModule branchBeamBytes_decode
    ⟨branchFullBeam, branchBeamModule_representable⟩ branchBeamBytes_decodeToFullSsa
    e0 branchMachOps 2#u32 0#usize 0#u32 branchMachOps_fragA64 branch_labels
    (by change 140 < U32.max; scalar_tac) (by decide)
    (branchSingleReturnAbi (.int 15) (fun s : Sim.A64St => s.x 0 = 15)) positiveCosts witnessRegisterPlacement
    branchCall1 identityProcess branchTwoStep_linked branchTwoStep_valid1 branchTwoStep_entry1
    branchTakenSelection.toCharging (branchMachInit 1) rfl rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr pending m₀ m₁ _ cpu tr w₁ _ hfirst hlast hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = branchMachInit 1 at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      have hm1Match := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hfirst)).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h1, hw⟩ | ⟨rfl, hm0Pc, h15, _⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hfirst)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h1, hw⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hlast)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hm1r : m₁.regs 0 = 1 := by rw [hm1Eq]; rfl
        have hEq : (1 : BitVec 64) = 15 := by rw [← hm1r, ← hreg, h15]
        exact ((by decide : (1 : BitVec 64) ≠ 15) hEq).elim)
    (fun addr pending m₀ m₁ cpu tr fin w hfirst hlast hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      have hm1Match := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hlast)).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h1, _⟩ | ⟨rfl, _, _, _⟩
      · have hm0Match := ((Sim.a64_fused_match_boundary (hm0Pc ▸ hfirst)).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide), hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hEq : (1 : BitVec 64) = 15 := by rw [← h1, hreg, hm1r]
        exact ((by decide : (1 : BitVec 64) ≠ 15) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr pending m cpu w v hlast hm hstop => by
      obtain ⟨hmPc, hm15, _, htr, _⟩ := hstop
      cases htr
      have hmMatch := ((Sim.a64_fused_match_boundary (hmPc ▸ hlast)).mp hm).2
      exact ⟨(hmMatch.regs 0 (by unfold Sim.A64Reg; decide)).trans hm15, rfl⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-- **x86-64 fallthrough path** (`x0 = 0` → `cpu.r 0 = 10`) on concrete
116-byte `branchBeamBytes` (zero `decodeOk`), real `opt.rewrite.remove_unreachable`,
and real emitted `CmpRI + JNE + MovRI + JMP + Label` machine code with `r14` bound. -/
theorem example_branch_fallthrough_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := branchSingleReturnAbi (.int 10) (fun s : Sim.X86St => s.r 0 = 10)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi identityRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] branchTwoStepFullSsa) witnessRegisterPlacement))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 branchMachOps 2#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS branchMachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage branchBeamBytes original ∧
      branchCall0.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage branchBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess branchCall0.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage branchBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess branchCall0.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] branchTwoStepFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  exact beam_bytes_after_production_pipeline_to_x86_charging
    branchFullPipeline [] identityLinkage branchBeamBytes identityRuntime trivial
    branchBeamModule branchBeamBytes_decode
    ⟨branchFullBeam, branchBeamModule_representable⟩ branchBeamBytes_decodeToFullSsa
    e0 branchMachOps 2#u32 0#usize 0#u32 branchMachOps_fragX86 branch_labels
    (by change 70 < U32.max; scalar_tac) (by decide)
    (branchSingleReturnAbi (.int 10) (fun s : Sim.X86St => s.r 0 = 10)) positiveCosts witnessRegisterPlacement
    branchCall0 identityProcess branchTwoStep_linked branchTwoStep_valid0 branchTwoStep_entry0
    branchFallthroughSelection.toCharging (branchMachInit 0) rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr m₀ m₁ _ cpu tr w₁ _ hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = branchMachInit 0 at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      rcases hrep with ⟨rfl, _, h0, hw⟩ | ⟨rfl, _, h10, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 10 := by rw [← hm1r, ← hreg, h10]
        exact ((by decide : (0 : BitVec 64) ≠ 10) hEq).elim)
    (fun addr m₀ m₁ cpu tr fin w hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      rcases hrep with ⟨rfl, _, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hEq : (0 : BitVec 64) = 10 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 10) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr m cpu w v hm hstop => by
      obtain ⟨_, hm10, _, htr, _⟩ := hstop
      cases htr
      exact ⟨(hm.2.regs 0 (by decide)).trans hm10, rfl⟩)
    (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-- **x86-64 taken path** (`x0 = 1` → `cpu.r 0 = 15`) on the EXACT SAME
116-byte `branchBeamBytes` and emitted `branchMachOps` with `r14` bound. -/
theorem example_branch_taken_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := branchSingleReturnAbi (.int 15) (fun s : Sim.X86St => s.r 0 = 15)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi identityRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] branchTwoStepFullSsa) witnessRegisterPlacement))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 branchMachOps 2#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS branchMachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage branchBeamBytes original ∧
      branchCall1.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage branchBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess branchCall1.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage branchBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess branchCall1.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] branchTwoStepFullSsa)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  exact beam_bytes_after_production_pipeline_to_x86_charging
    branchFullPipeline [] identityLinkage branchBeamBytes identityRuntime trivial
    branchBeamModule branchBeamBytes_decode
    ⟨branchFullBeam, branchBeamModule_representable⟩ branchBeamBytes_decodeToFullSsa
    e0 branchMachOps 2#u32 0#usize 0#u32 branchMachOps_fragX86 branch_labels
    (by change 70 < U32.max; scalar_tac) (by decide)
    (branchSingleReturnAbi (.int 15) (fun s : Sim.X86St => s.r 0 = 15)) positiveCosts witnessRegisterPlacement
    branchCall1 identityProcess branchTwoStep_linked branchTwoStep_valid1 branchTwoStep_entry1
    branchTakenSelection.toCharging (branchMachInit 1) rfl (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr m₀ m₁ _ cpu tr w₁ _ hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = branchMachInit 1 at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      rcases hrep with ⟨rfl, _, h1, hw⟩ | ⟨rfl, _, h15, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h1, hw⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hm1r : m₁.regs 0 = 1 := by rw [hm1Eq]; rfl
        have hEq : (1 : BitVec 64) = 15 := by rw [← hm1r, ← hreg, h15]
        exact ((by decide : (1 : BitVec 64) ≠ 15) hEq).elim)
    (fun addr m₀ m₁ cpu tr fin w hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      rcases hrep with ⟨rfl, _, h1, _⟩ | ⟨rfl, _, _, _⟩
      · have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
        have hEq : (1 : BitVec 64) = 15 := by rw [← h1, hreg, hm1r]
        exact ((by decide : (1 : BitVec 64) ≠ 15) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr m cpu w v hm hstop => by
      obtain ⟨_, hm15, _, htr, _⟩ := hstop
      cases htr
      exact ⟨(hm.2.regs 0 (by decide)).trans hm15, rfl⟩)
    (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

end BeamcProofs.Opt.FullPassSound.BranchAndExitWitnesses
