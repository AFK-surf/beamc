/-
**Owned ops and quiet site prefixes on x86-64 (B4)**.

* `owned_plan`: an op the local layout owns whose result moves the native pc (`moves`: the op's
  bytes are not empty, or its jump does not land on itself) is a block: `local_plan`'s second case
  (no native step) cannot happen.
* `Lane.quietCons` / `plan_quietStep`: one quiet native step matched by one `MachEv` edge with
  nothing emitted, in front of the plan of the edge's result.
* `cmpTest_plan`: `CmpRI r0 0` as the encoder's compare site `test rax, rax` (`F0SiteWitness`):
  one quiet step setting the flags `cmp rax, 0` sets, in front of the plan of the next op.
-/
import BeamcProofs.Sim.MachToIsa.X86RunPlan

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim

variable {dataAddr : String → Option (BitVec 64)}

open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach MachEv
open BeamcProofs.Top (Lane BlockExit RelSeg)

section

variable {World : Type} {I : LTS} {abi : EventABI I.St World} {runtime : Runtime World}
  {reds : RedsBackend I.St} {costs : Nat → Option Nat}

/-- A forced quiet step in front of a lane. -/
theorem Lane.quietCons {n : Nat} {s s' : I.St} {u : EventState I.St World} {world : World}
    (here : QuietPoint I abi reds costs s) (first : I.step s none s')
    (rest : Lane (EventEdge I abi runtime reds costs) (EventFinal abi) n ⟨s', world⟩ u) :
    Lane (EventEdge I abi runtime reds costs) (EventFinal abi) (n + 1) ⟨s, world⟩ u := by
  refine .succ (fun _ _ => here.not_final) (fun _ _ stepped => (here.edge stepped).1) ?_
    ⟨[], ⟨s', world⟩, .instruction here.noSite first⟩
  intro out v stepped
  obtain ⟨_, sameWorld, step⟩ := here.edge stepped
  have same : v.cpu = s' := here.det _ _ _ _ step first
  obtain ⟨cpu, w⟩ := v
  simp only at sameWorld same
  subst sameWorld same
  exact rest

end

variable {W : Type} {code : List Std.U8} {relocs : List Reloc} {abi : EventABI X86St W}
  {runtime : Runtime W} {reds : RedsBackend X86St} {costs : Nat → Option Nat} {mabi : Abi}
  {prog : Prog} {tbl : AbiTable W} {ret : Nat} {dep : Nat → Nat → Bool}
  {start : Nat → Nat → Bool}

/-- **An owned op that moves the pc is a block** (`local_plan` without its no-step case). -/
theorem owned_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {ops : List mach.MachOp} {own : Nat → Prop} {x : X86St} {ms : State W} {m' : MState}
    {world : W} (running : ms.outcome = .running) (pending : ms.proc.pendingExit = none)
    (hw : world = ms.proc.world) (rel : IsaMachEvRelX86 mabi prog ms x)
    (fn : prog.funcs[ms.func]? = some ops)
    (layout : X86LocalLayout ops code (opAddrOf prog ms.func) own) (owned : own ms.m.pc)
    (mstep : MachStep ops ms.m m') (top' : TopRet mabi dep prog { ms with m := m' })
    (facts' : TopFacts dep prog { ms with m := m' }) (start' : start ms.func m'.pc = true)
    (zone : X86PlainBody code relocs costs (opAddrOf prog ms.func ms.m.pc)
      (localEnd (opAddrOf prog ms.func) ms.m.pc))
    (keep : ∀ r, r = 4 ∨ r = 15 → m'.regs r = ms.m.regs r) (heap : HeapStep mabi ms m')
    (heapLimit : m'.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)) =
      ms.m.mem.read64 (ms.proc.ctxAddr + BitVec.ofNat 64 (mabi.ctxOff .heapLimit)))
    (moves : opAddrOf prog ms.func m'.pc ≠ opAddrOf prog ms.func ms.m.pc) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n ⟨x, world⟩ u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  rcases local_plan (tbl := tbl) (runtime := runtime) (ret := ret) (world := world) quiet pcOf
      running pending hw rel fn layout owned mstep top' facts' start' zone keep heap heapLimit with
    h | matched
  · exact h
  · exact absurd (matched.1.symm.trans rel.match_.1) moves

/-- **A quiet step in front of a plan**: one quiet native step from `t`, matched by one `MachEv`
edge emitting nothing, then the plan of the edge's result from the step's target. -/
theorem plan_quietStep {t : EventState X86St W} {y : X86St} {ms ms' : State W}
    (here : QuietPoint (x86LTSR code relocs dataAddr) abi reds costs t.cpu)
    (first : (x86LTSR code relocs dataAddr).step t.cpu none y)
    (edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] ms')
    (next : ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n
        ⟨y, t.world⟩ u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms' u) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨n, u, lane, exit⟩ := next
  exact ⟨n + 1, u, Lane.quietCons here first lane, BlockExit.prefix (RelSeg.cons edge (.nil _)) rfl exit⟩

/-- The Mach state after `CmpRI a imm`. -/
abbrev cmpRIM (m : MState) (a : Std.U8) (imm : Std.I32) : MState :=
  (m.setFlags (some (m.regs a.val, imm.bv.signExtend 64))).adv

/-- **`CmpRI r0 0` as `test rax, rax`** (the encoder's compare site): the test is one quiet step to
the next op's address, with the flags `cmp rax, 0` sets; the plan of the next op follows (`next`,
given the relation and `TopRet` there). -/
theorem cmpTest_plan (quiet : CodeQuietX86 code abi) (pcOf : ∀ s, reds.pc s = s.pc)
    {t : EventState X86St W} {ms : State W} {ops : List mach.MachOp} {imm : Std.I32}
    (running : ms.outcome = .running) (frames : ms.frames = [])
    (rel : IsaMachEvRelX86 mabi prog ms t.cpu) (top : TopRet mabi dep prog ms)
    (facts : TopFacts dep prog ms)
    (fn : prog.funcs[ms.func]? = some ops) (hop : ops[ms.m.pc]? = some (.CmpRI 0#u8 imm))
    (himm : imm.bv.signExtend 64 = 0)
    (hb : X86BytesAt code t.cpu.pc F0SiteWitness.testRaxBytes)
    (notExtern : ¬ X86ExternAt code relocs t.cpu.pc) (noReloc : X86NoRelocAt code relocs t.cpu.pc)
    (noSite : costs t.cpu.pc = none)
    (hnext : opAddrOf prog ms.func (ms.m.pc + 1) = t.cpu.pc + 3)
    (depth : dep ms.func (ms.m.pc + 1) = dep ms.func ms.m.pc)
    (next : ∀ y, IsaMachEvRelX86 mabi prog { ms with m := cmpRIM ms.m 0#u8 imm } y →
      TopRet mabi dep prog { ms with m := cmpRIM ms.m 0#u8 imm } →
      TopFacts dep prog { ms with m := cmpRIM ms.m 0#u8 imm } →
      ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n ⟨y, t.world⟩ u ∧
        X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start
          { ms with m := cmpRIM ms.m 0#u8 imm } u) :
    ∃ n u, Lane (X86Edge code relocs dataAddr abi runtime reds costs) (EventFinal abi) n t u ∧
      X86Exit code relocs dataAddr abi runtime reds costs mabi prog tbl ret dep start ms u := by
  obtain ⟨x, world⟩ := t
  simp only at rel hb notExtern noReloc noSite hnext next ⊢
  have gpr : IsGpr (0#u8) := by unfold IsGpr; decide
  have edge : MachEvStep Arch.x86 mabi prog tbl runtime ms [] { ms with m := cmpRIM ms.m 0#u8 imm } :=
    MachEvStep.localOp running fn (MachStep.cmpRI hop gpr) (.of_mem rfl)
  let fl : X86Flags := x86AluFlags .And (x.r (0 : BitVec 4).toNat) (x.r (0 : BitVec 4).toNat)
  let y : X86St := ({ x with flags := fl }).adv F0SiteWitness.testRaxBytes.length
  have stepL : (x86LTS code).step x none y :=
    x86_step hb F0SiteWitness.decode_testRax (ExecX86.testRR (n := F0SiteWitness.testRaxBytes.length))
  have stepR := x86LTSR_step_of (dataAddr := dataAddr) notExtern noReloc stepL
  have det := x86LTSR_det_at (dataAddr := dataAddr) (relocs := relocs) hb F0SiteWitness.decode_testRax (by
    rintro ⟨d, r, he, -⟩; cases he)
  have inText : x.pc < code.length := hb.lt_length
  obtain ⟨noBif, noGc, noOther, noExit, noReturn, -⟩ := quiet x inText
  have here : QuietPoint (x86LTSR code relocs dataAddr) abi reds costs x :=
    ⟨by rw [pcOf]; exact noSite, noBif, noGc, noOther, noExit, noReturn, det⟩
  have hf : fl =
      x86SubFlags (x.r ((0#u8 : Std.U8).bv.setWidth 4).toNat) (imm.bv.signExtend 64) := by
    simp only [fl]
    rw [himm, x86_logic_flags .And (.inl rfl)]
    simp [aluVal]
  have regs : RegsRelX86 (cmpRIM ms.m 0#u8 imm) y := by
    have h := x86_cmp_rel rel.match_.2 (0#u8) (by decide) (imm.bv.signExtend 64)
      F0SiteWitness.testRaxBytes.length
    show RegsRelX86 (effCmp (0#u8 : Std.U8).val (imm.bv.signExtend 64) ms.m) y
    simp only [y]
    rw [hf]
    exact h
  have matched : X86Match (opAddrOf prog ms.func) (cmpRIM ms.m 0#u8 imm) y :=
    ⟨by simp only [y, X86St.adv, MState.adv, MState.setFlags]; rw [hnext]; rfl, regs⟩
  have rel' := rel.keep matched (fun _ _ => rfl) rfl
  have top' : TopRet mabi dep prog { ms with m := cmpRIM ms.m 0#u8 imm } :=
    top.keep rfl rfl (by simp only [MState.adv, MState.setFlags]; exact depth)
  have facts' : TopFacts dep prog { ms with m := cmpRIM ms.m 0#u8 imm } :=
    facts.keep rfl rfl (by simp only [MState.adv, MState.setFlags]; exact depth)
  exact plan_quietStep (t := ⟨x, world⟩) here stepR edge (next y rel' top' facts')

end BeamcProofs.Sim
