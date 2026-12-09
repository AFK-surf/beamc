import BeamcProofs.Sim.EndToEnd.OptimizerNative
import BeamcProofs.Opt.FullPassSound.All12.RealOptimizeProgram

set_option Elab.async false
set_option maxHeartbeats 3000000

namespace BeamcProofs.Sim.EndToEnd.OptimizerWitness

open Aeneas Aeneas.Std Result beamc_core
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted
open BeamcProofs.Opt.FullPassSound (MachOpSelection)
open BeamcProofs.Opt.FullPassSound.ProductionDriverStages
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram (realOptAdopt_eval)
open BeamToSsa.FullTrace (compile)

private inductive QuietReturn {S : Type} (step : S → TracedStep S) (value : FullVal) : S → Prop where
  | done {start} :
      step start = .done [.evReturn value] (.returned value) → QuietReturn step value start
  | next {start after} :
      step start = .next [] after → QuietReturn step value after → QuietReturn step value start

private theorem QuietReturn.completes {S : Type} {step : S → TracedStep S} {value start}
    (run : QuietReturn step value start) :
    ∃ fuel, TracedStep.run step fuel start = ([.evReturn value], some (.inl (.returned value))) := by
  induction run with
  | done finished => exact ⟨1, by simp only [TracedStep.run, finished]⟩
  | next advanced _ ih =>
    obtain ⟨fuel, finished⟩ := ih
    exact ⟨fuel + 1, by simp only [TracedStep.run, advanced, finished, List.nil_append]⟩

private theorem QuietReturn.prefix {S : Type} {step : S → TracedStep S} {value start}
    (run : QuietReturn step value start) (fuel : Nat) :
    (∃ remaining, TracedStep.run step fuel start = ([], some (.inr remaining))) ∨
      TracedStep.run step fuel start = ([.evReturn value], some (.inl (.returned value))) := by
  induction run generalizing fuel with
  | done finished =>
    cases fuel with
    | zero => exact .inl ⟨_, rfl⟩
    | succ fuel => exact .inr (by simp only [TracedStep.run, finished])
  | next advanced _ ih =>
    cases fuel with
    | zero => exact .inl ⟨_, rfl⟩
    | succ fuel => simpa only [TracedStep.run, advanced, List.nil_append] using ih fuel

private theorem QuietReturn.refines {World : Type} {runtime : Runtime World}
    {before after : FullSsa.Program} {s t : State World} {value : FullVal}
    (source : QuietReturn (FullSsa.step runtime before) value s)
    (target : QuietReturn (FullSsa.step runtime after) value t) :
    ForwardRewrite.Refines runtime before after s t := by
  obtain ⟨fuel, finished⟩ := source.completes
  constructor
  · rintro trace ⟨targetTrace, ⟨budget, observed⟩, projected⟩
    rcases target.prefix budget with ⟨_, stoppedEarly⟩ | complete
    · rw [stoppedEarly] at observed
      subst targetTrace
      exact ⟨[], ⟨0, rfl⟩, projected⟩
    · rw [complete] at observed
      subst targetTrace
      exact ⟨[.evReturn value], ⟨fuel, congrArg Prod.fst finished⟩, projected⟩
  · intro budget events final result
    rcases target.prefix budget with ⟨_, stoppedEarly⟩ | complete
    · rw [stoppedEarly] at result
      cases result
    · rw [complete] at result
      cases result
      exact ⟨fuel, _, finished, rfl⟩

private def register (s : State Unit) (slot : Nat) (n : Int) : State Unit :=
  (s.withRegs (s.frame.regs.write slot (.int n))).advance

def sourceEntry : State Unit := State.initial ⟨25, 2⟩ arithProcess arithCall.args

def optimizerEntry : State Unit := State.initial ⟨25, 0⟩ arithProcess arithCall.args

private def foldedEntry : State Unit := register optimizerEntry 6 27

private theorem sourceReturns :
    QuietReturn (FullSsa.step arithConstRuntime (compile arithConstFullBeam)) (.int 27) sourceEntry := by
  let branch := sourceEntry.atPc 3
  let computed := register branch 0 27
  have jumped : FullSsa.step arithConstRuntime (compile arithConstFullBeam) sourceEntry = .next [] branch := by
    have code : ((compile arithConstFullBeam).blocks 25)[2]? = some (.control (.branch 3)) := by cbv
    change (match ((compile arithConstFullBeam).blocks 25)[2]? with
      | none => TracedStep.stuck
      | some op => FullSsa.exec arithConstRuntime (compile arithConstFullBeam) sourceEntry op) = _
    rw [code]
    rfl
  have added : FullSsa.step arithConstRuntime (compile arithConstFullBeam) branch = .next [] computed := by
    have code : ((compile arithConstFullBeam).blocks 25)[3]? =
        some (.prim ⟨.add, [.constant (.int 15), .constant (.int 12)], [0], none⟩) := by cbv
    change (match ((compile arithConstFullBeam).blocks 25)[3]? with
      | none => TracedStep.stuck
      | some op => FullSsa.exec arithConstRuntime (compile arithConstFullBeam) branch op) = _
    rw [code]
    rfl
  have returned : FullSsa.step arithConstRuntime (compile arithConstFullBeam) computed =
      .done [.evReturn (.int 27)] (.returned (.int 27)) := by
    have code : ((compile arithConstFullBeam).blocks 25)[4]? = some (.control (.ret (.param 1))) := by cbv
    change (match ((compile arithConstFullBeam).blocks 25)[4]? with
      | none => TracedStep.stuck
      | some op => FullSsa.exec arithConstRuntime (compile arithConstFullBeam) computed op) = _
    rw [code]
    rfl
  exact .next jumped (.next added (.done returned))

private theorem originalReturns :
    QuietReturn (FullSsa.step arithConstRuntime arithFoldBeforeFullSsa) (.int 27) optimizerEntry := by
  let left := register optimizerEntry 4 15
  let right := register left 5 12
  let sum := register right 6 27
  have first : FullSsa.step arithConstRuntime arithFoldBeforeFullSsa optimizerEntry = .next [] left := rfl
  have second : FullSsa.step arithConstRuntime arithFoldBeforeFullSsa left = .next [] right := rfl
  have added : FullSsa.step arithConstRuntime arithFoldBeforeFullSsa right = .next [] sum := rfl
  have returned : FullSsa.step arithConstRuntime arithFoldBeforeFullSsa sum =
      .done [.evReturn (.int 27)] (.returned (.int 27)) := rfl
  exact .next first (.next second (.next added (.done returned)))

private theorem foldedStep :
    FullSsa.step arithConstRuntime arithFoldAfterFullSsa optimizerEntry = .next [] foldedEntry := rfl

private theorem foldedReturn :
    FullSsa.step arithConstRuntime arithFoldAfterFullSsa foldedEntry =
      .done [.evReturn (.int 27)] (.returned (.int 27)) := rfl

theorem arithVerified :
    VerifiedOptimizerRun arithConstRuntime arithFoldBeforeProg emptyProgramWitness arithFoldAfterProg
      (compile arithConstFullBeam) arithFoldAfterFullSsa sourceEntry optimizerEntry := by
  have folded := QuietReturn.next foldedStep (QuietReturn.done foldedReturn)
  exact ⟨.plain realOptAdopt_eval, _, _, _, optimizerEntry, arithFoldBefore_lower, arithFoldAfter_lower,
    sourceReturns.refines originalReturns, originalReturns.refines folded⟩

private theorem decoded : BeamToSsa.ByteProgram arithConstLinkage arithConstBytes arithConstFullBeam :=
  ⟨arithConstBeamModule, arithConstBytes_decode, arithConstBeamModule_representable⟩

/-- The folded program materializes 27 directly in the return register. -/
def foldedOps : Slice mach.MachOp := Slice.from [.MovRI 0#u8 27#u64] (by scalar_tac)

private theorem foldedOp {i : Nat} {op : mach.MachOp} (read : foldedOps.val[i]? = some op) :
    op = .MovRI 0#u8 27#u64 := by
  change ([mach.MachOp.MovRI 0#u8 27#u64])[i]? = some op at read
  cases i with
  | zero => exact Option.some.inj read.symm
  | succ i => simp at read

private theorem foldedLabels : LocalLabels foldedOps.val 0 := by
  have absent : ∀ {i l}, ¬ LabelAt foldedOps.val l i := by
    intro i l read
    cases foldedOp read
  exact ⟨fun _ _ read => (absent read).elim, fun _ _ _ read _ => (absent read).elim,
    fun _ condition _ read => by cases condition <;> cases foldedOp read⟩

def foldedLayout : SsaToMach.FullTrace.Placement where
  place _ n := .gpr n
  slot _ l := match l with | .gpr n => some n | _ => none
  recover _ _ := rfl

def nativeEntry : MState := exampleMachine

def nativeReturn : MState := (nativeEntry.set 0 27).adv

private theorem nativeRun : Mach.Star (machLTS foldedOps.val) nativeEntry [] nativeReturn := by
  have moved : (machLTS foldedOps.val).step nativeEntry none nativeReturn :=
    ⟨rfl, MachStep.movRI (d := 0#u8) (imm := 27#u64) rfl (by unfold IsGpr; decide)⟩
  exact .step moved (.refl _)

private def beforeMove (m : MState) : Prop := m.pc = 0 ∧ m.regs 0 = 0
private def afterMove (m : MState) : Prop := m.pc = 1 ∧ m.regs 0 = 27

def foldedSelection : MachOpSelection foldedOps.val arithConstRuntime
    (SsaToMach.FullTrace.step arithConstRuntime arithFoldAfterFullSsa foldedLayout) where
  represents s m := (s = optimizerEntry ∧ beforeMove m.1) ∨ (s = foldedEntry ∧ afterMove m.1)
  group m trace n := m.1 = nativeEntry ∧ n.1 = nativeReturn ∧ trace = []
  stops m trace final := afterMove m.1 ∧ trace = [.evReturn (.int 27)] ∧ final = .returned (.int 27)
  groupPath m _ n group := by
    obtain ⟨first, last, rfl⟩ := group
    exact ⟨rfl, Subsingleton.elim _ _, first.symm ▸ last.symm ▸ nativeRun⟩
  stopFinal _ _ _ stopped := by
    obtain ⟨_, rfl, rfl⟩ := stopped
    exact .inl ⟨.int 27, rfl, rfl⟩
  step s m _ n linked group := by
    obtain ⟨first, last, rfl⟩ := group
    rcases linked with ⟨rfl, _⟩ | ⟨_, moved⟩
    · exact ⟨foldedEntry, [], by rw [SsaToMach.FullTrace.step_correct]; exact foldedStep,
        .inr ⟨rfl, last.symm ▸ (show afterMove nativeReturn from ⟨rfl, rfl⟩)⟩, rfl⟩
    · rw [first] at moved
      exact False.elim (Nat.zero_ne_one moved.1)
  finish s m _ _ linked stopped := by
    obtain ⟨moved, rfl, rfl⟩ := stopped
    rcases linked with ⟨_, before⟩ | ⟨rfl, _⟩
    · exact False.elim (Nat.zero_ne_one (before.1.symm.trans moved.1))
    · exact ⟨[.evReturn (.int 27)], by rw [SsaToMach.FullTrace.step_correct]; exact foldedReturn, rfl⟩

def returnAbi {S : Type} (reg : S → BitVec 64) : EventABI S Unit where
  definingModule := fun _ => 25
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  exitAt := fun _ _ => False
  returnAt cpu v := reg cpu = 27 ∧ v = .int 27
  otherEvent := fun _ _ _ _ _ => False

private theorem selectionABI {S : Type} (reg : S → BitVec 64) {link : MState → S → Prop}
    (registerAgrees : ∀ {m cpu}, link m cpu → (m.pc = 0 ∨ m.pc = 1) → reg cpu = m.regs 0) :
    SelectionABI foldedSelection (returnAbi reg) link := by
  have sameReg {a b : MState} {cpu : S} (first : link a cpu) (second : link b cpu)
      (aPc : a.pc = 0 ∨ a.pc = 1) (bPc : b.pc = 0 ∨ b.pc = 1) : a.regs 0 = b.regs 0 :=
    (registerAgrees first aPc).symm.trans (registerAgrees second bPc)
  constructor
  · intro a b next cpu trace w w' first second group src relation
    obtain ⟨atStart, _, _⟩ := group
    change b = nativeEntry at atStart
    have bBefore : beforeMove b := by rw [atStart]; exact ⟨rfl, rfl⟩
    rcases relation with ⟨same, _⟩ | ⟨_, aAfter⟩
    · exact .inl ⟨same, bBefore⟩
    · have impossible := aAfter.2.symm.trans ((sameReg first second (.inr aAfter.1) (.inl bBefore.1)).trans bBefore.2)
      exact False.elim (by contradiction)
  · intro a b cpu trace final w first second stop src relation
    have bAfter : afterMove b := stop.1
    rcases relation with ⟨_, aBefore⟩ | ⟨same, _⟩
    · have impossible := aBefore.2.symm.trans ((sameReg first second (.inl aBefore.1) (.inr bAfter.1)).trans bAfter.2)
      exact False.elim (by contradiction)
    · exact .inr ⟨same, bAfter⟩
  · intro m cpu w value matching stopped
    obtain ⟨after, _, result⟩ := stopped
    cases result
    exact ⟨(registerAgrees matching (.inr after.1)).trans after.2, rfl⟩
  · intro _ _ _ _ _ impossible
    obtain ⟨_, _, eq⟩ := impossible
    cases eq

private theorem x86Register {address m cpu} (matching : X86Match address m cpu)
    (_ : m.pc = 0 ∨ m.pc = 1) : cpu.r 0 = m.regs 0 :=
  matching.2.1 0 (.inl (by decide))

private theorem a64Register {address pending m cpu} (zero : pending 0 = none) (one : pending 1 = none)
    (matching : A64FusedMatch address pending m cpu) (boundary : m.pc = 0 ∨ m.pc = 1) :
    cpu.x 0 = m.regs 0 := by
  have clear : pending m.pc = none := boundary.elim (fun pc => pc.symm ▸ zero) (fun pc => pc.symm ▸ one)
  exact ((a64_fused_match_boundary clear).mp matching).2.1 0 (.inl (by unfold A64Reg; decide))

private theorem completesNative {isa : Mach.LTS} {abi : EventABI isa.St Unit}
    {reds : RedsBackend isa.St} {link : MState → isa.St → Prop}
    {selected : TraceSelection isa abi arithConstRuntime reds (fun _ => none)
      (SsaToMach.FullTrace.step arithConstRuntime arithFoldAfterFullSsa foldedLayout)}
    (covers : EmitsSelection foldedSelection link selected) {cpu : isa.St}
    (initial : link nativeEntry cpu) :
    ∃ finalCpu, link nativeReturn finalCpu ∧
      EventPath (EventEdge isa abi arithConstRuntime reds (fun _ => none)) ⟨cpu, ()⟩ [] ⟨finalCpu, ()⟩ ∧
      SelectedTermination selected.group selected.stops ⟨cpu, ()⟩ [.evReturn (.int 27)] (.returned (.int 27)) := by
  obtain ⟨last, group, matching⟩ :=
    covers.group (m := nativeEntry) (next := nativeReturn) (trace := []) (w := ()) (w' := ())
      ⟨rfl, rfl, rfl⟩ initial
  have stopped := covers.stop (trace := [.evReturn (.int 27)]) (final := .returned (.int 27)) (w := ())
    ⟨⟨rfl, rfl⟩, rfl, rfl⟩ matching
  exact ⟨last, matching, selected.groupPath _ _ _ group, .step group (.finish stopped)⟩

private theorem nonemptyCode {code : List U8} {isa : Mach.LTS} {first last : isa.St} {trace : List Mach.Obs}
    (path : Mach.Star isa first trace last) (changed : first ≠ last)
    (fetch : code = [] → ∀ {s t event}, ¬ isa.step s event t) : code ≠ [] := by
  intro empty
  cases path with
  | refl => exact changed rfl
  | step stepped _ => exact fetch empty stepped

private theorem x86NoStep {code : List U8} (empty : code = []) {s t event} :
    ¬ (x86LTS code).step s event t := by
  rintro ⟨_, bytes, instruction, ⟨first, last, span, _⟩, decoded, _⟩
  have len := congrArg List.length (empty.symm.trans span)
  simp only [List.length_nil, List.length_append] at len
  have bytesEmpty : bytes = [] := List.length_eq_zero_iff.mp (by omega)
  subst bytes
  change none = some instruction at decoded
  contradiction

private theorem a64NoStep {code : List U8} (empty : code = []) {s t event} :
    ¬ (a64LTS code).step s event t := by
  rintro ⟨_, word, _, fetched, _, _⟩
  rw [empty] at fetched
  change none = some word at fetched
  contradiction

/-- The real x86 encoder and one terminating path of the folded program. -/
theorem folded_x86_witness :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := returnAbi (fun s : X86St => s.r 0)
    OptimizerResult arithFoldBeforeProg emptyProgramWitness arithFoldAfterProg ∧
    arithFoldAfterProg ≠ arithFoldBeforeProg ∧
    ∃ out e address,
      ∃ selected : TraceSelection (x86LTS e.buf.val) abi arithConstRuntime (x86RedsBackend e.buf.val)
        (fun _ => none) (SsaToMach.FullTrace.step arithConstRuntime arithFoldAfterFullSsa foldedLayout),
      ∃ last : X86St,
        encode.x86_64.emit_ops e0 foldedOps 0#u32 0#usize 0#u32 = ok (out, e) ∧ out.bad = false ∧ e.buf.val ≠ [] ∧
        EventPath (EventEdge (x86LTS e.buf.val) abi arithConstRuntime (x86RedsBackend e.buf.val)
          (fun _ => none)) ⟨x86Init address nativeEntry, ()⟩ [] ⟨last, ()⟩ ∧
        EventFinal abi ⟨last, ()⟩ [.evReturn (.int 27)] (.returned (.int 27)) ∧
        last.r 0 = 27 ∧
        SelectedTermination selected.group selected.stops ⟨x86Init address nativeEntry, ()⟩
          [.evReturn (.int 27)] (.returned (.int 27)) ∧
        SelectedBeamRefinement selected ⟨x86Init address nativeEntry, ()⟩ arithConstLinkage arithConstBytes
          arithConstFullBeam sourceEntry := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  let abi := returnAbi (fun s : X86St => s.r 0)
  obtain ⟨out, e, address, selected, emitted, good, _, simulation, covers, refines⟩ :=
    beam_opt_to_x86_refines decoded arithVerified e0 foldedOps 0#u32 0#usize 0#u32
      (fun _ _ read => foldedOp read ▸ (show FragX86 (.MovRI 0#u8 27#u64) by change 0 < 16; decide))
      foldedLabels (by change 10 < U32.max; scalar_tac) (by decide) abi foldedLayout foldedSelection nativeEntry rfl rfl
      (.inl ⟨rfl, rfl, rfl⟩) (fun _ => selectionABI _ x86Register)
  have initial := x86Init_match address nativeEntry rfl
  obtain ⟨last, matched, path, terminal⟩ := completesNative covers initial
  obtain ⟨cpu, executed, aligned⟩ := simulation.trace_preserved nativeRun _ initial
  have changed : x86Init address nativeEntry ≠ cpu := by
    intro same
    have result : cpu.r 0 = 27 := x86Register aligned (.inr rfl)
    rw [← same] at result
    exact (show (0 : BitVec 64) ≠ 27 by decide) result
  have result : last.r 0 = 27 := x86Register matched (.inr rfl)
  exact ⟨arithVerified.run, arithFoldAfterProg_ne_before, out, e, address, selected, last, emitted, good,
    nonemptyCode executed changed x86NoStep, path, .returned ⟨result, rfl⟩, result, terminal, refines⟩

/-- The real AArch64 encoder and one terminating path of the folded program. -/
theorem folded_a64_witness :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := returnAbi (fun s : A64St => s.x 0)
    OptimizerResult arithFoldBeforeProg emptyProgramWitness arithFoldAfterProg ∧
    arithFoldAfterProg ≠ arithFoldBeforeProg ∧
    ∃ out e address,
      ∃ selected : TraceSelection (a64LTS e.buf.val) abi arithConstRuntime (a64RedsBackend e.buf.val)
        (fun _ => none) (SsaToMach.FullTrace.step arithConstRuntime arithFoldAfterFullSsa foldedLayout),
      ∃ last : A64St,
        encode.aarch64.emit_ops e0 foldedOps 0#u32 0#usize 0#u32 = ok (out, e) ∧ out.bad = false ∧ e.buf.val ≠ [] ∧
        EventPath (EventEdge (a64LTS e.buf.val) abi arithConstRuntime (a64RedsBackend e.buf.val)
          (fun _ => none)) ⟨a64Init address nativeEntry, ()⟩ [] ⟨last, ()⟩ ∧
        EventFinal abi ⟨last, ()⟩ [.evReturn (.int 27)] (.returned (.int 27)) ∧
        last.x 0 = 27 ∧
        SelectedTermination selected.group selected.stops ⟨a64Init address nativeEntry, ()⟩
          [.evReturn (.int 27)] (.returned (.int 27)) ∧
        SelectedBeamRefinement selected ⟨a64Init address nativeEntry, ()⟩ arithConstLinkage arithConstBytes
          arithConstFullBeam sourceEntry := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  let abi := returnAbi (fun s : A64St => s.x 0)
  obtain ⟨out, e, address, pending, selected, emitted, good, _, first, last, simulation, covers, refines⟩ :=
    beam_opt_to_a64_refines decoded arithVerified e0 foldedOps 0#u32 0#usize 0#u32
      (fun _ _ read => foldedOp read ▸ (show FragA64 (.MovRI 0#u8 27#u64) by change A64Reg 0; unfold A64Reg; decide))
      foldedLabels (by change 20 < U32.max; scalar_tac) (by decide) abi foldedLayout foldedSelection nativeEntry rfl rfl
      (.inl ⟨rfl, rfl, rfl⟩) (fun _ _ zero one => selectionABI _ (a64Register zero one))
  have initial : A64FusedMatch address pending nativeEntry (a64Init address nativeEntry) :=
    (a64_fused_match_boundary first).mpr (a64Init_match address nativeEntry rfl)
  obtain ⟨lastCpu, matched, path, terminal⟩ := completesNative covers initial
  obtain ⟨cpu, executed, aligned⟩ := simulation.trace_preserved nativeRun _ initial
  have changed : a64Init address nativeEntry ≠ cpu := by
    intro same
    have result : cpu.x 0 = 27 := a64Register first last aligned (.inr rfl)
    rw [← same] at result
    exact (show (0 : BitVec 64) ≠ 27 by decide) result
  have result : lastCpu.x 0 = 27 := a64Register first last matched (.inr rfl)
  exact ⟨arithVerified.run, arithFoldAfterProg_ne_before, out, e, address, selected, lastCpu, emitted, good,
    nonemptyCode executed changed a64NoStep, path, .returned ⟨result, rfl⟩, result, terminal, refines⟩

end BeamcProofs.Sim.EndToEnd.OptimizerWitness
