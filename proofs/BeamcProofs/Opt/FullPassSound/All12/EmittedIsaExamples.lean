import BeamcProofs.Opt.FullPassSound.All12.EmittedIsa
import BeamcProofs.Sim.EndToEnd.ExampleOps

namespace BeamcProofs.Opt.FullPassSound.EmittedIsaExamples

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim (EventABI EventEdge EventFinal EventPath EventReductionRun EventState RedsBackend redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace exampleOps example_ops_get example_labels
  exampleMachine example_op_run a64Init a64Init_match x86Init x86Init_match)

/-- Concrete decoded `BeamModule` for module `m` exporting `f/1` with bytecode
`[label 1, return]`. -/
def identityBeamModule : beam.BeamModule :=
  { «name» := "m"
    atoms := alloc.vec.Vec.from ["m", "f"] (by scalar_tac)
    exports := alloc.vec.Vec.from [⟨1#u32, 1#u32, 1#u32⟩] (by scalar_tac)
    imports := alloc.vec.Vec.new _
    funs := alloc.vec.Vec.new _
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    lines := alloc.vec.Vec.new _
    type_chunk := alloc.vec.Vec.new _
    code := alloc.vec.Vec.from
      [⟨1#u16, alloc.vec.Vec.from [.Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩] (by scalar_tac)
    max_opcode := 19#u32
    label_count := 2#u32
    function_count := 1#u32
    locals := alloc.vec.Vec.new _
    strings := alloc.vec.Vec.new _
    line_files := alloc.vec.Vec.new _
    meta_chunk := alloc.vec.Vec.new _
    attr_chunk := alloc.vec.Vec.new _
    cinf_chunk := alloc.vec.Vec.new _
    on_load := none
    nifs := alloc.vec.Vec.new _
    code_format := 0#u32 }

/-- Concrete linkage with atom table `["m", "f", "erlang", "load_nif"]` and no BIFs. -/
def identityLinkage : Linkage :=
  { names := ["m", "f", "erlang", "load_nif"]
    builtin := fun _ _ _ => false }

/-- Concrete `FullBeam.Program` projected from `identityBeamModule`. -/
def identityFullBeam : FullBeam.Program :=
  { code := fun atom => if atom = 0 then #[.jump 1, .ret (.reg 0)] else #[]
    atomTable := ["m", "f", "erlang", "load_nif"]
    funs := fun _ _ => none
    exports := fun modAtom funAtom arity =>
      if modAtom = 0 ∧ funAtom = 1 ∧ arity = 1 then .function 0 else .undefined }

theorem identityBeamModule_representable :
    DecodedModuleRefines identityLinkage identityBeamModule identityFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  have hproj : projectModule identityLinkage identityBeamModule [] =
      some { code := fun atom => if atom = 0 then #[.jump 1, .ret (.reg 0)] else #[]
             atomTable := ["m", "f", "erlang", "load_nif"]
             funs := fun modAtom index => if modAtom = 0 then [].lookup index else none
             exports := fun modAtom funAtom arity =>
               if modAtom = 0 then
                 match #[((1, 1), 0)].findSome? (fun (key, pc) =>
                   if key = (funAtom, arity) then some pc else none) with
                 | some pc => .function pc
                 | none => if false then .builtin else .undefined
               else if false then .builtin else .undefined } := by
    rfl
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule identityLinkage identityBeamModule literals)) = ok (some identityFullBeam)
  simp only [bind_tc_eq, bind_ok, hproj]
  congr 2
  unfold identityFullBeam
  congr 1
  · funext m n a
    by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1 <;> simp [hm, hn, ha]
  · funext m i
    by_cases hm : m = 0 <;> simp [hm]

/-- Compiled reference `FullSsa.Program` for `identityBeamModule`. -/
def identityFullSsa : FullSsa.Program := compile identityFullBeam

theorem identityBeamBytes_decodeToFullSsa {bytes : Slice U8}
    (decoded : beam.decode_module bytes = ok (.Ok identityBeamModule)) :
    decodeToFullSsa identityLinkage bytes = ok (.Ok (some identityFullSsa)) :=
  Sim.BeamToSsa.decodeToFullSsa_of_byteProgram
    ⟨identityBeamModule, decoded, identityBeamModule_representable⟩

private noncomputable def ofStepEqualityProgramPass (apply : FullSsa.Program → FullSsa.Program)
    (same : ∀ {World} (runtime : Runtime World) (program : FullSsa.Program) (state : State World),
      FullSsa.step runtime (apply program) state = FullSsa.step runtime program state)
    (sameExports : ∀ program, (apply program).exports = program.exports)
    (sameFuns : ∀ program, (apply program).funs = program.funs)
    (sameAtoms : ∀ program, (apply program).atomTable = program.atomTable)
    (sameLocal : ∀ {World} (program : FullSsa.Program) (s : State World),
      ssaLocalPoint (apply program) s = ssaLocalPoint program s) :
    ProgramPass :=
  (CertifiedPass.ofStepEquality apply same).toProgramPass sameExports sameFuns sameAtoms
    (fun runtime program => by
      have hStep : ssaLocalStep runtime (apply program) = ssaLocalStep runtime program := by
        funext s
        simp only [ssaLocalStep, scopedStep, same runtime program s]
        cases FullSsa.step runtime program s with
        | next tr s' =>
          have hAct : ActivationLocal (ssaLocalPoint (apply program)) s s' ↔
              ActivationLocal (ssaLocalPoint program) s s' := by
            simp only [ActivationLocal, sameLocal]
          by_cases h : ActivationLocal (ssaLocalPoint program) s s'
          · simp [hAct.mpr h, h]
          · simp [mt hAct.mp h, h]
        | done _ _ => rfl
        | blocked => rfl
        | stuck => rfl
      change QuietRunRefines (ssaLocalStep runtime (apply program)) (ssaLocalStep runtime program)
      rw [hStep]
      exact QuietRunRefines.refl _)
    (fun _ _ _ _ h => h)

private noncomputable def foldProgramPass : ProgramPass :=
  ofStepEqualityProgramPass foldIntegers foldIntegers_step
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun program s => by
      simp only [ssaLocalPoint, foldIntegers, Array.getElem?_map]
      cases (program.blocks s.currentModule)[s.frame.point.pc]? with
      | none => rfl
      | some b => cases b <;> rfl)

private noncomputable def selfCopyProgramPass : ProgramPass :=
  ofStepEqualityProgramPass eliminateSelfCopies eliminateSelfCopies_step
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun program s => by
      simp only [ssaLocalPoint, eliminateSelfCopies, Array.getElem?_map]
      cases (program.blocks s.currentModule)[s.frame.point.pc]? with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Option.any_some]
        unfold eliminateSelfCopy
        split
        · split <;> rfl
        · rfl)

/-- Concrete 2-stage `ProductionPipeline` applying `foldProgramPass` and
`selfCopyProgramPass` in sequence to `identityFullSsa`. -/
theorem identityPipeline :
    ProductionPipeline (fun _ => True) identityFullSsa
      (selfCopyProgramPass.apply (foldProgramPass.apply identityFullSsa)) :=
  .cons (.ofProgramPass (fun _ => True) foldProgramPass identityFullSsa)
    (.cons (.ofProgramPass (fun _ => True) selfCopyProgramPass _)
      (.nil _))

/-- Target `FullSsa.Program` after `identityPipeline`. -/
noncomputable def identityTarget : FullSsa.Program :=
  selfCopyProgramPass.apply (foldProgramPass.apply identityFullSsa)

/-- Concrete `Runtime Unit` linked to `["m", "f", "erlang", "load_nif"]`. -/
def identityRuntime : Runtime Unit :=
  { atoms := { erlang := 2, loadNif := 3 }
    tryClauseAtom := 0
    exceptionExitAtom := 0
    infinityAtom := 0
    timeoutValueAtom := 0
    allAtom := 0
    sliceReds := 4000
    markerSlots := 8
    invokeBif := fun w _ => (.returned (.int 0), w)
    send := fun w _ _ _ => (.returned (.int 0), w)
    wait := fun w _ _ => (.timedOut, w) }

/-- Concrete process with reduction budget 4000. -/
def identityProcess : Process Unit :=
  { pid := ⟨0, 0, 0, 0⟩
    reds := 4000
    heap := {}
    mailbox := {}
    world := () }

/-- Concrete exported call `m:f(42)`. -/
def identityCall : ExportedCall :=
  { modAtom := 0, funAtom := 1, args := [.int 42] }

private theorem star_to_eventPath {I : Mach.LTS} {abi : EventABI I.St Unit}
    {reds : RedsBackend I.St} {s t : I.St}
    (h : Mach.Star I s [] t) :
    EventPath (EventEdge I abi identityRuntime reds (fun _ => none)) ⟨s, ()⟩ [] ⟨t, ()⟩ := by
  have go : ∀ {a b : I.St} {tr : List Mach.Obs}, Mach.Star I a tr b → tr = [] →
      EventPath (EventEdge I abi identityRuntime reds (fun _ => none)) ⟨a, ()⟩ [] ⟨b, ()⟩ := by
    intro a b tr hrun
    induction hrun with
    | refl => intro _; exact .refl _
    | @step x y z ev rest hstep _ ih =>
      intro htr
      cases ev with
      | some _ => simp at htr
      | none =>
        have hedge : EventEdge I abi identityRuntime reds (fun _ => none) ⟨x, ()⟩ [] ⟨y, ()⟩ :=
          EventEdge.instruction rfl hstep
        simpa only [List.nil_append] using EventPath.step hedge (ih htr)
  exact go h rfl

private theorem identityFullSsa_step0 :
    FullSsa.step identityRuntime identityFullSsa
      (State.initial ⟨0, 0⟩ identityProcess [.int 42]) =
    .next [] (State.initial ⟨0, 1⟩ identityProcess [.int 42]) := by
  have hblk : (identityFullSsa.blocks 0)[0]? = some (.control (.branch 1)) := by
    simp only [identityFullSsa, compile, identityFullBeam, ↓reduceIte, Array.getElem?_map]
    rfl
  change (match (identityFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some block => FullSsa.exec identityRuntime identityFullSsa
        (State.initial ⟨0, 0⟩ identityProcess [.int 42]) block) = _
  rw [hblk]
  rfl

private theorem identityFullSsa_step1 :
    FullSsa.step identityRuntime identityFullSsa
      (State.initial ⟨0, 1⟩ identityProcess [.int 42]) =
    .done [.evReturn (.int 42)] (.returned (.int 42)) := by
  have hblk : (identityFullSsa.blocks 0)[1]? = some (.control (.ret (.param 1))) := by
    simp only [identityFullSsa, compile, identityFullBeam, ↓reduceIte, Array.getElem?_map]
    rfl
  change (match (identityFullSsa.blocks 0)[1]? with
    | none => TracedStep.stuck
    | some block => FullSsa.exec identityRuntime identityFullSsa
        (State.initial ⟨0, 1⟩ identityProcess [.int 42]) block) = _
  rw [hblk]
  rfl

private theorem identityTarget_step0 :
    FullSsa.step identityRuntime identityTarget
      (State.initial ⟨0, 0⟩ identityProcess [.int 42]) =
    .next [] (State.initial ⟨0, 1⟩ identityProcess [.int 42]) := by
  change FullSsa.step identityRuntime
    (eliminateSelfCopies (foldIntegers identityFullSsa)) _ = _
  rw [eliminateSelfCopies_step, foldIntegers_step]
  exact identityFullSsa_step0

private theorem identityTarget_step1 :
    FullSsa.step identityRuntime identityTarget
      (State.initial ⟨0, 1⟩ identityProcess [.int 42]) =
    .done [.evReturn (.int 42)] (.returned (.int 42)) := by
  change FullSsa.step identityRuntime
    (eliminateSelfCopies (foldIntegers identityFullSsa)) _ = _
  rw [eliminateSelfCopies_step, foldIntegers_step]
  exact identityFullSsa_step1

private def mkSingleReturnAbi {S : Type} (done : S → Prop) : EventABI S Unit :=
  { definingModule := fun _ => 0
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun _ _ => False
    returnAt := fun s v => done s ∧ v = .int 42
    otherEvent := fun _ _ _ _ _ => False }

private noncomputable def mkTwoStepSelection {I : Mach.LTS} {reds : RedsBackend I.St}
    {done : I.St → Prop} {s₀ s₁ : I.St}
    (hne : s₀ ≠ s₁)
    (hpath : Mach.Star I s₀ [] s₁) (hdone : done s₁)
    (layout : Sim.SsaToMach.FullTrace.Placement) :
    TraceSelection I (mkSingleReturnAbi done) identityRuntime reds (fun _ => none)
      (Sim.SsaToMach.FullTrace.step identityRuntime identityTarget layout) where
  represents src cpu :=
    (src = State.initial ⟨0, 0⟩ identityProcess [.int 42] ∧ cpu = ⟨s₀, ()⟩) ∨
    (src = State.initial ⟨0, 1⟩ identityProcess [.int 42] ∧ cpu = ⟨s₁, ()⟩)
  group a tr b := a = ⟨s₀, ()⟩ ∧ tr = [] ∧ b = ⟨s₁, ()⟩
  stops a tr final := a = ⟨s₁, ()⟩ ∧ tr = [.evReturn (.int 42)] ∧ final = .returned (.int 42)
  groupPath := by
    rintro a tr b ⟨rfl, rfl, rfl⟩
    exact star_to_eventPath hpath
  stopPath := by
    rintro a tr final ⟨rfl, rfl, rfl⟩
    exact ⟨⟨s₁, ()⟩, [], [.evReturn (.int 42)], .refl _,
      EventFinal.returned ⟨hdone, rfl⟩, rfl⟩
  step := by
    rintro src a tr b hrep ⟨rfl, rfl, rfl⟩
    rcases hrep with ⟨rfl, _⟩ | ⟨rfl, hEq⟩
    · refine ⟨State.initial ⟨0, 1⟩ identityProcess [.int 42], [], ?_, Or.inr ⟨rfl, rfl⟩, rfl⟩
      rw [Sim.SsaToMach.FullTrace.step_correct]
      exact identityTarget_step0
    · exact (hne (congrArg EventState.cpu hEq)).elim
  finish := by
    rintro src a tr final hrep ⟨rfl, rfl, rfl⟩
    rcases hrep with ⟨rfl, hEq⟩ | ⟨rfl, _⟩
    · exact (hne (congrArg EventState.cpu hEq).symm).elim
    · refine ⟨[.evReturn (.int 42)], ?_, rfl⟩
      rw [Sim.SsaToMach.FullTrace.step_correct]
      exact identityTarget_step1

private theorem identityTarget_entry :
    identityCall.entry identityTarget = some ⟨0, 0⟩ := by
  change identityCall.entry (eliminateSelfCopies (foldIntegers identityFullSsa)) = _
  rfl

private theorem identityTarget_linked :
    identityTarget.RuntimeLinked identityRuntime := by
  change (eliminateSelfCopies (foldIntegers identityFullSsa)).RuntimeLinked identityRuntime
  exact Or.inr ⟨rfl, rfl⟩

private theorem identityTarget_validCall :
    identityCall.ValidFor identityTarget := by
  change identityCall.ValidFor (eliminateSelfCopies (foldIntegers identityFullSsa))
  intro v hv
  simp only [identityCall, List.mem_singleton] at hv
  subst hv
  exact .int 42

private def trivialPlacement : Sim.SsaToMach.FullTrace.Placement where
  place _ n := .gpr n
  slot _ l := match l with | .gpr n => some n | _ => none
  recover _ _ := rfl

private def zeroCosts : Nat → Option Nat := fun _ => none

/-- Concrete, non-vacuous AArch64 end-to-end witness:
for any `.beam` bytes decoding to `identityBeamModule`, the 2-stage
`ProductionPipeline` (`foldProgramPass` → `selfCopyProgramPass`) and the real
extracted `encode.aarch64.emit_ops` (`A64Emitter.emit_ops`) emit AArch64 machine
code bytes executing `x0 := 42` that refine `byteTraces` / `byteInfinite` with
the AArch64 `x27` preemption bound. -/
theorem example_beam_bytes_pipeline_to_a64 {bytes : Slice U8}
    (decoded : beam.decode_module bytes = ok (.Ok identityBeamModule)) :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := mkSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 42)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi identityRuntime (a64RedsBackend e.buf.val)
          zeroCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] identityTarget) trivialPlacement))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 exampleOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending exampleOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS exampleOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage bytes original ∧
      identityCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage bytes identityRuntime
          (State.initial sourceEntry identityProcess identityCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage bytes identityRuntime
            (State.initial sourceEntry identityProcess identityCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] identityTarget)))) ∧
      (∀ R, (∀ pc cost, zeroCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine zeroCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) zeroCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragA64 op := by
    intro i op h
    rw [example_ops_get h]
    change Sim.A64Reg 0
    unfold Sim.A64Reg
    decide
  exact beam_bytes_after_production_pipeline_to_a64 identityPipeline [] identityLinkage
    bytes identityRuntime trivial identityBeamModule decoded
    ⟨identityFullBeam, identityBeamModule_representable⟩ (identityBeamBytes_decodeToFullSsa decoded)
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 20 < U32.max; scalar_tac) (by decide)
    (mkSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 42)) zeroCosts trivialPlacement
    identityCall identityProcess identityTarget_linked identityTarget_validCall identityTarget_entry
    (fun e addr pending hzero hfirst hlast hsim => by
      let i0 := a64Init (fun _ => 0) exampleMachine
      have hi : Sim.A64FusedMatch addr pending exampleMachine i0 :=
        (Sim.a64_fused_match_boundary hfirst).mpr
          ⟨hzero.symm, (a64Init_match (fun _ => 0) exampleMachine rfl).2⟩
      obtain ⟨t, ht, hreg⟩ := hsim.trace_preserved example_op_run i0 hi
      have hout : Sim.A64Match addr (exampleMachine.set 0 42).adv t :=
        (Sim.a64_fused_match_boundary hlast).mp hreg
      have hv : t.x 0 = 42 := hout.2.regs 0 (by unfold Sim.A64Reg; decide)
      have hne : i0 ≠ t := by
        intro heq
        have h0 : i0.x 0 = 0 := rfl
        rw [heq, hv] at h0
        exact (by decide : (42 : BitVec 64) ≠ 0) h0
      exact ⟨mkTwoStepSelection hne ht hv trivialPlacement, ⟨i0, ()⟩, Or.inl ⟨rfl, rfl⟩⟩)

/-- Concrete, non-vacuous x86-64 end-to-end witness:
for any `.beam` bytes decoding to `identityBeamModule`, the 2-stage
`ProductionPipeline` (`foldProgramPass` → `selfCopyProgramPass`) and the real
extracted `encode.x86_64.emit_ops` (`X86Emitter.emit_ops`) emit x86-64 machine
code bytes executing `rax := 42` that refine `byteTraces` / `byteInfinite` with
the x86-64 `r14` preemption bound. -/
theorem example_beam_bytes_pipeline_to_x86 {bytes : Slice U8}
    (decoded : beam.decode_module bytes = ok (.Ok identityBeamModule)) :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := mkSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 42)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi identityRuntime (x86RedsBackend e.buf.val)
          zeroCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] identityTarget) trivialPlacement))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 exampleOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS exampleOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage bytes original ∧
      identityCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage bytes identityRuntime
          (State.initial sourceEntry identityProcess identityCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage bytes identityRuntime
            (State.initial sourceEntry identityProcess identityCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] identityTarget)))) ∧
      (∀ R, (∀ pc cost, zeroCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine zeroCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) zeroCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragX86 op := by
    intro i op h
    rw [example_ops_get h]
    change (0 : Nat) < 16
    decide
  exact beam_bytes_after_production_pipeline_to_x86 identityPipeline [] identityLinkage
    bytes identityRuntime trivial identityBeamModule decoded
    ⟨identityFullBeam, identityBeamModule_representable⟩ (identityBeamBytes_decodeToFullSsa decoded)
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 10 < U32.max; scalar_tac) (by decide)
    (mkSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 42)) zeroCosts trivialPlacement
    identityCall identityProcess identityTarget_linked identityTarget_validCall identityTarget_entry
    (fun e addr hzero hsim => by
      let i0 := x86Init (fun _ => 0) exampleMachine
      have hi : Sim.X86Match addr exampleMachine i0 :=
        ⟨hzero.symm, (x86Init_match (fun _ => 0) exampleMachine rfl).2⟩
      obtain ⟨t, ht, hreg⟩ := hsim.trace_preserved example_op_run i0 hi
      have hv : t.r 0 = 42 := hreg.2.regs 0 (by decide)
      have hne : i0 ≠ t := by
        intro heq
        have h0 : i0.r 0 = 0 := rfl
        rw [heq, hv] at h0
        exact (by decide : (42 : BitVec 64) ≠ 0) h0
      exact ⟨mkTwoStepSelection hne ht hv trivialPlacement, ⟨i0, ()⟩, Or.inl ⟨rfl, rfl⟩⟩)

end BeamcProofs.Opt.FullPassSound.EmittedIsaExamples
