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

section ExtractedEscapeDirectWitnesses

open BeamcCore.Opt

/-- Concrete `ssa.SsaFunction` for `m:f/1` with 2 blocks (`Jump 1 []`, `Return [0]`). -/
def identityCoreFn : ssa.SsaFunction :=
  { id := 0#u32
    mod_atom := 0#u32
    fun_atom := 1#u32
    arity := 1#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Jump 1#u32 (alloc.vec.Vec.new _) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term] (by scalar_tac) }

/-- Concrete `ssa.SsaProgram` containing `identityCoreFn` and atom table
`["m", "f", "erlang", "load_nif"]`. -/
def identityCoreSsa : ssa.SsaProgram :=
  { atom_table := alloc.vec.Vec.from ["m", "f", "erlang", "load_nif"] (by scalar_tac)
    functions := alloc.vec.Vec.from [identityCoreFn] (by scalar_tac)
    exports := alloc.vec.Vec.from [(0#u32, 1#u32, 1#u32, 0#u32)] (by scalar_tac)
    literals := alloc.vec.Vec.new _
    on_load := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _ }

/-- Empty `opt.facts.Facts` for executing `opt.escape.apply`. -/
def emptyFacts : opt.facts.Facts :=
  { vals := alloc.vec.Vec.new _
    rets := alloc.vec.Vec.new _
    exec := alloc.vec.Vec.new _
    accepted := { words := alloc.vec.Vec.new _ } }

/-- Zero `EscapeStats` returned by `opt.escape.apply` on `identityCoreSsa`. -/
def zeroEscapeStats : opt.escape.EscapeStats :=
  { stack_alloc := 0#u32, move_on_send := 0#u32, inplace_reuse_verified := 0#u32, rejected := 0#u32 }

section EscapeEval

attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok
attribute [local cbv_opaque] Aeneas.Std.loop Aeneas.Std.bind Aeneas.Std.Result.ok Aeneas.Std.Result.fail

open Lean Meta Sym.Simp in
cbv_simproc ↓ resolveEscapePlatformBits (System.Platform.numBits) := fun e => do
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then
      for width in [32, 64] do
        let value := mkNatLit width
        if ← isDefEq decl.type (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) e value) then
          return .step value decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits

@[local cbv_eval] private theorem escapeUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem escapeU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem escapeScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem escapeScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem escapeIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem escapeIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]

set_option maxHeartbeats 16000000 in
/-- Real Aeneas-extracted `BeamcCore.Opt.opt.escape.apply` actually executes in
Lean on `identityCoreSsa` and returns `ok (zeroEscapeStats, identityCoreSsa)`. -/
theorem identityEscapeApply_run :
    opt.escape.apply identityCoreSsa emptyFacts
      (Slice.from [] (by scalar_tac)) (Slice.from [] (by scalar_tac)) =
    ok (zeroEscapeStats, identityCoreSsa) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end EscapeEval

/-- `FullSsa.Program` lowered from `identityCoreSsa` via `CoreToFullSsa.program`. -/
def coreFullSsa : FullSsa.Program :=
  (Opt.Extracted.CoreToFullSsa.program identityCoreSsa (fun _ _ _ => .undefined)).get (by rfl)

theorem identityCoreSsa_lower :
    Opt.Extracted.CoreToFullSsa.program identityCoreSsa (fun _ _ _ => .undefined) =
      some coreFullSsa :=
  (Option.some_get _).symm

private theorem coreFullSsa_blocks_ne {m : Nat} (hm : m ≠ 0) :
    coreFullSsa.blocks m = #[] := by
  have h : coreFullSsa.blocks m = ([(0, coreFullSsa.blocks 0)].lookup m).getD #[] := rfl
  have hbeq : (m == 0) = false := beq_eq_false_iff_ne.mpr hm
  rw [h]
  simp [List.lookup, hbeq]

private theorem coreFullSsa_exports_eq :
    coreFullSsa.exports = identityFullSsa.exports := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    have h1 : coreFullSsa.exports m n a = Export.undefined := by
      change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
        if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
        | some id => _
        | none => Export.undefined) = Export.undefined
      simp [hm, hn, ha]
    have h2 : identityFullSsa.exports m n a = .undefined := by
      simp [identityFullSsa, compile, identityFullBeam, hm, hn, ha]
    rw [h1, h2]

private theorem coreFullSsa_funs_eq :
    coreFullSsa.funs = identityFullSsa.funs := by
  funext m i
  have h1 : coreFullSsa.funs m i = none := by
    cases i with
    | zero =>
      by_cases hm : m = 0
      · subst hm; rfl
      · change (do
          let f ← [identityCoreFn][0]?
          if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
        simp [identityCoreFn, hm]
    | succ k => rfl
  rw [h1]; rfl

private theorem coreFullSsa_step_eq {World : Type} (runtime : Runtime World) (s : State World) :
    FullSsa.step runtime coreFullSsa s = FullSsa.step runtime identityFullSsa s := by
  unfold FullSsa.step
  by_cases hm : s.currentModule = 0
  · rw [hm]
    have hCore0 : (coreFullSsa.blocks 0)[0]? =
        some (.control (.condBr (.constant (.bool true)) ⟨1, []⟩ ⟨1, []⟩)) := rfl
    have hCore1 : (coreFullSsa.blocks 0)[1]? = some (.control (.retMany [.param 1])) := rfl
    have hId0 : (identityFullSsa.blocks 0)[0]? = some (.control (.branch 1)) := by
      simp only [identityFullSsa, compile, identityFullBeam, ↓reduceIte, Array.getElem?_map]; rfl
    have hId1 : (identityFullSsa.blocks 0)[1]? = some (.control (.ret (.param 1))) := by
      simp only [identityFullSsa, compile, identityFullBeam, ↓reduceIte, Array.getElem?_map]; rfl
    match hpc : s.frame.point.pc with
    | 0 =>
      rw [hCore0, hId0]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, State.withRegs]
    | 1 =>
      rw [hCore1, hId1]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValue]
      cases s.frame.regs 0 <;> rfl
    | n + 2 =>
      have hc : (coreFullSsa.blocks 0)[n + 2]? = none := by
        have hlen : (coreFullSsa.blocks 0).size = 2 := rfl
        exact Array.getElem?_eq_none (by omega)
      have hi : (identityFullSsa.blocks 0)[n + 2]? = none := by
        simp [identityFullSsa, compile, identityFullBeam]
      rw [hc, hi]
  · rw [coreFullSsa_blocks_ne hm]
    have hi : identityFullSsa.blocks s.currentModule = #[] := by
      simp [identityFullSsa, compile, identityFullBeam, hm]
    rw [hi]
    simp

private theorem coreFullSsa_localPoint_eq {World : Type} (s : State World) :
    ssaLocalPoint coreFullSsa s = ssaLocalPoint identityFullSsa s := by
  unfold ssaLocalPoint
  by_cases hm : s.currentModule = 0
  · rw [hm]
    match s.frame.point.pc with
    | 0 =>
      have hCore0 : (coreFullSsa.blocks 0)[0]? =
          some (.control (.condBr (.constant (.bool true)) ⟨1, []⟩ ⟨1, []⟩)) := rfl
      have hId0 : (identityFullSsa.blocks 0)[0]? = some (.control (.branch 1)) := by
        simp only [identityFullSsa, compile, identityFullBeam, ↓reduceIte, Array.getElem?_map]; rfl
      rw [hCore0, hId0]; rfl
    | 1 =>
      have hCore1 : (coreFullSsa.blocks 0)[1]? = some (.control (.retMany [.param 1])) := rfl
      have hId1 : (identityFullSsa.blocks 0)[1]? = some (.control (.ret (.param 1))) := by
        simp only [identityFullSsa, compile, identityFullBeam, ↓reduceIte, Array.getElem?_map]; rfl
      rw [hCore1, hId1]; rfl
    | n + 2 =>
      have hc : (coreFullSsa.blocks 0)[n + 2]? = none := by
        have hlen : (coreFullSsa.blocks 0).size = 2 := rfl
        exact Array.getElem?_eq_none (by omega)
      have hi : (identityFullSsa.blocks 0)[n + 2]? = none := by
        simp [identityFullSsa, compile, identityFullBeam]
      rw [hc, hi]
  · rw [coreFullSsa_blocks_ne hm]
    have hi : identityFullSsa.blocks s.currentModule = #[] := by
      simp [identityFullSsa, compile, identityFullBeam, hm]
    rw [hi]

/-- Stage bridging `identityFullSsa = compile identityFullBeam` to
`coreFullSsa = CoreToFullSsa.program identityCoreSsa` by exact step equality. -/
theorem bridgeToCoreStage :
    ProductionOptStage (fun _ => True) identityFullSsa coreFullSsa := by
  refine ⟨fun runtime _ => {
    exports := fun call => by simp only [ExportedCall.entry, coreFullSsa_exports_eq]
    signatures := congrArg funSignatures coreFullSsa_funs_eq
    atoms := rfl
    finite := fun _ call process {t s} _ ht hs => by
      simp only [ExportedCall.entry, coreFullSsa_exports_eq] at ht
      have hsame : t = s := Option.some.inj (ht.symm.trans hs)
      subst hsame
      have hstep : FullSsa.step runtime coreFullSsa = FullSsa.step runtime identityFullSsa :=
        funext (coreFullSsa_step_eq runtime)
      have hexec : executionTraces runtime coreFullSsa (State.initial t process call.args) =
          executionTraces runtime identityFullSsa (State.initial t process call.args) := by
        funext tr
        simp only [executionTraces, hstep]
      rw [hexec]
      exact TraceRefines.refl _
    infinite := fun _ call process {t s} _ ht hs => by
      simp only [ExportedCall.entry, coreFullSsa_exports_eq] at ht
      have hsame : t = s := Option.some.inj (ht.symm.trans hs)
      subst hsame
      have hstep : FullSsa.step runtime coreFullSsa = FullSsa.step runtime identityFullSsa :=
        funext (coreFullSsa_step_eq runtime)
      rw [hstep]
      exact InfiniteTraceRefines.refl _ _
    preemption := fun _ cert => by
      have hlocal : reachableLocalStep runtime coreFullSsa = reachableLocalStep runtime identityFullSsa := by
        have hstep : FullSsa.step runtime coreFullSsa = FullSsa.step runtime identityFullSsa :=
          funext (coreFullSsa_step_eq runtime)
        have hssa : ssaLocalStep runtime coreFullSsa = ssaLocalStep runtime identityFullSsa := by
          funext s
          simp only [ssaLocalStep, scopedStep, coreFullSsa_step_eq runtime s]
          cases FullSsa.step runtime identityFullSsa s with
          | next tr s' =>
            have hAct : ActivationLocal (ssaLocalPoint coreFullSsa) s s' ↔
                ActivationLocal (ssaLocalPoint identityFullSsa) s s' := by
              simp only [ActivationLocal, coreFullSsa_localPoint_eq]
            by_cases h : ActivationLocal (ssaLocalPoint identityFullSsa) s s'
            · simp [hAct.mpr h, h]
            · simp [mt hAct.mp h, h]
          | done _ _ => rfl
          | blocked => rfl
          | stuck => rfl
        have hreach : ProgramReachable runtime coreFullSsa = ProgramReachable runtime identityFullSsa := by
          funext s
          apply propext
          constructor
          · intro h
            induction h with
            | entry call proc pt valid hentry =>
              exact .entry call proc pt
                (by simpa only [ExportedCall.ValidFor, coreFullSsa_funs_eq] using valid)
                (by simpa only [ExportedCall.entry, coreFullSsa_exports_eq] using hentry)
            | next _ hst ih => exact .next ih (by rwa [← hstep])
            | blocked _ hst ih => exact .blocked ih (by rwa [← hstep])
          · intro h
            induction h with
            | entry call proc pt valid hentry =>
              exact .entry call proc pt
                (by simpa only [ExportedCall.ValidFor, coreFullSsa_funs_eq] using valid)
                (by simpa only [ExportedCall.entry, coreFullSsa_exports_eq] using hentry)
            | next _ hst ih => exact .next ih (by rwa [hstep])
            | blocked _ hst ih => exact .blocked ih (by rwa [hstep])
        funext s
        simp only [reachableLocalStep, hssa, hreach]
      rw [hlocal]
      exact ⟨cert⟩ }⟩

/-- Real 4-stage `ProductionPipeline` executing the actual Aeneas-extracted
Rust pass `BeamcCore.Opt.opt.escape.apply` (`ProductionOptStage.ofEscapeApply`)
followed by `foldProgramPass` and `selfCopyProgramPass`. -/
theorem extractedEscapePipeline :
    ProductionPipeline (fun _ => True) identityFullSsa
      (selfCopyProgramPass.apply (foldProgramPass.apply coreFullSsa)) :=
  .cons bridgeToCoreStage
    (.cons (.ofEscapeApply (fun _ => True) identityEscapeApply_run
        identityCoreSsa_lower identityCoreSsa_lower)
      (.cons (.ofProgramPass (fun _ => True) foldProgramPass coreFullSsa)
        (.cons (.ofProgramPass (fun _ => True) selfCopyProgramPass _)
          (.nil _))))

/-- Target `FullSsa.Program` after `extractedEscapePipeline`. -/
noncomputable def extractedEscapeTarget : FullSsa.Program :=
  selfCopyProgramPass.apply (foldProgramPass.apply coreFullSsa)

private theorem extractedEscapeTarget_step0 :
    FullSsa.step identityRuntime extractedEscapeTarget
      (State.initial ⟨0, 0⟩ identityProcess [.int 42]) =
    .next [] (State.initial ⟨0, 1⟩ identityProcess [.int 42]) := by
  change FullSsa.step identityRuntime
    (eliminateSelfCopies (foldIntegers coreFullSsa)) _ = _
  rw [eliminateSelfCopies_step, foldIntegers_step, coreFullSsa_step_eq]
  exact identityFullSsa_step0

private theorem extractedEscapeTarget_step1 :
    FullSsa.step identityRuntime extractedEscapeTarget
      (State.initial ⟨0, 1⟩ identityProcess [.int 42]) =
    .done [.evReturn (.int 42)] (.returned (.int 42)) := by
  change FullSsa.step identityRuntime
    (eliminateSelfCopies (foldIntegers coreFullSsa)) _ = _
  rw [eliminateSelfCopies_step, foldIntegers_step, coreFullSsa_step_eq]
  exact identityFullSsa_step1

private theorem extractedEscapeTarget_entry :
    identityCall.entry extractedEscapeTarget = some ⟨0, 0⟩ := by
  change identityCall.entry (eliminateSelfCopies (foldIntegers coreFullSsa)) = _
  rfl

private theorem extractedEscapeTarget_linked :
    extractedEscapeTarget.RuntimeLinked identityRuntime := by
  change (eliminateSelfCopies (foldIntegers coreFullSsa)).RuntimeLinked identityRuntime
  exact Or.inr ⟨rfl, rfl⟩

private theorem extractedEscapeTarget_validCall :
    identityCall.ValidFor extractedEscapeTarget := by
  change identityCall.ValidFor (eliminateSelfCopies (foldIntegers coreFullSsa))
  intro v hv
  simp only [identityCall, List.mem_singleton] at hv
  subst hv
  exact .int 42

/-- Single ISA-independent `MachOpSelection` shared by BOTH AArch64 and x86-64
direct emitted-ISA witnesses (zero architecture-specific code). -/
private noncomputable def identityMachOpSelection :
    MachOpSelection exampleOps.val identityRuntime
      (Sim.SsaToMach.FullTrace.step identityRuntime
        (optimizePrograms [] extractedEscapeTarget) trivialPlacement) where
  represents src mw :=
    (src = State.initial ⟨0, 0⟩ identityProcess [.int 42] ∧ mw.1.pc = 0 ∧ mw.1.regs 0 = 0 ∧ mw.2 = ()) ∨
    (src = State.initial ⟨0, 1⟩ identityProcess [.int 42] ∧ mw.1.pc = 1 ∧ mw.1.regs 0 = 42 ∧ mw.2 = ())
  group a tr b :=
    a.1 = exampleMachine ∧ a.2 = () ∧ tr = [] ∧
    b.1 = (exampleMachine.set 0 42).adv ∧ b.2 = ()
  stops a tr final :=
    a.1.pc = 1 ∧ a.1.regs 0 = 42 ∧ a.2 = () ∧ tr = [.evReturn (.int 42)] ∧ final = .returned (.int 42)
  groupPath := by
    rintro a tr b ⟨ha1, ha2, rfl, hb1, hb2⟩
    refine ⟨rfl, ha2.trans hb2.symm, ?_⟩
    rw [ha1, hb1]
    exact example_op_run
  stopFinal := by
    rintro a tr final ⟨_, _, _, rfl, rfl⟩
    exact Or.inl ⟨.int 42, rfl, rfl⟩
  step := by
    rintro src a tr b hrep ⟨ha1, _, rfl, hb1, hb2⟩
    rcases hrep with ⟨rfl, _, _, _⟩ | ⟨rfl, _, h42, _⟩
    · refine ⟨State.initial ⟨0, 1⟩ identityProcess [.int 42], [], ?_,
        Or.inr ⟨rfl, by rw [hb1]; rfl, by rw [hb1]; rfl, hb2⟩, rfl⟩
      rw [Sim.SsaToMach.FullTrace.step_correct]
      exact extractedEscapeTarget_step0
    · rw [ha1] at h42
      exact ((by decide : (0 : BitVec 64) ≠ 42) h42).elim
  finish := by
    rintro src a tr final hrep ⟨_, h42, _, rfl, rfl⟩
    rcases hrep with ⟨rfl, _, h0, _⟩ | ⟨rfl, _, _, _⟩
    · rw [h0] at h42
      exact ((by decide : (0 : BitVec 64) ≠ 42) h42).elim
    · refine ⟨[.evReturn (.int 42)], ?_, rfl⟩
      rw [Sim.SsaToMach.FullTrace.step_correct]
      exact extractedEscapeTarget_step1

/-- Concrete AArch64 end-to-end witness executing the REAL Aeneas-extracted
Rust pass `BeamcCore.Opt.opt.escape.apply` via `ProductionOptStage.ofEscapeApply`
and composing directly with `encode.aarch64.emit_ops` via
`beam_bytes_after_production_pipeline_to_a64_direct` (no `selectedOf` callback). -/
theorem example_extracted_escape_pipeline_to_a64 {bytes : Slice U8}
    (decoded : beam.decode_module bytes = ok (.Ok identityBeamModule)) :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := mkSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 42)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi identityRuntime (a64RedsBackend e.buf.val)
          zeroCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] extractedEscapeTarget) trivialPlacement))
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
          (optimizePrograms [] extractedEscapeTarget)))) ∧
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
  exact beam_bytes_after_production_pipeline_to_a64_direct extractedEscapePipeline [] identityLinkage
    bytes identityRuntime trivial identityBeamModule decoded
    ⟨identityFullBeam, identityBeamModule_representable⟩ (identityBeamBytes_decodeToFullSsa decoded)
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 20 < U32.max; scalar_tac) (by decide)
    (mkSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 42)) trivialPlacement
    identityCall identityProcess extractedEscapeTarget_linked extractedEscapeTarget_validCall
    extractedEscapeTarget_entry identityMachOpSelection exampleMachine rfl rfl
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr pending m₀ m₁ _ cpu tr w₁ _ hfirst hlast hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, hw1, _, _, _⟩ := hgrp
      change m₁ = exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      have h1 := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hfirst)).mp hm₁).2.regs 0 (by unfold Sim.A64Reg; decide)
      rcases hrep with ⟨rfl, hpc0, h0, hw⟩ | ⟨rfl, hpc0, h42, hw⟩
      · have h0' := ((Sim.a64_fused_match_boundary (hpc0 ▸ hfirst)).mp hm₀).2.regs 0 (by unfold Sim.A64Reg; decide)
        exact Or.inl ⟨rfl, hm1Pc, by rw [← h1, h0', h0], hw⟩
      · have h0' := ((Sim.a64_fused_match_boundary (hpc0 ▸ hlast)).mp hm₀).2.regs 0 (by unfold Sim.A64Reg; decide)
        have hEq : (0 : BitVec 64) = 42 := by
          have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
          rw [← hm1r, ← h1, h0', h42]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim)
    (fun addr pending m₀ m₁ cpu tr fin w hfirst hlast hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      have h1 := ((Sim.a64_fused_match_boundary (hm1Pc ▸ hlast)).mp hm₁).2.regs 0 (by unfold Sim.A64Reg; decide)
      rcases hrep with ⟨rfl, hpc0, h0, _⟩ | ⟨rfl, hpc0, h42, _⟩
      · have h0' := ((Sim.a64_fused_match_boundary (hpc0 ▸ hfirst)).mp hm₀).2.regs 0 (by unfold Sim.A64Reg; decide)
        have hEq : (0 : BitVec 64) = 42 := by rw [← h0, ← h0', h1, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr pending m cpu w v hlast hm hstop => by
      obtain ⟨hpc, h42, _, hv, _⟩ := hstop
      have hvEq : v = .int 42 := by injection hv with h1; injection h1
      subst hvEq
      have hr := ((Sim.a64_fused_match_boundary (hpc ▸ hlast)).mp hm).2.regs 0 (by unfold Sim.A64Reg; decide)
      exact ⟨by change cpu.x 0 = 42; rw [hr, h42], rfl⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by
      obtain ⟨_, _, _, htr, _⟩ := hstop
      cases htr)

/-- Concrete x86-64 end-to-end witness executing the REAL Aeneas-extracted
Rust pass `BeamcCore.Opt.opt.escape.apply` via `ProductionOptStage.ofEscapeApply`
and composing directly with `encode.x86_64.emit_ops` via
`beam_bytes_after_production_pipeline_to_x86_direct` (no `selectedOf` callback). -/
theorem example_extracted_escape_pipeline_to_x86 {bytes : Slice U8}
    (decoded : beam.decode_module bytes = ok (.Ok identityBeamModule)) :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := mkSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 42)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi identityRuntime (x86RedsBackend e.buf.val)
          zeroCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] extractedEscapeTarget) trivialPlacement))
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
          (optimizePrograms [] extractedEscapeTarget)))) ∧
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
  exact beam_bytes_after_production_pipeline_to_x86_direct extractedEscapePipeline [] identityLinkage
    bytes identityRuntime trivial identityBeamModule decoded
    ⟨identityFullBeam, identityBeamModule_representable⟩ (identityBeamBytes_decodeToFullSsa decoded)
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 10 < U32.max; scalar_tac) (by decide)
    (mkSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 42)) trivialPlacement
    identityCall identityProcess extractedEscapeTarget_linked extractedEscapeTarget_validCall
    extractedEscapeTarget_entry identityMachOpSelection exampleMachine rfl
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr m₀ m₁ _ cpu tr w₁ _ hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      have hreg : m₀.regs 0 = m₁.regs 0 := by
        rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
      rcases hrep with ⟨rfl, _, h0, hw⟩ | ⟨rfl, _, h42, _⟩
      · exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 42 := by rw [← hm1r, ← hreg, h42]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim)
    (fun addr m₀ m₁ cpu tr fin w hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      have hreg : m₀.regs 0 = m₁.regs 0 := by
        rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
      rcases hrep with ⟨rfl, _, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hEq : (0 : BitVec 64) = 42 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr m cpu w v hm hstop => by
      obtain ⟨_, h42, _, hv, _⟩ := hstop
      have hvEq : v = .int 42 := by injection hv with h1; injection h1
      subst hvEq
      exact ⟨by change cpu.r 0 = 42; rw [hm.2.regs 0 (by decide), h42], rfl⟩)
    (fun _ _ _ _ _ _ hstop => by
      obtain ⟨_, _, _, htr, _⟩ := hstop
      cases htr)

end ExtractedEscapeDirectWitnesses

section ExtractedCfgTransformChargingWitnesses

open BeamcCore.Opt

/-- Concrete 3-block `ssa.SsaFunction` for `m:f/1` with an unreachable dead
block (`id = 2`), so `opt.rewrite.remove_unreachable` genuinely transforms the
CFG from 3 blocks down to 2 blocks (`identityCoreFn`). -/
def deadBlockCoreFn : ssa.SsaFunction :=
  { id := 0#u32
    mod_atom := 0#u32
    fun_atom := 1#u32
    arity := 1#u16
    conv := .Boxed
    param_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    ret_types := alloc.vec.Vec.from [.Term] (by scalar_tac)
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Jump 1#u32 (alloc.vec.Vec.new _) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac)) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term] (by scalar_tac) }

/-- Concrete `ssa.SsaProgram` containing the 3-block `deadBlockCoreFn`. -/
def deadBlockCoreSsa : ssa.SsaProgram :=
  { atom_table := alloc.vec.Vec.from ["m", "f", "erlang", "load_nif"] (by scalar_tac)
    functions := alloc.vec.Vec.from [deadBlockCoreFn] (by scalar_tac)
    exports := alloc.vec.Vec.from [(0#u32, 1#u32, 1#u32, 0#u32)] (by scalar_tac)
    literals := alloc.vec.Vec.new _
    on_load := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _ }

section CfgTransformEval

attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok
attribute [local cbv_opaque] Aeneas.Std.loop Aeneas.Std.bind Aeneas.Std.Result.ok Aeneas.Std.Result.fail

open Lean Meta Sym.Simp in
cbv_simproc ↓ resolveCfgPlatformBits (System.Platform.numBits) := fun e => do
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then
      for width in [32, 64] do
        let value := mkNatLit width
        if ← isDefEq decl.type (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) e value) then
          return .step value decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits

@[local cbv_eval] private theorem cfgUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem cfgU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem cfgScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem cfgScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem cfgIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem cfgIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]

set_option maxHeartbeats 16000000 in
/-- Real Aeneas-extracted `BeamcCore.Opt.opt.escape.apply` actually executes in
Lean on the 3-block `deadBlockCoreSsa`. -/
theorem deadBlockEscapeApply_run :
    opt.escape.apply deadBlockCoreSsa emptyFacts
      (Slice.from [] (by scalar_tac)) (Slice.from [] (by scalar_tac)) =
    ok (zeroEscapeStats, deadBlockCoreSsa) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

set_option maxHeartbeats 16000000 in
/-- Real Aeneas-extracted `BeamcCore.Opt.opt.rewrite.remove_unreachable`
actually executes in Lean on `deadBlockCoreFn` (3 blocks) and genuinely
transforms the CFG by deleting dead block 2 to produce `identityCoreFn` (2 blocks). -/
theorem deadBlockRemoveUnreachable_run :
    opt.rewrite.remove_unreachable deadBlockCoreFn = ok identityCoreFn := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end CfgTransformEval

/-- Non-triviality witness: `remove_unreachable` genuinely shrinks the CFG from
3 blocks to 2 blocks (`deadBlockCoreFn ≠ identityCoreFn`). -/
theorem deadBlockCoreFn_ne_identityCoreFn : deadBlockCoreFn ≠ identityCoreFn := by
  intro h
  have hlen : deadBlockCoreFn.blocks.val.length = identityCoreFn.blocks.val.length :=
    congrArg (fun f => f.blocks.val.length) h
  simp [deadBlockCoreFn, identityCoreFn] at hlen

/-- `FullSsa.Program` lowered from `deadBlockCoreSsa` via `CoreToFullSsa.program`. -/
def deadBlockFullSsa : FullSsa.Program :=
  (Opt.Extracted.CoreToFullSsa.program deadBlockCoreSsa (fun _ _ _ => .undefined)).get (by rfl)

theorem deadBlockCoreSsa_lower :
    Opt.Extracted.CoreToFullSsa.program deadBlockCoreSsa (fun _ _ _ => .undefined) =
      some deadBlockFullSsa :=
  (Option.some_get _).symm

private theorem deadBlockFullSsa_exports_eq :
    deadBlockFullSsa.exports = identityFullSsa.exports := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    have h1 : deadBlockFullSsa.exports m n a = Export.undefined := by
      change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
        if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
        | some id => _
        | none => Export.undefined) = Export.undefined
      simp [hm, hn, ha]
    have h2 : identityFullSsa.exports m n a = Export.undefined := by
      simp [identityFullSsa, compile, identityFullBeam, hm, hn, ha]
    rw [h1, h2]

private theorem deadBlockFullSsa_funs_eq :
    deadBlockFullSsa.funs = identityFullSsa.funs := by
  funext m i
  have h1 : deadBlockFullSsa.funs m i = none := by
    cases i with
    | zero =>
      by_cases hm : m = 0
      · subst hm; rfl
      · change (do
          let f ← [deadBlockCoreFn][0]?
          if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
        simp [deadBlockCoreFn, hm]
    | succ k => rfl
  rw [h1]; rfl

private theorem deadBlockFullSsa_step_pc0 {World : Type} (runtime : Runtime World) (s : State World)
    (hm : s.currentModule = 0) (hpc : s.frame.point.pc = 0) :
    FullSsa.step runtime deadBlockFullSsa s = FullSsa.step runtime identityFullSsa s := by
  unfold FullSsa.step
  rw [hm, hpc]
  have hDead0 : (deadBlockFullSsa.blocks 0)[0]? =
      some (.control (.condBr (.constant (.bool true)) ⟨1, []⟩ ⟨1, []⟩)) := rfl
  have hId0 : (identityFullSsa.blocks 0)[0]? = some (.control (.branch 1)) := by
    simp only [identityFullSsa, compile, identityFullBeam, ↓reduceIte, Array.getElem?_map]; rfl
  rw [hDead0, hId0]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, State.withRegs]

private theorem deadBlockFullSsa_step_pc1 {World : Type} (runtime : Runtime World) (s : State World)
    (hm : s.currentModule = 0) (hpc : s.frame.point.pc = 1) :
    FullSsa.step runtime deadBlockFullSsa s = FullSsa.step runtime identityFullSsa s := by
  unfold FullSsa.step
  rw [hm, hpc]
  have hDead1 : (deadBlockFullSsa.blocks 0)[1]? = some (.control (.retMany [.param 1])) := rfl
  have hId1 : (identityFullSsa.blocks 0)[1]? = some (.control (.ret (.param 1))) := by
    simp only [identityFullSsa, compile, identityFullBeam, ↓reduceIte, Array.getElem?_map]; rfl
  rw [hDead1, hId1]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValue]
  cases s.frame.regs 0 <;> rfl

private theorem identityFullSsa_entry_eq {call : ExportedCall} {pt : Point}
    (h : call.entry identityFullSsa = some pt) : pt = ⟨0, 0⟩ := by
  unfold ExportedCall.entry at h
  simp only [identityFullSsa, compile, identityFullBeam] at h
  by_cases hcond : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
  · rcases hcond with ⟨hm, hn, ha⟩
    simp only [hm, hn, ha, and_self, ↓reduceIte] at h
    split at h
    · exact Option.some.inj h.symm
    · cases h
  · simp only [hcond, ↓reduceIte] at h
    split at h <;> cases h

private theorem identityFullSsa_step_not_next_at_pc1 {World : Type} (runtime : Runtime World)
    (s : State World) (hm : s.currentModule = 0) (hpc : s.frame.point.pc = 1) (hstack : s.stack = [])
    (ev : Trace) (s' : State World) :
    FullSsa.step runtime identityFullSsa s ≠ .next ev s' := by
  unfold FullSsa.step
  rw [hm, hpc]
  have hId1 : (identityFullSsa.blocks 0)[1]? = some (.control (.ret (.param 1))) := by
    simp only [identityFullSsa, compile, identityFullBeam, ↓reduceIte, Array.getElem?_map]; rfl
  rw [hId1]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValue]
  cases s.frame.regs 0 with
  | none => intro h; cases h
  | some v => simp [returnValues, hstack]

private theorem identityFullSsa_step_pc0_next {World : Type} (runtime : Runtime World)
    (process : Process World) (args : List FullVal) :
    FullSsa.step runtime identityFullSsa (State.initial ⟨0, 0⟩ process args) =
      .next [] ((State.initial ⟨0, 0⟩ process args).atPc 1) := by
  have hId0 : (identityFullSsa.blocks 0)[0]? = some (.control (.branch 1)) := by
    simp only [identityFullSsa, compile, identityFullBeam, ↓reduceIte, Array.getElem?_map]; rfl
  simp [FullSsa.step, State.currentModule, State.initial, hId0, FullSsa.exec, FullSsa.execTerm, jump]

/-- Stage bridging `identityFullSsa = compile identityFullBeam` to the 3-block
`deadBlockFullSsa = CoreToFullSsa.program deadBlockCoreSsa`. Preemption is
discharged automatically by `StageProgress.ofCoreLowering deadBlockCoreSsa_lower`. -/
theorem bridgeToDeadBlockStage :
    ProductionOptStage (fun _ => True) identityFullSsa deadBlockFullSsa := by
  refine ProductionOptStage.ofRefines
    { exports := fun call => by simp only [ExportedCall.entry, deadBlockFullSsa_exports_eq]
      signatures := congrArg funSignatures deadBlockFullSsa_funs_eq
      atoms := rfl }
    (fun {World} runtime _ _ call process {t s} _ ht hs => by
      simp only [ExportedCall.entry, deadBlockFullSsa_exports_eq] at ht
      have hsame : t = s := Option.some.inj (ht.symm.trans hs)
      subst hsame
      have hpt : t = ⟨0, 0⟩ := identityFullSsa_entry_eq hs
      subst hpt
      have hrun : ∀ fuel,
          TracedStep.run (FullSsa.step runtime deadBlockFullSsa) fuel
            (State.initial ⟨0, 0⟩ process call.args) =
          TracedStep.run (FullSsa.step runtime identityFullSsa) fuel
            (State.initial ⟨0, 0⟩ process call.args) := by
        intro fuel
        cases fuel with
        | zero => rfl
        | succ k =>
          simp only [TracedStep.run]
          rw [deadBlockFullSsa_step_pc0 runtime _ rfl rfl,
            identityFullSsa_step_pc0_next runtime process call.args]
          cases k with
          | zero => rfl
          | succ m =>
            simp only [TracedStep.run]
            rw [deadBlockFullSsa_step_pc1 runtime _ rfl rfl]
            cases hst1 : FullSsa.step runtime identityFullSsa
                ((State.initial ⟨0, 0⟩ process call.args).atPc 1) with
            | next ev s' =>
              exact (identityFullSsa_step_not_next_at_pc1 runtime _ rfl rfl rfl ev s' hst1).elim
            | done _ _ => rfl
            | blocked => rfl
            | stuck => rfl
      have hexec : executionTraces runtime deadBlockFullSsa (State.initial ⟨0, 0⟩ process call.args) =
          executionTraces runtime identityFullSsa (State.initial ⟨0, 0⟩ process call.args) := by
        funext tr
        simp only [executionTraces, hrun]
      unfold Opt.Extracted.ForwardRewrite.Refines
      refine ⟨by rw [hexec]; exact TraceRefines.refl _, fun fuel trace final hfin => ?_⟩
      exact ⟨fuel, trace, by rwa [← hrun], rfl⟩)
    (StageProgress.ofCoreLowering deadBlockCoreSsa_lower (fun {World} runtime _ _ call process {t s} _ ht hs => by
      simp only [ExportedCall.entry, deadBlockFullSsa_exports_eq] at ht
      have hsame : t = s := Option.some.inj (ht.symm.trans hs)
      subst hsame
      have hpt : t = ⟨0, 0⟩ := identityFullSsa_entry_eq hs
      subst hpt
      intro states events ⟨h0, hsteps⟩
      have hs0 := hsteps 0
      rw [h0, deadBlockFullSsa_step_pc0 runtime _ rfl rfl,
        identityFullSsa_step_pc0_next runtime process call.args] at hs0
      have h1 : states 1 = (State.initial ⟨0, 0⟩ process call.args).atPc 1 := by
        injection hs0 with _ hst
        exact hst.symm
      have hs1 := hsteps 1
      rw [h1, deadBlockFullSsa_step_pc1 runtime _ rfl rfl] at hs1
      exact (identityFullSsa_step_not_next_at_pc1 runtime _ rfl rfl rfl _ _ hs1).elim))

private def identityRelocation : Opt.Extracted.ProgramSimulation.Relocation where
  points p q := p = q
  slots _ _ r := some r
  injective _ _ _ _ _ h1 h2 := Option.some.inj (h1.trans h2.symm)

/-- Closed `RemoveUnreachable` stage lifting the real Lean-evaluated
`deadBlockRemoveUnreachable_run : opt.rewrite.remove_unreachable deadBlockCoreFn = ok identityCoreFn`
via `ProductionOptStage.ofRemoveUnreachableClosed` (3 blocks → 2 blocks). -/
theorem deadBlockRemoveUnreachableStage :
    ProductionOptStage (fun _ => True) deadBlockFullSsa coreFullSsa :=
  ProductionOptStage.ofRemoveUnreachableClosed deadBlockRemoveUnreachable_run identityCoreSsa_lower
    { exports := fun call => by
        simp only [ExportedCall.entry, deadBlockFullSsa_exports_eq, coreFullSsa_exports_eq]
      signatures := congrArg funSignatures (coreFullSsa_funs_eq.trans deadBlockFullSsa_funs_eq.symm)
      atoms := rfl }
    (fun {World} runtime _ _ call process {t s} _ ht hs => by
      simp only [ExportedCall.entry, coreFullSsa_exports_eq] at ht
      simp only [ExportedCall.entry, deadBlockFullSsa_exports_eq] at hs
      have hsame : t = s := Option.some.inj (ht.symm.trans hs)
      subst hsame
      refine ⟨identityRelocation, ?_, ?_, ?_⟩
      · exact ⟨⟨rfl, fun _ _ h => by cases h; rfl, rfl, rfl, rfl, rfl⟩, .nil, rfl⟩
      · intro hEq
        exact (deadBlockCoreFn_ne_identityCoreFn hEq.symm).elim
      · intro _ u v _ hagree
        have hpt : u.frame.point = v.frame.point := hagree.frame.location
        have hregs : ∀ r, u.frame.regs r = v.frame.regs r := fun r => hagree.frame.regs r r rfl
        by_cases hm : v.currentModule = 0
        · have hmU : u.currentModule = 0 := by
            change u.frame.point.modAtom = 0
            rw [hpt]; exact hm
          match hpc : v.frame.point.pc with
          | 0 =>
            have hpcU : u.frame.point.pc = 0 := by rw [hpt]; exact hpc
            have hDead0 : Opt.Extracted.CoreToFullSsa.codeAt deadBlockFullSsa u =
                some (.control (.condBr (.constant (.bool true)) ⟨1, []⟩ ⟨1, []⟩)) := by
              unfold Opt.Extracted.CoreToFullSsa.codeAt
              rw [hmU, hpcU]; rfl
            have hCore0 : Opt.Extracted.CoreToFullSsa.codeAt coreFullSsa v =
                some (.control (.condBr (.constant (.bool true)) ⟨1, []⟩ ⟨1, []⟩)) := by
              unfold Opt.Extracted.CoreToFullSsa.codeAt
              rw [hm, hpc]; rfl
            refine Opt.Extracted.ProgramSimulation.Site.conditional
              (choose := true) (read := []) hDead0 hCore0 (.constant (.bool true)) rfl ?_
            refine ⟨rfl, .nil, ?_, fun _ _ h => by cases h; exact hregs _⟩
            change ({ u.frame.point with pc := 1 } : Point) = { v.frame.point with pc := 1 }
            rw [hpt]
          | 1 =>
            have hpcU : u.frame.point.pc = 1 := by rw [hpt]; exact hpc
            have hDead1 : Opt.Extracted.CoreToFullSsa.codeAt deadBlockFullSsa u =
                some (.control (.retMany [.param 1])) := by
              unfold Opt.Extracted.CoreToFullSsa.codeAt
              rw [hmU, hpcU]; rfl
            have hCore1 : Opt.Extracted.CoreToFullSsa.codeAt coreFullSsa v =
                some (.control (.retMany [.param 1])) := by
              unfold Opt.Extracted.CoreToFullSsa.codeAt
              rw [hm, hpc]; rfl
            exact Opt.Extracted.ProgramSimulation.Site.returns hDead1 hCore1
              (.cons (.register rfl) .nil)
          | n + 2 =>
            apply Opt.Extracted.ProgramSimulation.Site.missing
            unfold Opt.Extracted.CoreToFullSsa.codeAt
            rw [hm, hpc]
            have hlen : (coreFullSsa.blocks 0).size = 2 := rfl
            exact Array.getElem?_eq_none (by omega)
        · apply Opt.Extracted.ProgramSimulation.Site.missing
          unfold Opt.Extracted.CoreToFullSsa.codeAt
          rw [coreFullSsa_blocks_ne hm]
          simp)

/-- 5-stage concrete `ProductionPipeline` executing TWO real Aeneas-extracted
Rust optimization passes in Lean (`opt.escape.apply` followed by CFG-shrinking
`opt.rewrite.remove_unreachable`, deleting dead block 2: 3 blocks → 2 blocks),
chained with `foldProgramPass` and `selfCopyProgramPass`. -/
theorem cfgRemoveUnreachablePipeline :
    ProductionPipeline (fun _ => True) identityFullSsa extractedEscapeTarget :=
  ProductionPipeline.cons bridgeToDeadBlockStage
    (ProductionPipeline.cons
      (ProductionOptStage.ofEscapeApply (fun _ => True) deadBlockEscapeApply_run
        deadBlockCoreSsa_lower deadBlockCoreSsa_lower)
      (ProductionPipeline.cons deadBlockRemoveUnreachableStage
        (ProductionPipeline.cons (.ofProgramPass (fun _ => True) foldProgramPass coreFullSsa)
          (ProductionPipeline.cons (.ofProgramPass (fun _ => True) selfCopyProgramPass _)
            (ProductionPipeline.nil _)))))

/-- Non-vacuous positive reduction cost map (`cost = 1` at every PC) activating
the soft-realtime preemption bound in the charging direct theorems. -/
def positiveCosts : Nat → Option Nat := fun _ => some 1

theorem positiveCosts_pos : ∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost := by
  intro _ _ h
  cases h
  exact le_rfl

/-- Concrete AArch64 end-to-end witness executing BOTH real Aeneas-extracted
passes (`opt.escape.apply` + CFG-transforming `opt.rewrite.remove_unreachable`
deleting dead block 2) and connecting directly to `encode.aarch64.emit_ops`
under general positive `positiveCosts` via
`beam_bytes_after_production_pipeline_to_a64_charging` (no `selectedOf` callback). -/
theorem example_cfg_remove_unreachable_to_a64 {bytes : Slice U8}
    (decoded : beam.decode_module bytes = ok (.Ok identityBeamModule)) :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := mkSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 42)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi identityRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] extractedEscapeTarget) trivialPlacement))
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
          (optimizePrograms [] extractedEscapeTarget)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragA64 op := by
    intro i op h
    rw [example_ops_get h]
    change Sim.A64Reg 0
    unfold Sim.A64Reg
    decide
  exact beam_bytes_after_production_pipeline_to_a64_charging cfgRemoveUnreachablePipeline [] identityLinkage
    bytes identityRuntime trivial identityBeamModule decoded
    ⟨identityFullBeam, identityBeamModule_representable⟩ (identityBeamBytes_decodeToFullSsa decoded)
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 20 < U32.max; scalar_tac) (by decide)
    (mkSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 42)) positiveCosts trivialPlacement
    identityCall identityProcess extractedEscapeTarget_linked extractedEscapeTarget_validCall
    extractedEscapeTarget_entry identityMachOpSelection.toCharging exampleMachine rfl rfl
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr pending m₀ m₁ _ cpu tr w₁ _ hfirst hlast hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      have hpm1 : pending m₁.pc = none := hm1Pc ▸ hfirst
      have hm1Match := ((Sim.a64_fused_match_boundary hpm1).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, hw⟩ | ⟨rfl, hm0Pc, h42, _⟩
      · have hpm0 : pending m₀.pc = none := hm0Pc ▸ hfirst
        have hm0Match := ((Sim.a64_fused_match_boundary hpm0).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide),
            hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hpm0 : pending m₀.pc = none := hm0Pc ▸ hlast
        have hm0Match := ((Sim.a64_fused_match_boundary hpm0).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide),
            hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 42 := by rw [← hm1r, ← hreg, h42]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim)
    (fun addr pending m₀ m₁ cpu tr fin w hfirst hlast hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      have hpm1 : pending m₁.pc = none := hm1Pc ▸ hlast
      have hm1Match := ((Sim.a64_fused_match_boundary hpm1).mp hm₁).2
      rcases hrep with ⟨rfl, hm0Pc, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hpm0 : pending m₀.pc = none := hm0Pc ▸ hfirst
        have hm0Match := ((Sim.a64_fused_match_boundary hpm0).mp hm₀).2
        have hreg : m₀.regs 0 = m₁.regs 0 := by
          rw [← hm0Match.regs 0 (by unfold Sim.A64Reg; decide),
            hm1Match.regs 0 (by unfold Sim.A64Reg; decide)]
        have hEq : (0 : BitVec 64) = 42 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr pending m cpu w v hlast hm hstop => by
      obtain ⟨hpc, h42, _, hv, _⟩ := hstop
      have hvEq : v = .int 42 := by injection hv with h1; injection h1
      subst hvEq
      have hr := ((Sim.a64_fused_match_boundary (hpc ▸ hlast)).mp hm).2.regs 0 (by unfold Sim.A64Reg; decide)
      exact ⟨by change cpu.x 0 = 42; rw [hr, h42], rfl⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by
      obtain ⟨_, _, _, htr, _⟩ := hstop
      cases htr)

/-- Concrete x86-64 end-to-end witness executing BOTH real Aeneas-extracted
passes (`opt.escape.apply` + CFG-transforming `opt.rewrite.remove_unreachable`
deleting dead block 2) and connecting directly to `encode.x86_64.emit_ops`
under general positive `positiveCosts` via
`beam_bytes_after_production_pipeline_to_x86_charging` (no `selectedOf` callback). -/
theorem example_cfg_remove_unreachable_to_x86 {bytes : Slice U8}
    (decoded : beam.decode_module bytes = ok (.Ok identityBeamModule)) :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := mkSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 42)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi identityRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] extractedEscapeTarget) trivialPlacement))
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
          (optimizePrograms [] extractedEscapeTarget)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragX86 op := by
    intro i op h
    rw [example_ops_get h]
    change (0 : Nat) < 16
    decide
  exact beam_bytes_after_production_pipeline_to_x86_charging cfgRemoveUnreachablePipeline [] identityLinkage
    bytes identityRuntime trivial identityBeamModule decoded
    ⟨identityFullBeam, identityBeamModule_representable⟩ (identityBeamBytes_decodeToFullSsa decoded)
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 10 < U32.max; scalar_tac) (by decide)
    (mkSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 42)) positiveCosts trivialPlacement
    identityCall identityProcess extractedEscapeTarget_linked extractedEscapeTarget_validCall
    extractedEscapeTarget_entry identityMachOpSelection.toCharging exampleMachine rfl
    (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
    (fun addr m₀ m₁ _ cpu tr w₁ _ hm₀ hm₁ hgrp src hrep => by
      obtain ⟨hm1Eq, _, _, _, _⟩ := hgrp
      change m₁ = exampleMachine at hm1Eq
      have hm1Pc : m₁.pc = 0 := by rw [hm1Eq]; rfl
      have hreg : m₀.regs 0 = m₁.regs 0 := by
        rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
      rcases hrep with ⟨rfl, _, h0, hw⟩ | ⟨rfl, _, h42, _⟩
      · exact Or.inl ⟨rfl, hm1Pc, hreg.symm.trans h0, hw⟩
      · have hm1r : m₁.regs 0 = 0 := by rw [hm1Eq]; rfl
        have hEq : (0 : BitVec 64) = 42 := by rw [← hm1r, ← hreg, h42]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim)
    (fun addr m₀ m₁ cpu tr fin w hm₀ hm₁ hstop src hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      have hreg : m₀.regs 0 = m₁.regs 0 := by
        rw [← hm₀.2.regs 0 (by decide), hm₁.2.regs 0 (by decide)]
      rcases hrep with ⟨rfl, _, h0, _⟩ | ⟨rfl, _, _, _⟩
      · have hEq : (0 : BitVec 64) = 42 := by rw [← h0, hreg, hm1r]
        exact ((by decide : (0 : BitVec 64) ≠ 42) hEq).elim
      · exact Or.inr ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun addr m cpu w v hm hstop => by
      obtain ⟨_, h42, _, hv, _⟩ := hstop
      have hvEq : v = .int 42 := by injection hv with h1; injection h1
      subst hvEq
      exact ⟨by change cpu.r 0 = 42; rw [hm.2.regs 0 (by decide), h42], rfl⟩)
    (fun _ _ _ _ _ _ hstop => by
      obtain ⟨_, _, _, htr, _⟩ := hstop
      cases htr)

end ExtractedCfgTransformChargingWitnesses

end BeamcProofs.Opt.FullPassSound.EmittedIsaExamples
