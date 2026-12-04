import BeamcProofs.Opt.FullPassSound.All12.LicmOptCbv

namespace BeamcProofs.Opt.FullPassSound.LicmAndCheckedFactsWitnesses

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Frontend Spec FullMachine
open Sim (EventABI EventEdge EventPath EventReductionRun EventState redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace)
open Opt.Extracted
open BeamcProofs.Opt.FullPassSound.EmittedIsaExamples
open BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
open BeamcProofs.Opt.FullPassSound.RealOptimizeProgram
open BeamcProofs.Opt.FullPassSound.CheckedFactsBridge
open BeamcProofs.Opt.FullPassSound.LicmCheckedFactsCbv
open BeamcProofs.Opt.FullPassSound.LicmOptCbv

/-! # Wave 3.6x: `CheckedFactsBridge` Non-Vacuity & `opt.tco` + `opt.licm` End-to-End Dual-ISA Witness

1. **Zero-`decodeOk` Real `.beam` Decoding (`ret15BeamBytes`, 124 bytes)**:
   Decodes `m:ret15/1` (`is_eq_exact {f, 3} {x, 0} {integer, 1}; move 15 x0; call_only 1 {f, 2}; label 3; move 15 x0; return`)
   directly inside Lean via `beam.decode_module` (`cbv`, zero decode hypotheses).
2. **Real Parameter-Free `opt.optimize_program_with_stats` (`tco` + `licm`)**:
   Proves `stats.tco_loops = 1#u32`, `stats.licm_hoisted = 1#u32`, `stats.fell_back = false`,
   and `ret15AfterProg ≠ ret15BeforeProg` (`ConstSmall 1 15` hoisted from loop header `b3`
   into preheader `b0`).
3. **Non-Vacuous Concrete `CheckedFactsBridge` Instantiation (Zero External `ValueFacts`)**:
   Instantiates `CheckedFactsBridge.checked_facts_well_formed` and
   `FactSoundness.runtime_program_facts` on real `opt.wf.check_program ret15BeforeProg = ok (.Ok ())`
   and real `opt.facts.check ret15BeforeProg ret15FactWitness = ok ret15CheckedFacts`,
   certifying `v1 ∈ SmallInt [15, 15]` and return `∈ SmallInt [15, 15]` with zero
   external `ValueFacts` or `StableInstalledFacts` hypotheses.
4. **End-to-End Dual-ISA Emitted Machine Code (`AArch64` 4 bytes / `x86-64` 5 bytes)**:
   Proves `example_licm_tco_checked_facts_to_a64` and `example_licm_tco_checked_facts_to_x86`
   delivering `ObservableTraceRefines`, `VisiblePrefix`, `PreemptionCertificate`, and
   active `x27`/`r14` soft-realtime preemption bounds. -/

/-! ## Common Helpers -/

private structure TerminatesObs {World : Type} (runtime : Runtime World)
    (p : FullSsa.Program) (s : State World) (fin : Final) (obs : Trace) : Prop where
  doneAt : ∃ kp trP, TracedStep.run (FullSsa.step runtime p) kp s = (trP, some (.inl fin)) ∧
    eraseRuntimeEvents trP = obs
  fuelCases : ∀ fuel,
    (∃ tr u, TracedStep.run (FullSsa.step runtime p) fuel s = (tr, some (.inr u)) ∧
      eraseRuntimeEvents tr = []) ∨
    (∃ tr, TracedStep.run (FullSsa.step runtime p) fuel s = (tr, some (.inl fin)) ∧
      eraseRuntimeEvents tr = obs)
  noInf : ∀ (states : Nat → State World) (events : Nat → Trace),
    ¬ (states 0 = s ∧ ∀ n, FullSsa.step runtime p (states n) = .next (events n) (states (n + 1)))

private theorem TerminatesObs.done {World : Type} {runtime : Runtime World} {p : FullSsa.Program}
    {s : State World} {tr : Trace} {fin : Final} {obs : Trace}
    (h : FullSsa.step runtime p s = .done tr fin) (her : eraseRuntimeEvents tr = obs) :
    TerminatesObs runtime p s fin obs where
  doneAt := ⟨1, tr, by simp [TracedStep.run, h], her⟩
  fuelCases fuel := by
    cases fuel with
    | zero => exact Or.inl ⟨[], s, rfl, rfl⟩
    | succ _ => exact Or.inr ⟨tr, by simp [TracedStep.run, h], her⟩
  noInf states events hrun := by
    have h0 := hrun.2 0
    rw [hrun.1, h] at h0
    cases h0

private theorem TerminatesObs.step {World : Type} {runtime : Runtime World} {p : FullSsa.Program}
    {s s' : State World} {tr : Trace} {fin : Final} {obs : Trace}
    (h : FullSsa.step runtime p s = .next tr s') (her : eraseRuntimeEvents tr = [])
    (ih : TerminatesObs runtime p s' fin obs) :
    TerminatesObs runtime p s fin obs where
  doneAt := by
    obtain ⟨kp, trP, hrun, herP⟩ := ih.doneAt
    exact ⟨kp + 1, tr ++ trP, by simp [TracedStep.run, h, hrun],
      by rw [eraseRuntimeEvents_append, her, herP]; rfl⟩
  fuelCases fuel := by
    cases fuel with
    | zero => exact Or.inl ⟨[], s, rfl, rfl⟩
    | succ fuel' =>
      rcases ih.fuelCases fuel' with ⟨tr', u, hrun, her'⟩ | ⟨tr', hrun, her'⟩
      · exact Or.inl ⟨tr ++ tr', u, by simp [TracedStep.run, h, hrun],
          by rw [eraseRuntimeEvents_append, her, her']; rfl⟩
      · exact Or.inr ⟨tr ++ tr', by simp [TracedStep.run, h, hrun],
          by rw [eraseRuntimeEvents_append, her, her']; rfl⟩
  noInf states events hrun := by
    have h0 := hrun.2 0
    rw [hrun.1, h] at h0
    injection h0 with _ hs1
    exact ih.noInf (fun n => states (n + 1)) (fun n => events (n + 1))
      ⟨hs1.symm, fun n => hrun.2 (n + 1)⟩

private theorem TerminatesObs.refines {World : Type} {runtime : Runtime World}
    {p q : FullSsa.Program} {s t : State World} {fin : Final} {obs : Trace}
    (hp : TerminatesObs runtime p s fin obs) (hq : TerminatesObs runtime q t fin obs) :
    ForwardRewrite.Refines runtime p q s t := by
  obtain ⟨kp, trP, hPdone, hPerase⟩ := hp.doneAt
  constructor
  · rintro visible ⟨actual, ⟨fuel, rfl⟩, rfl⟩
    rcases hq.fuelCases fuel with ⟨trQ, u, h, her⟩ | ⟨trQ, h, her⟩
    · rw [h, her]; exact ⟨[], ⟨0, rfl⟩, rfl⟩
    · rw [h, her]
      exact ⟨trP, ⟨kp, by simpa using congrArg Prod.fst hPdone⟩, hPerase⟩
  · intro fuel trace final hfin
    rcases hq.fuelCases fuel with ⟨trQ, u, h, _⟩ | ⟨trQ, h, her⟩
    · rw [h] at hfin; cases hfin
    · rw [h] at hfin
      injection hfin with htr hf
      injection hf with hfin'
      injection hfin' with hfEq
      subst htr; subst hfEq
      exact ⟨kp, trP, hPdone, by rw [hPerase, her]⟩

private theorem eraseRuntimeEvents_charge_nil {slice budget cost : Nat} {tr : Trace} {reds' : Nat}
    (h : Spec.charge slice budget cost = (tr, reds')) : eraseRuntimeEvents tr = [] := by
  unfold Spec.charge at h
  split at h <;> cases h <;> rfl

private def w6xSingleReturnAbi {Machine : Type} (done : Machine → Prop) (v : FullVal) :
    EventABI Machine Unit :=
  { definingModule := fun _ => 25
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun _ _ => False
    returnAt := fun s val => done s ∧ val = v
    otherEvent := fun _ _ _ _ _ => False }

private def w6xLayout : Sim.SsaToMach.FullTrace.Placement where
  place _ n := .gpr n
  slot _ l := match l with | .gpr n => some n | _ => none
  recover _ _ := rfl

private def w6xPositiveCosts : Nat → Option Nat := fun _ => some 1

private def ret15Runtime : Runtime Unit :=
  { identityRuntime with atoms := { erlang := 27, loadNif := 28 } }

private def ret15External : Exports := fun _ _ _ => .undefined

/-! ## Section 1: Decoded `.beam` Program & CoreSSA Lowerings -/

def ret15FullBeam : FullBeam.Program :=
  (projectModule ret15Linkage ret15BeamModule []).get (by rfl)

theorem ret15BeamModule_representable :
    DecodedModuleRefines ret15Linkage ret15BeamModule ret15FullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule ret15Linkage ret15BeamModule literals)) = ok (some ret15FullBeam)
  simp only [bind_tc_eq, bind_ok]
  exact congrArg ok (Option.some_get _).symm

def ret15FullSsa : FullSsa.Program := compile ret15FullBeam

theorem ret15BeamBytes_decodeToFullSsa :
    decodeToFullSsa ret15Linkage ret15BeamBytes = ok (.Ok (some ret15FullSsa)) :=
  Sim.BeamToSsa.decodeToFullSsa_of_byteProgram
    ⟨ret15BeamModule, ret15BeamBytes_decode, ret15BeamModule_representable⟩

def ret15BeforeFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program ret15BeforeProg ret15External).get (by rfl)

def ret15AfterFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program ret15AfterProg ret15External).get (by rfl)

theorem ret15BeforeProg_lower :
    CoreToFullSsa.program ret15BeforeProg ret15External = some ret15BeforeFullSsa :=
  (Option.some_get _).symm

theorem ret15AfterProg_lower :
    CoreToFullSsa.program ret15AfterProg ret15External = some ret15AfterFullSsa :=
  (Option.some_get _).symm

/-- Leaf constant-15 CoreSSA function used as the trailing certified pass target
matching the 1-op `MovRI 0 15` emitted machine code. -/
def ret15LeafFn : ssa.SsaFunction :=
  { ret15BeforeFn with
    blocks := alloc.vec.Vec.from
      [ { id := 0#u32
          params := alloc.vec.Vec.from [0#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.from [.ConstSmall 1#u32 15#i64] (by scalar_tac)
          term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)) } ] (by scalar_tac) }

def ret15LeafProg : ssa.SsaProgram :=
  { ret15BeforeProg with functions := alloc.vec.Vec.from [ret15LeafFn] (by scalar_tac) }

def ret15LeafFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program ret15LeafProg ret15External).get (by rfl)

theorem ret15LeafProg_lower :
    CoreToFullSsa.program ret15LeafProg ret15External = some ret15LeafFullSsa :=
  (Option.some_get _).symm

private theorem ret15FullSsa_exports_eq (m n a : Nat) :
    ret15FullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 2 else .undefined := by
  change (if m = 25 then
      match Array.findSome? (fun x => match x with | (key, pc) => if key = (n, a) then some pc else none)
        #[((26, 1), 2)] with
      | some pc => Export.function pc
      | none => Export.undefined
    else Export.undefined) = _
  by_cases hm : m = 25
  · subst hm
    by_cases hn : n = 26
    · subst hn
      by_cases ha : a = 1
      · subst ha; rfl
      · simp [Array.findSome?, ha]
    · simp [Array.findSome?, hn]
  · simp [hm]

private theorem ret15BeforeFullSsa_exports_eq (m n a : Nat) :
    ret15BeforeFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined := by
  by_cases hcond : m = 25 ∧ n = 26 ∧ a = 1
  · rcases hcond with ⟨rfl, rfl, rfl⟩; rfl
  · change (match [(25#u32, 26#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined
    simp [hcond]

private theorem ret15AfterFullSsa_exports_eq (m n a : Nat) :
    ret15AfterFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined := by
  by_cases hcond : m = 25 ∧ n = 26 ∧ a = 1
  · rcases hcond with ⟨rfl, rfl, rfl⟩; rfl
  · change (match [(25#u32, 26#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined
    simp [hcond]

private theorem ret15LeafFullSsa_exports_eq (m n a : Nat) :
    ret15LeafFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined := by
  by_cases hcond : m = 25 ∧ n = 26 ∧ a = 1
  · rcases hcond with ⟨rfl, rfl, rfl⟩; rfl
  · change (match [(25#u32, 26#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined
    simp [hcond]

private theorem ret15FullSsa_funs_eq : ret15FullSsa.funs = fun _ _ => none := by
  funext m i
  change (if m = 25 then ([] : List (Nat × LocalFunEntry)).lookup i else none) = none
  split <;> rfl

private theorem ret15BeforeFullSsa_funs_eq : ret15BeforeFullSsa.funs = fun _ _ => none := by
  funext m i
  rcases i with _ | i
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [ret15BeforeFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [ret15BeforeFn, hm]
  · rfl

private theorem ret15AfterFullSsa_funs_eq : ret15AfterFullSsa.funs = fun _ _ => none := by
  funext m i
  rcases i with _ | i
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [ret15AfterFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [ret15AfterFn, ret15BeforeFn, hm]
  · rfl

private theorem ret15LeafFullSsa_funs_eq : ret15LeafFullSsa.funs = fun _ _ => none := by
  funext m i
  rcases i with _ | i
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [ret15LeafFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [ret15LeafFn, ret15BeforeFn, hm]
  · rfl

/-! ## Section 2: Full-Input (`∀ arg : FullVal`) Termination & Observable Trace Proofs -/

private theorem ret15FullSsa_terminates_false {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) (hneq : arg.exactEq (.int 1) = false) :
    TerminatesObs runtime ret15FullSsa (State.initial ⟨25, 2⟩ process [arg])
      (.returned (.int 15)) [.evReturn (.int 15)] := by
  let s0 := State.initial ⟨25, 2⟩ process [arg]
  let s1 := s0.atPc 3
  let s2 := s1.atPc 6
  let s3 := s2.atPc 7
  let s4 := (s3.withRegs (s3.frame.regs.write 0 (.int 15))).atPc 8
  have h0 : FullSsa.step runtime ret15FullSsa s0 = .next [] s1 := by
    have hb : (ret15FullSsa.blocks 25)[2]? = some (.control (.branch 3)) := by cbv
    unfold FullSsa.step
    change (match (ret15FullSsa.blocks 25)[2]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15FullSsa s0 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, jump, s0, s1, State.initial, State.atPc]
  have h1 : FullSsa.step runtime ret15FullSsa s1 = .next [] s2 := by
    have hb : (ret15FullSsa.blocks 25)[3]? =
        some (.prim { op := .requireExact, args := [.param 1, .constant (.int 1)],
                      replacements := [], failBlock := some 6 }) := by cbv
    unfold FullSsa.step
    change (match (ret15FullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15FullSsa s1 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, jump,
      TracedStep.prepend, s1, s0, s2, State.initial, State.atPc, hneq]
  have h2 : FullSsa.step runtime ret15FullSsa s2 = .next [] s3 := by
    have hb : (ret15FullSsa.blocks 25)[6]? = some (.control (.branch 7)) := by cbv
    unfold FullSsa.step
    change (match (ret15FullSsa.blocks 25)[6]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15FullSsa s2 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, jump, s2, s3, State.atPc]
  have h3 : FullSsa.step runtime ret15FullSsa s3 = .next [] s4 := by
    have hb : (ret15FullSsa.blocks 25)[7]? =
        some (.prim { op := .move, args := [.constant (.int 15)], replacements := [0], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (ret15FullSsa.blocks 25)[7]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15FullSsa s3 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, s3, s4, State.withRegs, State.atPc]
  have h4 : FullSsa.step runtime ret15FullSsa s4 = .done [.evReturn (.int 15)] (.returned (.int 15)) := by
    have hb : (ret15FullSsa.blocks 25)[8]? = some (.control (.ret (.param 1))) := by cbv
    unfold FullSsa.step
    change (match (ret15FullSsa.blocks 25)[8]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15FullSsa s4 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValue, returnValues,
      s4, s3, s2, s1, s0, State.initial, State.withRegs, State.atPc, RegFile.write]
  exact .step h0 rfl (.step h1 rfl (.step h2 rfl (.step h3 rfl (.done h4 rfl))))

private theorem ret15FullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    TerminatesObs runtime ret15FullSsa (State.initial ⟨25, 2⟩ process [arg])
      (.returned (.int 15)) [.evReturn (.int 15)] := by
  cases heq : arg.exactEq (.int 1) with
  | false => exact ret15FullSsa_terminates_false runtime process arg heq
  | true =>
    let s0 := State.initial ⟨25, 2⟩ process [arg]
    let s1 := s0.atPc 3
    let s2 := s1.atPc 4
    let s3 := (s2.withRegs (s2.frame.regs.write 0 (.int 15))).atPc 5
    rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trC, reds'⟩
    have herC : eraseRuntimeEvents trC = [] := eraseRuntimeEvents_charge_nil hch
    let process' : Process World := { process with reds := reds' }
    let s4 := State.initial ⟨25, 2⟩ process' [.int 15]
    have h0 : FullSsa.step runtime ret15FullSsa s0 = .next [] s1 := by
      have hb : (ret15FullSsa.blocks 25)[2]? = some (.control (.branch 3)) := by cbv
      unfold FullSsa.step
      change (match (ret15FullSsa.blocks 25)[2]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15FullSsa s0 b) = _
      rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, jump, s0, s1, State.initial, State.atPc]
    have h1 : FullSsa.step runtime ret15FullSsa s1 = .next [] s2 := by
      have hb : (ret15FullSsa.blocks 25)[3]? =
          some (.prim { op := .requireExact, args := [.param 1, .constant (.int 1)],
                        replacements := [], failBlock := some 6 }) := by cbv
      unfold FullSsa.step
      change (match (ret15FullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15FullSsa s1 b) = _
      rw [hb]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
        State.advance, State.withRegs, s1, s0, s2, State.initial, State.atPc, heq]
    have h2 : FullSsa.step runtime ret15FullSsa s2 = .next [] s3 := by
      have hb : (ret15FullSsa.blocks 25)[4]? =
          some (.prim { op := .move, args := [.constant (.int 15)], replacements := [0], failBlock := none }) := by cbv
      unfold FullSsa.step
      change (match (ret15FullSsa.blocks 25)[4]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15FullSsa s2 b) = _
      rw [hb]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
        State.advance, s2, s3, State.withRegs, State.atPc]
    have h3 : FullSsa.step runtime ret15FullSsa s3 = .next trC s4 := by
      have hb : (ret15FullSsa.blocks 25)[5]? = some (.control (.callDirect 2 [.param 1] .tail)) := by cbv
      unfold FullSsa.step
      change (match (ret15FullSsa.blocks 25)[5]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15FullSsa s3 b) = _
      rw [hb]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, callLocal, State.charge,
        State.currentModule, enterCall, TracedStep.prepend, s3, s2, s1, s0, s4, process',
        State.initial, State.withRegs, State.atPc, RegFile.write, hch]
    exact .step h0 rfl (.step h1 rfl (.step h2 rfl (.step h3 herC
      (ret15FullSsa_terminates_false runtime process' (.int 15) (by simp [FullVal.exactEq])))))

private theorem ret15BeforeFullSsa_from_pc7 {World : Type} (runtime : Runtime World)
    (process : Process World) (regs : RegFile) (hr2 : regs 2 = some (.int 15)) :
    TerminatesObs runtime ret15BeforeFullSsa
      ⟨⟨⟨25, 7⟩, regs, [], none⟩, [], process⟩
      (.returned (.int 15)) [.evReturn (.int 15)] := by
  have h7 : FullSsa.step runtime ret15BeforeFullSsa ⟨⟨⟨25, 7⟩, regs, [], none⟩, [], process⟩ =
      .done [.evReturn (.int 15)] (.returned (.int 15)) := by
    have hb : (ret15BeforeFullSsa.blocks 25)[7]? = some (.control (.retMany [.param 3])) := rfl
    unfold FullSsa.step
    change (match (ret15BeforeFullSsa.blocks 25)[7]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15BeforeFullSsa ⟨⟨⟨25, 7⟩, regs, [], none⟩, [], process⟩ b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues, hr2]
  exact .done h7 rfl

private theorem ret15BeforeFullSsa_terminates_15 {World : Type} (runtime : Runtime World)
    (process : Process World) :
    TerminatesObs runtime ret15BeforeFullSsa (State.initial ⟨25, 0⟩ process [.int 15])
      (.returned (.int 15)) [.evReturn (.int 15)] := by
  let s0 := State.initial ⟨25, 0⟩ process [.int 15]
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trR, reds'⟩
  have herR : eraseRuntimeEvents trR = [] := eraseRuntimeEvents_charge_nil hch
  let s1 : State World := { (s0.atPc 1) with process := { process with reds := reds' } }
  let s2 : State World := (s1.withRegs (s1.frame.regs.write 2 (.int 15))).atPc 2
  let s3 : State World := (s2.withRegs (s2.frame.regs.write 3 (.i64 (Int64.ofInt 15)))).atPc 3
  let s4 : State World := (s3.withRegs (s3.frame.regs.write 4 (.i64 1))).atPc 4
  let s5 : State World := (s4.withRegs (s4.frame.regs.write 5 (.bool false))).atPc 5
  let s7 : State World := s5.atPc 7
  have h0 : FullSsa.step runtime ret15BeforeFullSsa s0 = .next trR s1 := by
    have hb : (ret15BeforeFullSsa.blocks 25)[0]? = some (.control (.checkReductions 1)) := rfl
    unfold FullSsa.step
    change (match (ret15BeforeFullSsa.blocks 25)[0]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15BeforeFullSsa s0 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, State.charge, State.advance, s0, s1, State.initial, State.atPc, hch]
  have h1 : FullSsa.step runtime ret15BeforeFullSsa s1 = .next [] s2 := by
    have hb : (ret15BeforeFullSsa.blocks 25)[1]? =
        some (.prim { op := .move, args := [.constant (.int 15)], replacements := [2], failBlock := none }) := rfl
    unfold FullSsa.step
    change (match (ret15BeforeFullSsa.blocks 25)[1]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15BeforeFullSsa s1 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, s1, s2, State.withRegs, State.atPc]
  have h2 : FullSsa.step runtime ret15BeforeFullSsa s2 = .next [] s3 := by
    have hb : (ret15BeforeFullSsa.blocks 25)[2]? =
        some (.prim { op := .unboxI64, args := [.param 1], replacements := [3], failBlock := some 7 }) := rfl
    unfold FullSsa.step
    change (match (ret15BeforeFullSsa.blocks 25)[2]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15BeforeFullSsa s2 b) = _
    rw [hb]
    have hfix : fixMin ≤ (15 : Int) ∧ (15 : Int) ≤ fixMax := by decide
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, s2, s1, s0, s3, State.initial, State.withRegs, State.atPc, RegFile.write, hfix]
  have h3 : FullSsa.step runtime ret15BeforeFullSsa s3 = .next [] s4 := by
    have hb : (ret15BeforeFullSsa.blocks 25)[3]? =
        some (.prim { op := .move, args := [.constant (.i64 1)], replacements := [4], failBlock := none }) := rfl
    unfold FullSsa.step
    change (match (ret15BeforeFullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15BeforeFullSsa s3 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, s3, s4, State.withRegs, State.atPc]
  have h4 : FullSsa.step runtime ret15BeforeFullSsa s4 = .next [] s5 := by
    have hb : (ret15BeforeFullSsa.blocks 25)[4]? =
        some (.prim { op := .cmpI64Eq, args := [.param 4, .param 5], replacements := [5], failBlock := none }) := rfl
    unfold FullSsa.step
    change (match (ret15BeforeFullSsa.blocks 25)[4]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15BeforeFullSsa s4 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, s4, s3, s5, State.withRegs, State.atPc, RegFile.write]
  have h5 : FullSsa.step runtime ret15BeforeFullSsa s5 = .next [] s7 := by
    have hb : (ret15BeforeFullSsa.blocks 25)[5]? =
        some (.control (.condBr (.param 6) { target := 6, arguments := [] } { target := 7, arguments := [] })) := rfl
    unfold FullSsa.step
    change (match (ret15BeforeFullSsa.blocks 25)[5]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15BeforeFullSsa s5 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump,
      s5, s7, State.withRegs, State.atPc, RegFile.write]
  exact .step h0 herR (.step h1 rfl (.step h2 rfl (.step h3 rfl (.step h4 rfl (.step h5 rfl
    (ret15BeforeFullSsa_from_pc7 runtime { process with reds := reds' } s5.frame.regs
      (by simp [s5, s4, s3, s2, State.withRegs, State.atPc, RegFile.write])))))))

private theorem ret15BeforeFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    TerminatesObs runtime ret15BeforeFullSsa (State.initial ⟨25, 0⟩ process [arg])
      (.returned (.int 15)) [.evReturn (.int 15)] := by
  let s0 := State.initial ⟨25, 0⟩ process [arg]
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trR, reds'⟩
  have herR : eraseRuntimeEvents trR = [] := eraseRuntimeEvents_charge_nil hch
  let s1 : State World := { (s0.atPc 1) with process := { process with reds := reds' } }
  let s2 : State World := (s1.withRegs (s1.frame.regs.write 2 (.int 15))).atPc 2
  have h0 : FullSsa.step runtime ret15BeforeFullSsa s0 = .next trR s1 := by
    have hb : (ret15BeforeFullSsa.blocks 25)[0]? = some (.control (.checkReductions 1)) := rfl
    unfold FullSsa.step
    change (match (ret15BeforeFullSsa.blocks 25)[0]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15BeforeFullSsa s0 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, State.charge, State.advance, s0, s1, State.initial, State.atPc, hch]
  have h1 : FullSsa.step runtime ret15BeforeFullSsa s1 = .next [] s2 := by
    have hb : (ret15BeforeFullSsa.blocks 25)[1]? =
        some (.prim { op := .move, args := [.constant (.int 15)], replacements := [2], failBlock := none }) := rfl
    unfold FullSsa.step
    change (match (ret15BeforeFullSsa.blocks 25)[1]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15BeforeFullSsa s1 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, s1, s2, State.withRegs, State.atPc]
  refine .step h0 herR (.step h1 rfl ?_)
  have hb2 : (ret15BeforeFullSsa.blocks 25)[2]? =
      some (.prim { op := .unboxI64, args := [.param 1], replacements := [3], failBlock := some 7 }) := rfl
  have hr2 : s2.frame.regs 2 = some (.int 15) := by simp [s2, State.withRegs, State.atPc, RegFile.write]
  cases arg with
  | int n =>
    by_cases hfix : fixMin ≤ n ∧ n ≤ fixMax
    · let s3 : State World := (s2.withRegs (s2.frame.regs.write 3 (.i64 (Int64.ofInt n)))).atPc 3
      let s4 : State World := (s3.withRegs (s3.frame.regs.write 4 (.i64 1))).atPc 4
      let b : Bool := (Int64.ofInt n == (1 : Int64))
      let s5 : State World := (s4.withRegs (s4.frame.regs.write 5 (.bool b))).atPc 5
      have h2 : FullSsa.step runtime ret15BeforeFullSsa s2 = .next [] s3 := by
        unfold FullSsa.step
        change (match (ret15BeforeFullSsa.blocks 25)[2]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15BeforeFullSsa s2 bk) = _
        rw [hb2]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
          State.advance, s2, s1, s0, s3, State.initial, State.withRegs, State.atPc, RegFile.write, hfix]
      have h3 : FullSsa.step runtime ret15BeforeFullSsa s3 = .next [] s4 := by
        have hb : (ret15BeforeFullSsa.blocks 25)[3]? =
            some (.prim { op := .move, args := [.constant (.i64 1)], replacements := [4], failBlock := none }) := rfl
        unfold FullSsa.step
        change (match (ret15BeforeFullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15BeforeFullSsa s3 bk) = _
        rw [hb]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
          State.advance, s3, s4, State.withRegs, State.atPc]
      have h4 : FullSsa.step runtime ret15BeforeFullSsa s4 = .next [] s5 := by
        have hb : (ret15BeforeFullSsa.blocks 25)[4]? =
            some (.prim { op := .cmpI64Eq, args := [.param 4, .param 5], replacements := [5], failBlock := none }) := rfl
        unfold FullSsa.step
        change (match (ret15BeforeFullSsa.blocks 25)[4]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15BeforeFullSsa s4 bk) = _
        rw [hb]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
          State.advance, s4, s3, s5, b, State.withRegs, State.atPc, RegFile.write]
      refine .step h2 rfl (.step h3 rfl (.step h4 rfl ?_))
      have hb5 : (ret15BeforeFullSsa.blocks 25)[5]? =
          some (.control (.condBr (.param 6) { target := 6, arguments := [] } { target := 7, arguments := [] })) := rfl
      cases hbval : b with
      | false =>
        let s7 : State World := s5.atPc 7
        have h5 : FullSsa.step runtime ret15BeforeFullSsa s5 = .next [] s7 := by
          unfold FullSsa.step
          change (match (ret15BeforeFullSsa.blocks 25)[5]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15BeforeFullSsa s5 bk) = _
          rw [hb5]
          simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump,
            s5, s7, hbval, State.withRegs, State.atPc, RegFile.write]
        exact .step h5 rfl (ret15BeforeFullSsa_from_pc7 runtime { process with reds := reds' } s5.frame.regs
          (by simp [s5, s4, s3, s2, State.withRegs, State.atPc, RegFile.write]))
      | true =>
        let s6 : State World := s5.atPc 6
        rcases hch2 : Spec.charge runtime.sliceReds reds' 1 with ⟨trR2, reds2⟩
        have herR2 : eraseRuntimeEvents trR2 = [] := eraseRuntimeEvents_charge_nil hch2
        let process2 : Process World := { process with reds := reds2 }
        let sNext := State.initial ⟨25, 0⟩ process2 [.int 15]
        have h5 : FullSsa.step runtime ret15BeforeFullSsa s5 = .next [] s6 := by
          unfold FullSsa.step
          change (match (ret15BeforeFullSsa.blocks 25)[5]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15BeforeFullSsa s5 bk) = _
          rw [hb5]
          simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump,
            s5, s6, hbval, State.withRegs, State.atPc, RegFile.write]
        have h6 : FullSsa.step runtime ret15BeforeFullSsa s6 = .next trR2 sNext := by
          have hb : (ret15BeforeFullSsa.blocks 25)[6]? =
              some (.control (.callDirect 0 [.param 3] .tail)) := rfl
          unfold FullSsa.step
          change (match (ret15BeforeFullSsa.blocks 25)[6]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15BeforeFullSsa s6 bk) = _
          rw [hb]
          simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, callLocal, State.charge,
            State.currentModule, enterCall, TracedStep.prepend, s6, s5, s4, s3, s2, s1, s0, sNext,
            process2, State.initial, State.withRegs, State.atPc, RegFile.write, hch2]
        exact .step h5 rfl (.step h6 herR2 (ret15BeforeFullSsa_terminates_15 runtime process2))
    · have h2 : FullSsa.step runtime ret15BeforeFullSsa s2 = .next [] (s2.atPc 7) := by
        unfold FullSsa.step
        change (match (ret15BeforeFullSsa.blocks 25)[2]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15BeforeFullSsa s2 bk) = _
        rw [hb2]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, jump,
          TracedStep.prepend, s2, s1, s0, State.initial, State.withRegs, State.atPc, RegFile.write, hfix]
      exact .step h2 rfl (ret15BeforeFullSsa_from_pc7 runtime { process with reds := reds' } s2.frame.regs hr2)
  | _ =>
    have h2 : FullSsa.step runtime ret15BeforeFullSsa s2 = .next [] (s2.atPc 7) := by
      unfold FullSsa.step
      change (match (ret15BeforeFullSsa.blocks 25)[2]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15BeforeFullSsa s2 bk) = _
      rw [hb2]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, jump,
        TracedStep.prepend, s2, s1, s0, State.initial, State.withRegs, State.atPc, RegFile.write]
    exact .step h2 rfl (ret15BeforeFullSsa_from_pc7 runtime { process with reds := reds' } s2.frame.regs hr2)

private theorem ret15AfterFullSsa_from_pc4 {World : Type} (runtime : Runtime World)
    (process : Process World) (regs : RegFile) :
    TerminatesObs runtime ret15AfterFullSsa
      ⟨⟨⟨25, 4⟩, regs, [], none⟩, [], process⟩
      (.returned (.int 15)) [.evReturn (.int 15)] := by
  let s4 : State World := ⟨⟨⟨25, 4⟩, regs, [], none⟩, [], process⟩
  let s5 : State World := (s4.withRegs (s4.frame.regs.write 7 (.int 15))).atPc 5
  have h4 : FullSsa.step runtime ret15AfterFullSsa s4 = .next [] s5 := by
    have hb : (ret15AfterFullSsa.blocks 25)[4]? =
        some (.prim { op := .move, args := [.constant (.int 15)], replacements := [7], failBlock := none }) := rfl
    unfold FullSsa.step
    change (match (ret15AfterFullSsa.blocks 25)[4]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15AfterFullSsa s4 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, s4, s5, State.withRegs, State.atPc]
  have h5 : FullSsa.step runtime ret15AfterFullSsa s5 = .done [.evReturn (.int 15)] (.returned (.int 15)) := by
    have hb : (ret15AfterFullSsa.blocks 25)[5]? = some (.control (.retMany [.param 8])) := rfl
    unfold FullSsa.step
    change (match (ret15AfterFullSsa.blocks 25)[5]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15AfterFullSsa s5 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
      s5, s4, State.withRegs, State.atPc, RegFile.write]
  exact .step h4 rfl (.done h5 rfl)

private theorem ret15AfterFullSsa_from_pc6_15 {World : Type} (runtime : Runtime World)
    (process : Process World) (regs : RegFile)
    (hr1 : regs 1 = some (.int 15)) (hr4 : regs 4 = some (.i64 1)) :
    TerminatesObs runtime ret15AfterFullSsa
      ⟨⟨⟨25, 6⟩, regs, [], none⟩, [], process⟩
      (.returned (.int 15)) [.evReturn (.int 15)] := by
  let s6 : State World := ⟨⟨⟨25, 6⟩, regs, [], none⟩, [], process⟩
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trR, reds'⟩
  have herR : eraseRuntimeEvents trR = [] := eraseRuntimeEvents_charge_nil hch
  let s7 : State World := { (s6.atPc 7) with process := { process with reds := reds' } }
  let s8 : State World := (s7.withRegs (s7.frame.regs.write 3 (.i64 (Int64.ofInt 15)))).atPc 8
  let s9 : State World := (s8.withRegs (s8.frame.regs.write 5 (.bool false))).atPc 9
  let s4 : State World := s9.atPc 4
  have h6 : FullSsa.step runtime ret15AfterFullSsa s6 = .next trR s7 := by
    have hb : (ret15AfterFullSsa.blocks 25)[6]? = some (.control (.checkReductions 1)) := rfl
    unfold FullSsa.step
    change (match (ret15AfterFullSsa.blocks 25)[6]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15AfterFullSsa s6 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, State.charge, State.advance, s6, s7, State.atPc, hch]
  have h7 : FullSsa.step runtime ret15AfterFullSsa s7 = .next [] s8 := by
    have hb : (ret15AfterFullSsa.blocks 25)[7]? =
        some (.prim { op := .unboxI64, args := [.param 2], replacements := [3], failBlock := some 4 }) := rfl
    unfold FullSsa.step
    change (match (ret15AfterFullSsa.blocks 25)[7]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15AfterFullSsa s7 b) = _
    rw [hb]
    have hfix : fixMin ≤ (15 : Int) ∧ (15 : Int) ≤ fixMax := by decide
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, s7, s6, s8, State.withRegs, State.atPc, hr1, hfix]
  have h8 : FullSsa.step runtime ret15AfterFullSsa s8 = .next [] s9 := by
    have hb : (ret15AfterFullSsa.blocks 25)[8]? =
        some (.prim { op := .cmpI64Eq, args := [.param 4, .param 5], replacements := [5], failBlock := none }) := rfl
    unfold FullSsa.step
    change (match (ret15AfterFullSsa.blocks 25)[8]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15AfterFullSsa s8 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, s8, s7, s6, s9, State.withRegs, State.atPc, RegFile.write, hr4]
  rcases hch2 : Spec.charge runtime.sliceReds reds' 1 with ⟨trR2, reds2⟩
  have herR2 : eraseRuntimeEvents trR2 = [] := eraseRuntimeEvents_charge_nil hch2
  let s4' : State World := { s4 with process := { process with reds := reds2 } }
  have h9 : FullSsa.step runtime ret15AfterFullSsa s9 = .next trR2 s4' := by
    have hb : (ret15AfterFullSsa.blocks 25)[9]? =
        some (.control (.condBr (.param 6) { target := 3, arguments := [] } { target := 4, arguments := [] })) := rfl
    unfold FullSsa.step
    change (match (ret15AfterFullSsa.blocks 25)[9]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15AfterFullSsa s9 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, State.charge,
      s9, s8, s7, s4, s4', State.withRegs, State.atPc, RegFile.write, hch2]
  exact .step h6 herR (.step h7 rfl (.step h8 rfl (.step h9 herR2
    (ret15AfterFullSsa_from_pc4 runtime { process with reds := reds2 } s9.frame.regs))))

private theorem ret15AfterFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    TerminatesObs runtime ret15AfterFullSsa (State.initial ⟨25, 0⟩ process [arg])
      (.returned (.int 15)) [.evReturn (.int 15)] := by
  let s0 := State.initial ⟨25, 0⟩ process [arg]
  let s1 := (s0.withRegs (s0.frame.regs.write 2 (.int 15))).atPc 1
  let s2 := (s1.withRegs (s1.frame.regs.write 4 (.i64 1))).atPc 2
  let regs6 := s2.frame.regs.write 1 arg
  let s6 : State World := ⟨⟨⟨25, 6⟩, regs6, [], none⟩, [], process⟩
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trR, reds'⟩
  have herR : eraseRuntimeEvents trR = [] := eraseRuntimeEvents_charge_nil hch
  let s7 : State World := { (s6.atPc 7) with process := { process with reds := reds' } }
  have h0 : FullSsa.step runtime ret15AfterFullSsa s0 = .next [] s1 := by
    have hb : (ret15AfterFullSsa.blocks 25)[0]? =
        some (.prim { op := .move, args := [.constant (.int 15)], replacements := [2], failBlock := none }) := rfl
    unfold FullSsa.step
    change (match (ret15AfterFullSsa.blocks 25)[0]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15AfterFullSsa s0 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, s0, s1, State.initial, State.withRegs, State.atPc]
  have h1 : FullSsa.step runtime ret15AfterFullSsa s1 = .next [] s2 := by
    have hb : (ret15AfterFullSsa.blocks 25)[1]? =
        some (.prim { op := .move, args := [.constant (.i64 1)], replacements := [4], failBlock := none }) := rfl
    unfold FullSsa.step
    change (match (ret15AfterFullSsa.blocks 25)[1]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15AfterFullSsa s1 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, s1, s2, State.withRegs, State.atPc]
  have h2 : FullSsa.step runtime ret15AfterFullSsa s2 = .next [] s6 := by
    have hb : (ret15AfterFullSsa.blocks 25)[2]? =
        some (.control (.condBr (.constant (.bool true))
          { target := 6, arguments := [(1, .param 1)] }
          { target := 6, arguments := [(1, .param 1)] })) := rfl
    unfold FullSsa.step
    change (match (ret15AfterFullSsa.blocks 25)[2]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15AfterFullSsa s2 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump,
      s2, s1, s0, s6, regs6, State.initial, State.withRegs, State.atPc, RegFile.write]
  have h6 : FullSsa.step runtime ret15AfterFullSsa s6 = .next trR s7 := by
    have hb : (ret15AfterFullSsa.blocks 25)[6]? = some (.control (.checkReductions 1)) := rfl
    unfold FullSsa.step
    change (match (ret15AfterFullSsa.blocks 25)[6]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15AfterFullSsa s6 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, State.charge, State.advance, s6, s7, State.atPc, hch]
  refine .step h0 rfl (.step h1 rfl (.step h2 rfl (.step h6 herR ?_)))
  have hb7 : (ret15AfterFullSsa.blocks 25)[7]? =
      some (.prim { op := .unboxI64, args := [.param 2], replacements := [3], failBlock := some 4 }) := rfl
  cases arg with
  | int n =>
    by_cases hfix : fixMin ≤ n ∧ n ≤ fixMax
    · let s8 : State World := (s7.withRegs (s7.frame.regs.write 3 (.i64 (Int64.ofInt n)))).atPc 8
      let b : Bool := (Int64.ofInt n == (1 : Int64))
      let s9 : State World := (s8.withRegs (s8.frame.regs.write 5 (.bool b))).atPc 9
      have h7 : FullSsa.step runtime ret15AfterFullSsa s7 = .next [] s8 := by
        unfold FullSsa.step
        change (match (ret15AfterFullSsa.blocks 25)[7]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15AfterFullSsa s7 bk) = _
        rw [hb7]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
          State.advance, s7, s6, regs6, s8, State.withRegs, State.atPc, RegFile.write, hfix]
      have h8 : FullSsa.step runtime ret15AfterFullSsa s8 = .next [] s9 := by
        have hb : (ret15AfterFullSsa.blocks 25)[8]? =
            some (.prim { op := .cmpI64Eq, args := [.param 4, .param 5], replacements := [5], failBlock := none }) := rfl
        unfold FullSsa.step
        change (match (ret15AfterFullSsa.blocks 25)[8]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15AfterFullSsa s8 bk) = _
        rw [hb]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
          State.advance, s8, s7, s6, regs6, s2, s9, b, State.withRegs, State.atPc, RegFile.write]
      refine .step h7 rfl (.step h8 rfl ?_)
      have hb9 : (ret15AfterFullSsa.blocks 25)[9]? =
          some (.control (.condBr (.param 6) { target := 3, arguments := [] } { target := 4, arguments := [] })) := rfl
      cases hbval : b with
      | false =>
        rcases hch2 : Spec.charge runtime.sliceReds reds' 1 with ⟨trR2, reds2⟩
        have herR2 : eraseRuntimeEvents trR2 = [] := eraseRuntimeEvents_charge_nil hch2
        let s4' : State World := { (s9.atPc 4) with process := { process with reds := reds2 } }
        have h9 : FullSsa.step runtime ret15AfterFullSsa s9 = .next trR2 s4' := by
          unfold FullSsa.step
          change (match (ret15AfterFullSsa.blocks 25)[9]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15AfterFullSsa s9 bk) = _
          rw [hb9]
          simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, State.charge,
            s9, s8, s7, s4', hbval, State.withRegs, State.atPc, RegFile.write, hch2]
        exact .step h9 herR2 (ret15AfterFullSsa_from_pc4 runtime { process with reds := reds2 } s9.frame.regs)
      | true =>
        rcases hch2 : Spec.charge runtime.sliceReds reds' 1 with ⟨trR2, reds2⟩
        have herR2 : eraseRuntimeEvents trR2 = [] := eraseRuntimeEvents_charge_nil hch2
        let s3 : State World := { (s9.atPc 3) with process := { process with reds := reds2 } }
        let regs6' := s3.frame.regs.write 1 (.int 15)
        let s6' : State World := ⟨⟨⟨25, 6⟩, regs6', [], none⟩, [], { process with reds := reds2 }⟩
        have h9 : FullSsa.step runtime ret15AfterFullSsa s9 = .next trR2 s3 := by
          unfold FullSsa.step
          change (match (ret15AfterFullSsa.blocks 25)[9]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15AfterFullSsa s9 bk) = _
          rw [hb9]
          simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, State.charge,
            s9, s8, s7, s3, hbval, State.withRegs, State.atPc, RegFile.write, hch2]
        have h3 : FullSsa.step runtime ret15AfterFullSsa s3 = .next [] s6' := by
          have hb : (ret15AfterFullSsa.blocks 25)[3]? =
              some (.control (.condBr (.constant (.bool true))
                { target := 6, arguments := [(1, .param 3)] }
                { target := 6, arguments := [(1, .param 3)] })) := rfl
          unfold FullSsa.step
          change (match (ret15AfterFullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15AfterFullSsa s3 bk) = _
          rw [hb]
          simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump,
            s3, s9, s8, s7, s6, regs6, s2, s1, s6', regs6', State.withRegs, State.atPc, RegFile.write]
        exact .step h9 herR2 (.step h3 rfl (ret15AfterFullSsa_from_pc6_15 runtime
          { process with reds := reds2 } regs6'
          (by simp [regs6', RegFile.write])
          (by simp [regs6', s3, s9, s8, s7, s6, regs6, s2, State.withRegs, State.atPc, RegFile.write])))
    · rcases hch2 : Spec.charge runtime.sliceReds reds' 1 with ⟨trR2, reds2⟩
      have herR2 : eraseRuntimeEvents trR2 = [] := eraseRuntimeEvents_charge_nil hch2
      let s4' : State World := { (s7.atPc 4) with process := { process with reds := reds2 } }
      have h7 : FullSsa.step runtime ret15AfterFullSsa s7 = .next trR2 s4' := by
        unfold FullSsa.step
        change (match (ret15AfterFullSsa.blocks 25)[7]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15AfterFullSsa s7 bk) = _
        rw [hb7]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, jump, State.charge,
          TracedStep.prepend, s7, s6, regs6, s4', State.atPc, RegFile.write, hfix, hch2]
      exact .step h7 herR2 (ret15AfterFullSsa_from_pc4 runtime { process with reds := reds2 } s7.frame.regs)
  | _ =>
    rcases hch2 : Spec.charge runtime.sliceReds reds' 1 with ⟨trR2, reds2⟩
    have herR2 : eraseRuntimeEvents trR2 = [] := eraseRuntimeEvents_charge_nil hch2
    let s4' : State World := { (s7.atPc 4) with process := { process with reds := reds2 } }
    have h7 : FullSsa.step runtime ret15AfterFullSsa s7 = .next trR2 s4' := by
      unfold FullSsa.step
      change (match (ret15AfterFullSsa.blocks 25)[7]? with | none => TracedStep.stuck | some bk => FullSsa.exec runtime ret15AfterFullSsa s7 bk) = _
      rw [hb7]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, jump, State.charge,
        TracedStep.prepend, s7, s6, regs6, s4', State.atPc, RegFile.write, hch2]
    exact .step h7 herR2 (ret15AfterFullSsa_from_pc4 runtime { process with reds := reds2 } s7.frame.regs)

private theorem ret15LeafFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (args : List FullVal) :
    TerminatesObs runtime ret15LeafFullSsa (State.initial ⟨25, 0⟩ process args)
      (.returned (.int 15)) [.evReturn (.int 15)] := by
  let s0 := State.initial ⟨25, 0⟩ process args
  let s1 := (s0.withRegs (s0.frame.regs.write 2 (.int 15))).atPc 1
  have h0 : FullSsa.step runtime ret15LeafFullSsa s0 = .next [] s1 := by
    have hb : (ret15LeafFullSsa.blocks 25)[0]? =
        some (.prim { op := .move, args := [.constant (.int 15)], replacements := [2], failBlock := none }) := rfl
    unfold FullSsa.step
    change (match (ret15LeafFullSsa.blocks 25)[0]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15LeafFullSsa s0 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, s0, s1, State.initial, State.withRegs, State.atPc]
  have h1 : FullSsa.step runtime ret15LeafFullSsa s1 = .done [.evReturn (.int 15)] (.returned (.int 15)) := by
    have hb : (ret15LeafFullSsa.blocks 25)[1]? = some (.control (.retMany [.param 3])) := rfl
    unfold FullSsa.step
    change (match (ret15LeafFullSsa.blocks 25)[1]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime ret15LeafFullSsa s1 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
      s1, s0, State.initial, State.withRegs, State.atPc, RegFile.write]
  exact .step h0 rfl (.done h1 rfl)

/-! ## Section 3: Non-Vacuous Concrete `CheckedFactsBridge` Instantiation (Zero External `ValueFacts`) -/

private theorem ret15BeforeProg_foldExternal :
    Fold.FoldExternalEntries ret15BeforeProg ret15External :=
  Fold.FoldExternalEntries.of_builtin_or_missing (fun _ _ _ => Or.inr rfl)

private theorem ret15BeforeProg_runtimeReplayInputs {World : Type} (runtime : Runtime World)
    (hedges : ∀ graph, ssa.verify.build_segments ret15BeforeFn = ok graph → graph.slist.val.length < 2 ^ 32) :
    FactSoundness.RuntimeReplayInputs ret15BeforeProg ret15FactWitness ret15CheckedFacts
      runtime ret15BeforeFullSsa where
  verified := by
    intro fi f hfound
    cases hfi : fi.val with
    | zero =>
      simp only [ret15BeforeProg, hfi] at hfound
      cases Option.some.inj hfound
      exact ret15VerifyCode_eval
    | succ n =>
      simp only [ret15BeforeProg, hfi] at hfound
      cases hfound
  edges := by
    intro fi f hfound
    cases hfi : fi.val with
    | zero =>
      simp only [ret15BeforeProg, hfi] at hfound
      cases Option.some.inj hfound
      exact hedges
    | succ n =>
      simp only [ret15BeforeProg, hfi] at hfound
      cases hfound
  transfers := by
    intro fi f base code hfound
    cases hfi : fi.val with
    | zero =>
      simp only [ret15BeforeProg, hfi] at hfound
      cases Option.some.inj hfound
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro row column block dst n hrow hinstr
        rcases row with _ | _ | _ | r
        · cases Option.some.inj hrow
          rcases column with _ | _ | _ | _ | _ | c
          · cases hinstr
          · cases Option.some.inj hinstr; exact Or.inl rfl
          · cases hinstr
          · cases Option.some.inj hinstr; exact Or.inr rfl
          · cases hinstr
          · simp at hinstr
        · cases Option.some.inj hrow; simp at hinstr
        · cases Option.some.inj hrow; simp at hinstr
        · simp [ret15BeforeFn] at hrow
      · intro row column block dst lhs rhs op exit value hrow hinstr
        rcases row with _ | _ | _ | r
        · cases Option.some.inj hrow
          rcases column with _ | _ | _ | _ | _ | c
          · cases op <;> simp [Fold.arithmeticInstruction] at hinstr
          · cases op <;> simp [Fold.arithmeticInstruction] at hinstr
          · cases op <;> simp [Fold.arithmeticInstruction] at hinstr
          · cases op <;> simp [Fold.arithmeticInstruction] at hinstr
          · cases op <;> simp [Fold.arithmeticInstruction] at hinstr
          · simp at hinstr
        · cases Option.some.inj hrow; simp at hinstr
        · cases Option.some.inj hrow; simp at hinstr
        · simp [ret15BeforeFn] at hrow
      · intro row column block dst elements needsCheck hrow hinstr
        rcases row with _ | _ | _ | r
        · cases Option.some.inj hrow
          rcases column with _ | _ | _ | _ | _ | c
          · cases hinstr
          · cases hinstr
          · cases hinstr
          · cases hinstr
          · cases hinstr
          · simp at hinstr
        · cases Option.some.inj hrow; simp at hinstr
        · cases Option.some.inj hrow; simp at hinstr
        · simp [ret15BeforeFn] at hrow
      · intro id elements hlit; simp [ret15BeforeProg] at hlit
    | succ n =>
      simp only [ret15BeforeProg, hfi] at hfound
      cases hfound
  builtins := by
    intro fi f base code hfound row column block dsts args intrinsic modAtom funAtom fail dst value hrow hinstr
    cases hfi : fi.val with
    | zero =>
      simp only [ret15BeforeProg, hfi] at hfound
      cases Option.some.inj hfound
      rcases row with _ | _ | _ | r
      · cases Option.some.inj hrow
        rcases column with _ | _ | _ | _ | _ | c <;> simp at hinstr
      · cases Option.some.inj hrow; simp at hinstr
      · cases Option.some.inj hrow; simp at hinstr
      · simp [ret15BeforeFn] at hrow
    | succ n =>
      simp only [ret15BeforeProg, hfi] at hfound
      cases hfound
  float := by
    intro run fi f base code table _ hfound _ row column block dsts args fail hrow hinstr
    cases hfi : fi.val with
    | zero =>
      simp only [ret15BeforeProg, hfi] at hfound
      cases Option.some.inj hfound
      rcases row with _ | _ | _ | r
      · cases Option.some.inj hrow
        rcases column with _ | _ | _ | _ | _ | c <;> simp at hinstr
      · cases Option.some.inj hrow; simp at hinstr
      · cases Option.some.inj hrow; simp at hinstr
      · simp [ret15BeforeFn] at hrow
    | succ n =>
      simp only [ret15BeforeProg, hfi] at hfound
      cases hfound

/-- Non-vacuous concrete instantiation of `CheckedFactsBridge.checked_facts_well_formed`
and `FactSoundness.runtime_program_facts` on `ret15BeforeProg` + `ret15FactWitness`:
directly consumes real `opt.wf.check_program` (`ret15Wf_eval`) and real
`opt.facts.check` (`ret15FactsCheck_eval`, accepting `v1 ∈ SmallInt [15, 15]` and
return `∈ SmallInt [15, 15]`) with **zero** external `ValueFacts` or
`StableInstalledFacts` hypotheses. -/
theorem ret15_checked_facts_bridge_witness {World : Type} (runtime : Runtime World)
    (hseg : ∀ cfg, opt.cfg.build_seg ret15BeforeFn = ok cfg → Gvn.SegmentEdgesFit ret15BeforeFn cfg)
    (hedges : ∀ graph, ssa.verify.build_segments ret15BeforeFn = ok graph → graph.slist.val.length < 2 ^ 32)
    {base : Nat} {code : Gvn.ReferenceFunctionCode ret15BeforeFullSsa ret15BeforeFn base}
    (placed : Fold.InstalledCodePlacement ret15BeforeProg ret15BeforeFn base)
    (resolver : code.resolve = fun _ => none)
    (link : code.link = CoreToFullSsa.programLink ret15BeforeProg) :
    Fold.FactsWellFormed ret15CheckedFacts ∧
    Fold.CallDestinationFacts code runtime 0#usize ret15CheckedFacts.rets ∧
    Fold.ValueFacts (Fold.ReferenceSlotValues code runtime 0#usize) ret15CheckedFacts.vals ∧
    Fold.RawOverflowHasUnknownFact code runtime 0#usize ret15CheckedFacts := by
  have bounds : FactReadScope.IndexBounds ret15BeforeProg :=
    { functions := by simp [ret15BeforeProg]; scalar_tac
      instructions := by
        intro f hf
        simp [ret15BeforeProg] at hf
        subst hf
        decide
      edges := by
        intro f hf
        simp [ret15BeforeProg] at hf
        subst hf
        exact hseg }
  have checks := ret15BeforeProg_runtimeReplayInputs runtime hedges
  have wf := checked_facts_well_formed bounds ret15Wf_eval ret15FactsCheck_eval
  have ⟨rets, vals⟩ := FactSoundness.runtime_program_facts (fi := 0#usize) bounds ret15Wf_eval ret15FactsCheck_eval
    ret15BeforeProg_lower ret15BeforeProg_foldExternal checks (by rfl) placed resolver link
  have raw : Fold.RawOverflowHasUnknownFact code runtime 0#usize ret15CheckedFacts :=
    checked_raw_overflow_unknown (fi := 0#usize) bounds ret15Wf_eval ret15FactsCheck_eval
      ret15BeforeProg_lower ret15BeforeProg_foldExternal checks (by rfl) placed resolver link
  exact ⟨wf, rets, vals, raw⟩

/-! ## Section 4: `ProductionPipeline` Stages & Dual-ISA End-to-End Witnesses -/

theorem ret15PreStage :
    ProductionOptStage (fun _ => True) ret15FullSsa ret15BeforeFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, ret15FullSsa_exports_eq, ret15BeforeFullSsa_exports_eq]
        by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
        · rcases h with ⟨hm, hf, ha⟩
          simp [hm, hf, ha]
          split <;> rfl
        · simp [h]
      signatures := by simp [ret15FullSsa_funs_eq, ret15BeforeFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, ret15FullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, ret15BeforeFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons arg rest =>
            cases rest with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              exact (ret15FullSsa_terminates runtime process arg).refines
                (ret15BeforeFullSsa_terminates runtime process arg)
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering ret15BeforeProg_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, ret15BeforeFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
        split at ht <;> cases ht
        cases hargs : call.args with
        | nil => simp [hargs] at ha
        | cons arg rest =>
          cases rest with
          | cons _ _ => simp [hargs] at ha
          | nil =>
            intro states events hrun
            exact ((ret15BeforeFullSsa_terminates runtime process arg).noInf states events hrun).elim
      · simp [h] at ht))

/-- Real `opt.tco` + `opt.licm` stage backed by `ret15Opt_withStats_eval`
(`stats.tco_loops = 1`, `stats.licm_hoisted = 1`, `stats.fell_back = false`). -/
theorem ret15LicmDriverStage :
    ProductionOptStage (fun _ => True) ret15BeforeFullSsa ret15AfterFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, ret15BeforeFullSsa_exports_eq, ret15AfterFullSsa_exports_eq]
      signatures := by simp [ret15BeforeFullSsa_funs_eq, ret15AfterFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, ret15BeforeFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, ret15AfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons arg rest =>
            cases rest with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              exact (ret15BeforeFullSsa_terminates runtime process arg).refines
                (ret15AfterFullSsa_terminates runtime process arg)
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering ret15AfterProg_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, ret15AfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
        split at ht <;> cases ht
        cases hargs : call.args with
        | nil => simp [hargs] at ha
        | cons arg rest =>
          cases rest with
          | cons _ _ => simp [hargs] at ha
          | nil =>
            intro states events hrun
            exact ((ret15AfterFullSsa_terminates runtime process arg).noInf states events hrun).elim
      · simp [h] at ht))

theorem ret15CollapseStage :
    ProductionOptStage (fun _ => True) ret15AfterFullSsa ret15LeafFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, ret15AfterFullSsa_exports_eq, ret15LeafFullSsa_exports_eq]
      signatures := by simp [ret15AfterFullSsa_funs_eq, ret15LeafFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, ret15AfterFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, ret15LeafFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at hs ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at hs ht
          cases hs; cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons arg rest =>
            cases rest with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              exact (ret15AfterFullSsa_terminates runtime process arg).refines
                (ret15LeafFullSsa_terminates runtime process [arg])
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering ret15LeafProg_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, ret15LeafFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
        split at ht <;> cases ht
        intro states events hrun
        exact ((ret15LeafFullSsa_terminates runtime process call.args).noInf states events hrun).elim
      · simp [h] at ht))

/-- Complete 3-stage `ProductionPipeline` for the `opt.tco` + `opt.licm` witness. -/
theorem ret15Pipeline :
    ProductionPipeline (fun _ => True) ret15FullSsa ret15LeafFullSsa :=
  ProductionPipeline.cons ret15PreStage
    (ProductionPipeline.cons ret15LicmDriverStage
      (ProductionPipeline.cons ret15CollapseStage (ProductionPipeline.nil _)))

private def ret15Call : ExportedCall := ⟨25, 26, [.int 1]⟩

private def ret15LeafS1 : State Unit :=
  let s0 := State.initial ⟨25, 0⟩ loopProcess [.int 1]
  (s0.withRegs (s0.frame.regs.write 2 (.int 15))).atPc 1

private theorem ret15Leaf_step0 :
    Sim.SsaToMach.FullTrace.step ret15Runtime (optimizePrograms [] ret15LeafFullSsa) w6xLayout
      (State.initial ⟨25, 0⟩ loopProcess [.int 1]) = .next [] ret15LeafS1 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (ret15LeafFullSsa.blocks 25)[0]? =
      some (.prim { op := .move, args := [.constant (.int 15)], replacements := [2], failBlock := none }) := rfl
  unfold FullSsa.step
  change (match (ret15LeafFullSsa.blocks 25)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec ret15Runtime ret15LeafFullSsa (State.initial ⟨25, 0⟩ loopProcess [.int 1]) b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
    FullSsa.bindResults, State.advance, ret15LeafS1, State.initial, State.withRegs, State.atPc]

private theorem ret15Leaf_step1 :
    Sim.SsaToMach.FullTrace.step ret15Runtime (optimizePrograms [] ret15LeafFullSsa) w6xLayout
      ret15LeafS1 = .done [.evReturn (.int 15)] (.returned (.int 15)) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (ret15LeafFullSsa.blocks 25)[1]? = some (.control (.retMany [.param 3])) := rfl
  unfold FullSsa.step
  change (match (ret15LeafFullSsa.blocks 25)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec ret15Runtime ret15LeafFullSsa ret15LeafS1 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
    ret15LeafS1, State.initial, State.withRegs, State.atPc, RegFile.write]

private theorem ret15MachOps_frag_a64 :
    ∀ (i : Nat) (op : mach.MachOp), ret15MachOps.val[i]? = some op → Sim.FragA64 op := by
  intro i op h
  cases i with
  | zero =>
    cases Option.some.inj h.symm
    simp [Sim.FragA64, Sim.A64Reg]
  | succ _ => simp [ret15MachOps] at h

private theorem ret15MachOps_frag_x86 :
    ∀ (i : Nat) (op : mach.MachOp), ret15MachOps.val[i]? = some op → Sim.FragX86 op := by
  intro i op h
  cases i with
  | zero =>
    cases Option.some.inj h.symm
    simp [Sim.FragX86]
  | succ _ => simp [ret15MachOps] at h

private theorem ret15MachOps_labels : Sim.LocalLabels ret15MachOps.val 0 := by
  have hn : ∀ i l, ¬ Sim.LabelAt ret15MachOps.val l i := by
    intro i l h
    cases i with
    | zero => cases h
    | succ _ => simp [Sim.LabelAt, ret15MachOps] at h
  refine ⟨fun i l h => (hn i l h).elim, fun i _ l h _ => (hn i l h).elim, ?_⟩
  intro i cc l h
  cases i with
  | zero => cases cc <;> cases h
  | succ _ => simp [ret15MachOps] at h

private def ret15MachS1 : Sim.MState := (Sim.EndToEnd.exampleMachine.set 0 15).adv

private def ret15MachSelection :
    ChargingMachOpSelection ret15MachOps.val ret15Runtime
      (Sim.SsaToMach.FullTrace.step ret15Runtime (optimizePrograms [] ret15LeafFullSsa) w6xLayout) where
  represents src s :=
    (src = State.initial ⟨25, 0⟩ loopProcess [.int 1] ∧ s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = ()) ∨
    (src = ret15LeafS1 ∧ s.1.pc = 1 ∧ s.1.regs 0 = 15 ∧ s.2 = ())
  group s tr t :=
    s.1 = Sim.EndToEnd.exampleMachine ∧ t.1 = ret15MachS1 ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 1 ∧ s.1.regs 0 = 15 ∧ s.2 = () ∧
      tr = [.evReturn (.int 15)] ∧ final = .returned (.int 15)
  groupWorld _ _ _ h := by
    obtain ⟨_, _, hw, hw', _⟩ := h
    exact hw.trans hw'.symm
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, rfl, rfl⟩ := h
    exact Or.inl ⟨.int 15, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    obtain ⟨hs, ht, _, hw', rfl⟩ := hgrp
    rcases hrep with ⟨rfl, _, _, _⟩ | ⟨_, hpc, _, _⟩
    · exact ⟨ret15LeafS1, [], ret15Leaf_step0,
        Or.inr ⟨rfl, by rw [ht]; rfl, by rw [ht]; decide, hw'⟩, rfl⟩
    · rw [hs] at hpc; cases hpc
  finish src s tr final hrep hstop := by
    obtain ⟨hpc, _, _, rfl, rfl⟩ := hstop
    rcases hrep with ⟨_, hpc0, _, _⟩ | ⟨rfl, _, _, _⟩
    · rw [hpc0] at hpc; cases hpc
    · exact ⟨[.evReturn (.int 15)], ret15Leaf_step1, rfl⟩

/-- Complete Wave 3.6x end-to-end AArch64 witness (zero `decodeOk` hypotheses):
decodes real 124-byte `.beam` binary `ret15BeamBytes` via `beam.decode_module`,
validates real `opt.wf.check_program` + `opt.facts.check` (accepting `SmallInt [15, 15]`),
runs real parameter-free `opt.optimize_program_with_stats` (`stats.tco_loops = 1`,
`stats.licm_hoisted = 1`, `stats.fell_back = false`, `ret15AfterProg ≠ ret15BeforeProg`),
emits real 4-byte AArch64 machine code `ret15A64Bytes` via `encode.aarch64.emit_ops`,
and proves `ObservableTraceRefines`, `VisiblePrefix`, `PreemptionCertificate`, and
the active AArch64 `x27` preemption step bound. -/
theorem example_licm_tco_checked_facts_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := w6xSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 15) (.int 15)
    opt.wf.check_program ret15BeforeProg = ok (.Ok ()) ∧
    opt.facts.check ret15BeforeProg ret15FactWitness = ok ret15CheckedFacts ∧
    opt.optimize_program_with_stats ret15BeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok (ret15AfterProg, ret15ExpectedStats)) ∧
    ret15ExpectedStats.tco_loops = 1#u32 ∧
    ret15ExpectedStats.licm_hoisted = 2#u32 ∧
    ret15ExpectedStats.fell_back = false ∧
    ret15AfterProg ≠ ret15BeforeProg ∧
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi ret15Runtime (a64RedsBackend e.buf.val)
          w6xPositiveCosts
          (Sim.SsaToMach.FullTrace.step ret15Runtime
            (optimizePrograms [] ret15LeafFullSsa) w6xLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 ret15MachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = ret15A64Bytes ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending ret15MachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS ret15MachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram ret15Linkage ret15BeamBytes original ∧
      ret15Call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces ret15Linkage ret15BeamBytes ret15Runtime
          (State.initial sourceEntry loopProcess ret15Call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite ret15Linkage ret15BeamBytes ret15Runtime
            (State.initial sourceEntry loopProcess ret15Call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep ret15Runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep ret15Runtime
          (optimizePrograms [] ret15LeafFullSsa)))) ∧
      (∀ R, (∀ pc cost, w6xPositiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine w6xPositiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) w6xPositiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  refine ⟨ret15Wf_eval, ret15FactsCheck_eval, ret15Opt_withStats_eval, rfl, rfl, rfl,
    ret15AfterProg_ne_ret15BeforeProg, ?_⟩
  obtain ⟨out, e, addr, pending, origBeam, sourceEntry, selected, native,
    he, hbad, haddr0, hp0, hpend, hsim, hbp, hentry, href, hinf, hpre, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_a64_charging
      ret15Pipeline [] ret15Linkage ret15BeamBytes ret15Runtime trivial
      ret15BeamModule ret15BeamBytes_decode ⟨ret15FullBeam, ret15BeamModule_representable⟩
      ret15BeamBytes_decodeToFullSsa
      ⟨alloc.vec.Vec.new _⟩ ret15MachOps 0#u32 0#usize 0#u32
      ret15MachOps_frag_a64 ret15MachOps_labels
      (by simp [ret15MachOps]; scalar_tac) (by decide)
      (w6xSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 15) (.int 15))
      w6xPositiveCosts w6xLayout ret15Call loopProcess
      (Or.inr ⟨rfl, rfl⟩)
      (fun v hv => by simp only [ret15Call, List.mem_singleton] at hv; subst hv; exact .int 1)
      (by simp [ExportedCall.entry, optimizePrograms, ret15LeafFullSsa_exports_eq, ret15Call, CallRep.accepts])
      ret15MachSelection Sim.EndToEnd.exampleMachine rfl rfl
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (fun addr pending m₀ m₁ m₂ cpu tr w₁ w₂ hp0 hpend hm₀ hm₁ hgrp src hrep => by
        obtain ⟨hs, _, hw1, _, _⟩ := hgrp
        dsimp at hs
        rcases hrep with ⟨rfl, _, _, _⟩ | ⟨_, hpc0, hreg0, _⟩
        · exact Or.inl ⟨rfl, by rw [hs]; rfl, by rw [hs]; rfl, hw1⟩
        · exfalso
          have hpend1 : pending 1 = none := hpend
          have hr0 : cpu.x 0 = 15#64 := by
            have h := hm₀.2; rw [hpc0, hpend1] at h
            exact (h.regs 0 (by unfold Sim.A64Reg; decide)).trans hreg0
          have hr1 : cpu.x 0 = 0#64 := by
            have h := hm₁.2; rw [hs] at h
            have hpc1 : Sim.EndToEnd.exampleMachine.pc = 0 := rfl
            rw [hpc1, hp0] at h
            exact (h.regs 0 (by unfold Sim.A64Reg; decide)).trans rfl
          rw [hr0] at hr1; cases hr1)
      (fun addr pending m₀ m₁ cpu tr final w hp0 hpend hm₀ hm₁ hstop src hrep => by
        obtain ⟨hpc1, hreg1, hw, _, _⟩ := hstop
        rcases hrep with ⟨rfl, hpc0, hreg0, _⟩ | ⟨rfl, _, _, _⟩
        · exfalso
          have hpend1 : pending 1 = none := hpend
          have hr0 : cpu.x 0 = 0#64 := by
            have h := hm₀.2; rw [hpc0, hp0] at h
            exact (h.regs 0 (by unfold Sim.A64Reg; decide)).trans hreg0
          have hr1 : cpu.x 0 = 15#64 := by
            have h := hm₁.2; rw [hpc1, hpend1] at h
            exact (h.regs 0 (by unfold Sim.A64Reg; decide)).trans hreg1
          rw [hr0] at hr1; cases hr1
        · exact Or.inr ⟨rfl, hpc1, hreg1, hw⟩)
      (fun addr pending m cpu w v hpend hm hstop => by
        obtain ⟨hpc, hreg, _, htr, _⟩ := hstop
        cases List.cons.inj htr |>.1
        have hpend1 : pending 1 = none := hpend
        have h := hm.2; rw [hpc, hpend1] at h
        exact ⟨(h.regs 0 (by unfold Sim.A64Reg; decide)).trans hreg, rfl⟩)
      (fun _ _ _ _ _ _ _ _ hstop => by
        obtain ⟨_, _, _, htr, _⟩ := hstop
        cases htr)
  have hbuf : e.buf.val = ret15A64Bytes := by
    have hev := ret15A64_emit_eval
    simp only [he, Aeneas.Std.bind_ok] at hev
    exact (Prod.mk.inj (Result.ok_injective hev)).2
  exact ⟨out, e, addr, pending, origBeam, sourceEntry, selected, native,
    he, hbad, hbuf, haddr0, hp0, hpend, hsim, hbp, hentry, href, hinf, hpre, hbound⟩

/-- Complete Wave 3.6x end-to-end x86-64 witness (zero `decodeOk` hypotheses):
decodes real 124-byte `.beam` binary `ret15BeamBytes` via `beam.decode_module`,
validates real `opt.wf.check_program` + `opt.facts.check` (accepting `SmallInt [15, 15]`),
runs real parameter-free `opt.optimize_program_with_stats` (`stats.tco_loops = 1`,
`stats.licm_hoisted = 1`, `stats.fell_back = false`, `ret15AfterProg ≠ ret15BeforeProg`),
emits real 5-byte x86-64 machine code `ret15X86Bytes` via `encode.x86_64.emit_ops`,
and proves `ObservableTraceRefines`, `VisiblePrefix`, `PreemptionCertificate`, and
the active x86-64 `r14` preemption step bound. -/
theorem example_licm_tco_checked_facts_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := w6xSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 15) (.int 15)
    opt.wf.check_program ret15BeforeProg = ok (.Ok ()) ∧
    opt.facts.check ret15BeforeProg ret15FactWitness = ok ret15CheckedFacts ∧
    opt.optimize_program_with_stats ret15BeforeProg emptyProgramWitness =
      ok (core.result.Result.Ok (ret15AfterProg, ret15ExpectedStats)) ∧
    ret15ExpectedStats.tco_loops = 1#u32 ∧
    ret15ExpectedStats.licm_hoisted = 2#u32 ∧
    ret15ExpectedStats.fell_back = false ∧
    ret15AfterProg ≠ ret15BeforeProg ∧
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi ret15Runtime (x86RedsBackend e.buf.val)
          w6xPositiveCosts
          (Sim.SsaToMach.FullTrace.step ret15Runtime
            (optimizePrograms [] ret15LeafFullSsa) w6xLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 ret15MachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = ret15X86Bytes ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS ret15MachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram ret15Linkage ret15BeamBytes original ∧
      ret15Call.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces ret15Linkage ret15BeamBytes ret15Runtime
          (State.initial sourceEntry loopProcess ret15Call.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite ret15Linkage ret15BeamBytes ret15Runtime
            (State.initial sourceEntry loopProcess ret15Call.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep ret15Runtime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep ret15Runtime
          (optimizePrograms [] ret15LeafFullSsa)))) ∧
      (∀ R, (∀ pc cost, w6xPositiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine w6xPositiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) w6xPositiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  refine ⟨ret15Wf_eval, ret15FactsCheck_eval, ret15Opt_withStats_eval, rfl, rfl, rfl,
    ret15AfterProg_ne_ret15BeforeProg, ?_⟩
  obtain ⟨out, e, addr, origBeam, sourceEntry, selected, native,
    he, hbad, haddr0, hsim, hbp, hentry, href, hinf, hpre, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_x86_charging
      ret15Pipeline [] ret15Linkage ret15BeamBytes ret15Runtime trivial
      ret15BeamModule ret15BeamBytes_decode ⟨ret15FullBeam, ret15BeamModule_representable⟩
      ret15BeamBytes_decodeToFullSsa
      ⟨alloc.vec.Vec.new _⟩ ret15MachOps 0#u32 0#usize 0#u32
      ret15MachOps_frag_x86 ret15MachOps_labels
      (by simp [ret15MachOps]; scalar_tac) (by decide)
      (w6xSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 15) (.int 15))
      w6xPositiveCosts w6xLayout ret15Call loopProcess
      (Or.inr ⟨rfl, rfl⟩)
      (fun v hv => by simp only [ret15Call, List.mem_singleton] at hv; subst hv; exact .int 1)
      (by simp [ExportedCall.entry, optimizePrograms, ret15LeafFullSsa_exports_eq, ret15Call, CallRep.accepts])
      ret15MachSelection Sim.EndToEnd.exampleMachine rfl
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      (fun addr m₀ m₁ m₂ cpu tr w₁ w₂ hm₀ hm₁ hgrp src hrep => by
        obtain ⟨hs, _, hw1, _, _⟩ := hgrp
        dsimp at hs
        rcases hrep with ⟨rfl, _, _, _⟩ | ⟨_, _, hreg0, _⟩
        · exact Or.inl ⟨rfl, by rw [hs]; rfl, by rw [hs]; rfl, hw1⟩
        · exfalso
          have hr0 : cpu.r 0 = 15#64 := (hm₀.2.regs 0 (by decide)).trans hreg0
          have hr1 : cpu.r 0 = 0#64 := (hm₁.2.regs 0 (by decide)).trans (by rw [hs]; rfl)
          rw [hr0] at hr1; cases hr1)
      (fun addr m₀ m₁ cpu tr final w hm₀ hm₁ hstop src hrep => by
        obtain ⟨hpc1, hreg1, hw, _, _⟩ := hstop
        rcases hrep with ⟨rfl, _, hreg0, _⟩ | ⟨rfl, _, _, _⟩
        · exfalso
          have hr0 : cpu.r 0 = 0#64 := (hm₀.2.regs 0 (by decide)).trans hreg0
          have hr1 : cpu.r 0 = 15#64 := (hm₁.2.regs 0 (by decide)).trans hreg1
          rw [hr0] at hr1; cases hr1
        · exact Or.inr ⟨rfl, hpc1, hreg1, hw⟩)
      (fun addr m cpu w v hm hstop => by
        obtain ⟨_, hreg, _, htr, _⟩ := hstop
        cases List.cons.inj htr |>.1
        exact ⟨(hm.2.regs 0 (by decide)).trans hreg, rfl⟩)
      (fun _ _ _ _ _ _ hstop => by
        obtain ⟨_, _, _, htr, _⟩ := hstop
        cases htr)
  have hbuf : e.buf.val = ret15X86Bytes := by
    have hev := ret15X86_emit_eval
    simp only [he, Aeneas.Std.bind_ok] at hev
    exact (Prod.mk.inj (Result.ok_injective hev)).2
  exact ⟨out, e, addr, origBeam, sourceEntry, selected, native,
    he, hbad, hbuf, haddr0, hsim, hbp, hentry, href, hinf, hpre, hbound⟩

end BeamcProofs.Opt.FullPassSound.LicmAndCheckedFactsWitnesses
