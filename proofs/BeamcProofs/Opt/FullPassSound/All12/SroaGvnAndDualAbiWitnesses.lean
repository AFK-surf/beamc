import BeamcProofs.Opt.FullPassSound.All12.SroaGvnCbv
import BeamcProofs.Opt.FullPassSound.All12.DualAbiUnboxCbv

namespace BeamcProofs.Opt.FullPassSound.SroaGvnAndDualAbiWitnesses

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
open BeamcProofs.Opt.FullPassSound.SroaGvnCbv
open BeamcProofs.Opt.FullPassSound.DualAbiUnboxCbv

/-! # Wave 3.6w: Production `sroa` + `gvn` & `dualabi` + `unbox` End-to-End Dual-ISA Witnesses

Constructs two zero-`decodeOk`-hypothesis, real-`.beam`-to-emitted-machine-code
end-to-end dual-ISA witnesses routed through the real parameter-free
Aeneas-extracted top-level optimizer `opt.optimize_program_with_stats`:

1. **Part 1 — `opt.sroa` + `opt.gvn` (`sroaGvnBeamBytes`, 184 bytes)**:
   - Decodes a real 2-function `.beam` binary (`m:main/1` calling `m:pair/1`,
     unpacking `{X, 15}` via `get_tuple_element`, computing duplicate `X + 15`
     and summing `(X + 15) + (X + 15)`) directly via `beam.decode_module`
     (`cbv`, zero decode hypotheses).
   - Evaluates real parameter-free `opt.optimize_program_with_stats` via `cbv` on
     `sroaBeforeProg` + `sroaGvnWitness`, proving `stats.sroa_sites = 1#u32`,
     `stats.gvn_removed = 1#u32`, `stats.fell_back = false`, and
     `sroaAfterProg ≠ sroaBeforeProg`.
   - Proves full-input semantic refinement (`P := fun _ => True`, covering both
     normal numeric returns and `badarith` exits) and lowers to real emitted
     AArch64 (60 bytes) and x86-64 (63 bytes) arithmetic machine code with
     `ObservableTraceRefines`, `VisiblePrefix`, `PreemptionCertificate`, and
     active `x27`/`r14` preemption bounds.

2. **Part 2 — `opt.dualabi` + `opt.unbox` (`incBeamBytes`, 136 bytes)**:
   - Decodes a real `.beam` binary (`m:inc/1` computing `X + 15`) directly via
     `beam.decode_module` (`cbv`, zero decode hypotheses).
   - Evaluates real parameter-free `opt.optimize_program_with_stats` via `cbv` on
     `incBeforeProg` + `incWitness`, proving `stats.dual_abi = 1#u32`,
     `stats.unboxed = 1#u32`, `stats.fell_back = false`, and
     `incAfterProg ≠ incBeforeProg`.
   - Proves full-input semantic refinement (`P := fun _ => True`, covering BOTH
     the fixnum unboxed `I64` fast path via `UnboxI64 -> UnboxedWorker -> BoxI64`
     AND the generic boxed fallback path for bignums, floats, and `badarith`
     inputs) and lowers to real emitted AArch64 (60 bytes) and x86-64 (63 bytes)
     arithmetic machine code with `ObservableTraceRefines`, `VisiblePrefix`,
     `PreemptionCertificate`, and active `x27`/`r14` preemption bounds. -/

/-! ## Common Helpers -/

/-- Unified termination + observable-trace + no-infinite-run summary for a
deterministic finite `FullSsa` execution. -/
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

private theorem eraseYields_charge_nil {World : Type} (runtime : Runtime World) (st : State World) :
    eraseYields (st.charge runtime 1).1 = [] := by
  simp only [State.charge, Spec.charge]
  split <;> rfl

private def w6wSingleReturnAbi {Machine : Type} (done : Machine → Prop) (v : FullVal) :
    EventABI Machine Unit :=
  { definingModule := fun _ => 25
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun _ _ => False
    returnAt := fun s val => done s ∧ val = v
    otherEvent := fun _ _ _ _ _ => False }

private def w6wLayout : Sim.SsaToMach.FullTrace.Placement where
  place _ n := .gpr n
  slot _ l := match l with | .gpr n => some n | _ => none
  recover _ _ := rfl

private def w6wPositiveCosts : Nat → Option Nat := fun _ => some 1

private def sroaRuntime : Runtime Unit :=
  { identityRuntime with atoms := { erlang := 28, loadNif := 30 } }

private def incRuntime : Runtime Unit :=
  { identityRuntime with atoms := { erlang := 27, loadNif := 29 } }

/-- Pigeonhole helper for `A64FusedMatch`: a pending move modifies at most one
register, so at least two of `{0, 1, 2}` match `cpu.x` directly. -/
private theorem a64_regsAt_avoid (p : Sim.A64PendingMove) (m : Sim.MState) (cpu : Sim.A64St)
    (h : Sim.A64RegsAt p m cpu) :
    ∃ d : Nat, ∀ r < 3, r ≠ d → cpu.x r = m.regs r := by
  cases p with
  | none =>
    refine ⟨3, fun r hr _ => ?_⟩
    exact h.regs r (by unfold Sim.A64Reg; omega)
  | some p =>
    rcases p with ⟨d, a⟩
    obtain ⟨before, hrel, rfl⟩ := h
    refine ⟨d.val, fun r hr hne => ?_⟩
    have hreg := hrel.regs r (by unfold Sim.A64Reg; omega)
    simpa [Sim.MState.set, hne] using hreg

/-- If two `MState`s both match the same `A64St` under arbitrary pending moves
and hold uniform values `v₀` and `v₁` across `{r0, r1, r2}`, then `v₀ = v₁`. -/
private theorem a64_regs_triple_eq {p₀ p₁ : Sim.A64PendingMove} {m₀ m₁ : Sim.MState}
    {cpu : Sim.A64St} {v₀ v₁ : BitVec 64}
    (h₀ : Sim.A64RegsAt p₀ m₀ cpu) (h₁ : Sim.A64RegsAt p₁ m₁ cpu)
    (hm₀ : m₀.regs 0 = v₀ ∧ m₀.regs 1 = v₀ ∧ m₀.regs 2 = v₀)
    (hm₁ : m₁.regs 0 = v₁ ∧ m₁.regs 1 = v₁ ∧ m₁.regs 2 = v₁) :
    v₀ = v₁ := by
  obtain ⟨d₀, hd₀⟩ := a64_regsAt_avoid p₀ m₀ cpu h₀
  obtain ⟨d₁, hd₁⟩ := a64_regsAt_avoid p₁ m₁ cpu h₁
  by_cases h0 : 0 ≠ d₀ ∧ 0 ≠ d₁
  · exact (hm₀.1.symm.trans ((hd₀ 0 (by omega) h0.1).symm.trans (hd₁ 0 (by omega) h0.2))).trans hm₁.1
  · by_cases h1 : 1 ≠ d₀ ∧ 1 ≠ d₁
    · exact (hm₀.2.1.symm.trans ((hd₀ 1 (by omega) h1.1).symm.trans (hd₁ 1 (by omega) h1.2))).trans hm₁.2.1
    · have h2 : 2 ≠ d₀ ∧ 2 ≠ d₁ := by omega
      exact (hm₀.2.2.symm.trans ((hd₀ 2 (by omega) h2.1).symm.trans (hd₁ 2 (by omega) h2.2))).trans hm₁.2.2

private def stepMovRI (m : Sim.MState) (d : U8) (imm : U64) : Sim.MState :=
  (m.set d.val imm.bv).adv

private def stepAddRI (m : Sim.MState) (d : U8) (imm : I32) : Sim.MState :=
  ((m.set d.val (Sim.aluVal .Add (m.regs d.val) (imm.bv.signExtend 64))).setFlags
    (Sim.aluFlags .Add (m.regs d.val) (imm.bv.signExtend 64))).adv

private def tripleMov (m : Sim.MState) (imm : U64) : Sim.MState :=
  stepMovRI (stepMovRI (stepMovRI m 0#u8 imm) 1#u8 imm) 2#u8 imm

private def tripleAdd (m : Sim.MState) (imm : I32) : Sim.MState :=
  stepAddRI (stepAddRI (stepAddRI m 0#u8 imm) 1#u8 imm) 2#u8 imm

private theorem mach_star_tripleMov {ops : List mach.MachOp} {m : Sim.MState} {imm : U64}
    (h0 : ops[m.pc]? = some (.MovRI 0#u8 imm))
    (h1 : ops[m.pc + 1]? = some (.MovRI 1#u8 imm))
    (h2 : ops[m.pc + 2]? = some (.MovRI 2#u8 imm)) :
    Mach.Star (Sim.machLTS ops) m [] (tripleMov m imm) := by
  have st0 : (Sim.machLTS ops).step m none (stepMovRI m 0#u8 imm) :=
    ⟨rfl, Sim.MachStep.movRI h0 (by unfold Sim.IsGpr; decide)⟩
  have st1 : (Sim.machLTS ops).step (stepMovRI m 0#u8 imm) none
      (stepMovRI (stepMovRI m 0#u8 imm) 1#u8 imm) :=
    ⟨rfl, Sim.MachStep.movRI (by simpa [stepMovRI, Sim.MState.adv, Sim.MState.set] using h1)
      (by unfold Sim.IsGpr; decide)⟩
  have st2 : (Sim.machLTS ops).step (stepMovRI (stepMovRI m 0#u8 imm) 1#u8 imm) none
      (tripleMov m imm) :=
    ⟨rfl, Sim.MachStep.movRI (by simpa [stepMovRI, Sim.MState.adv, Sim.MState.set, Nat.add_assoc] using h2)
      (by unfold Sim.IsGpr; decide)⟩
  exact Mach.Star.step st0 (Mach.Star.step st1 (Mach.Star.step st2 (Mach.Star.refl _)))

private theorem mach_star_tripleAdd {ops : List mach.MachOp} {m : Sim.MState} {imm : I32}
    (h0 : ops[m.pc]? = some (.AluRI .Add 0#u8 imm))
    (h1 : ops[m.pc + 1]? = some (.AluRI .Add 1#u8 imm))
    (h2 : ops[m.pc + 2]? = some (.AluRI .Add 2#u8 imm)) :
    Mach.Star (Sim.machLTS ops) m [] (tripleAdd m imm) := by
  have st0 : (Sim.machLTS ops).step m none (stepAddRI m 0#u8 imm) :=
    ⟨rfl, Sim.MachStep.aluRI h0 (by unfold Sim.IsGpr; decide)⟩
  have st1 : (Sim.machLTS ops).step (stepAddRI m 0#u8 imm) none
      (stepAddRI (stepAddRI m 0#u8 imm) 1#u8 imm) :=
    ⟨rfl, Sim.MachStep.aluRI (by simpa [stepAddRI, Sim.MState.adv, Sim.MState.set, Sim.MState.setFlags] using h1)
      (by unfold Sim.IsGpr; decide)⟩
  have st2 : (Sim.machLTS ops).step (stepAddRI (stepAddRI m 0#u8 imm) 1#u8 imm) none
      (tripleAdd m imm) :=
    ⟨rfl, Sim.MachStep.aluRI (by simpa [stepAddRI, Sim.MState.adv, Sim.MState.set, Sim.MState.setFlags, Nat.add_assoc] using h2)
      (by unfold Sim.IsGpr; decide)⟩
  exact Mach.Star.step st0 (Mach.Star.step st1 (Mach.Star.step st2 (Mach.Star.refl _)))

/-- `Prim.add.eval` on two arguments either succeeds with one value or fails with `badarith`. -/
private theorem prim_eval_add_cases {World : Type} (runtime : Runtime World)
    (caller : Nat) (process : Process World) (a b : FullVal) :
    (∃ v, Prim.add.eval runtime caller process [a, b] = .values [v] process []) ∨
    (Prim.add.eval runtime caller process [a, b] = .failed ⟨.error, .atom atomBadarith, .nil⟩ process []) := by
  cases a <;> cases b <;> simp only [Prim.eval]
  all_goals first
    | exact Or.inl ⟨_, rfl⟩
    | exact Or.inr rfl

private theorem prim_eval_add_process_irrel {World : Type} (runtime : Runtime World)
    (caller : Nat) (p1 p2 : Process World) (a b : FullVal) :
    (∀ v, Prim.add.eval runtime caller p1 [a, b] = .values [v] p1 [] →
      Prim.add.eval runtime caller p2 [a, b] = .values [v] p2 []) ∧
    (∀ e, Prim.add.eval runtime caller p1 [a, b] = .failed e p1 [] →
      Prim.add.eval runtime caller p2 [a, b] = .failed e p2 []) := by
  constructor
  · intro v h
    exact Prim.replay_numbered_success .add rfl runtime caller p1 p2 [a, b] [v] h
  · intro e h
    rcases prim_eval_add_cases runtime caller p1 a b with ⟨v, hv⟩ | hbad1
    · rw [hv] at h; cases h
    · rw [hbad1] at h
      injection h with he
      subst he
      rcases prim_eval_add_cases runtime caller p2 a b with ⟨v, hv⟩ | hbad2
      · have hcontra := Prim.replay_numbered_success .add rfl runtime caller p2 p1 [a, b] [v] hv
        rw [hbad1] at hcontra; cases hcontra
      · exact hbad2

/-- Canonical observable outcome of `m:main/1` (`(arg + 15) + (arg + 15)`) on any `arg`. -/
private def sroaOutcome {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) : Final × Trace :=
  match Prim.add.eval runtime 25 process [arg, .int 15] with
  | .values [v1] _ _ =>
    match Prim.add.eval runtime 25 process [v1, v1] with
    | .values [v2] _ _ => (.returned v2, [.evReturn v2])
    | .failed e _ _ => (.exited e, [.evExit e])
    | _ => (.exited ⟨.error, .atom 6, .nil⟩, [.evExit ⟨.error, .atom 6, .nil⟩])
  | .failed e _ _ => (.exited e, [.evExit e])
  | _ => (.exited ⟨.error, .atom 6, .nil⟩, [.evExit ⟨.error, .atom 6, .nil⟩])

/-! ## Section 1: Part 1 — Production `opt.sroa` + `opt.gvn` Dual-ISA Witness -/

def sroaFullBeam : FullBeam.Program :=
  (projectModule sroaLinkage sroaGvnBeamModule []).get (by rfl)

theorem sroaGvnBeamModule_representable :
    DecodedModuleRefines sroaLinkage sroaGvnBeamModule sroaFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule sroaLinkage sroaGvnBeamModule literals)) = ok (some sroaFullBeam)
  simp only [bind_tc_eq, bind_ok]
  exact congrArg ok (Option.some_get _).symm

def sroaFullSsa : FullSsa.Program := compile sroaFullBeam

theorem sroaGvnBeamBytes_decodeToFullSsa :
    decodeToFullSsa sroaLinkage sroaGvnBeamBytes = ok (.Ok (some sroaFullSsa)) :=
  Sim.BeamToSsa.decodeToFullSsa_of_byteProgram
    ⟨sroaGvnBeamModule, sroaGvnBeamBytes_decode, sroaGvnBeamModule_representable⟩

def sroaBeforeFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program sroaBeforeProg (fun _ _ _ => .undefined)).get (by rfl)

theorem sroaBeforeProg_lower :
    CoreToFullSsa.program sroaBeforeProg (fun _ _ _ => .undefined) = some sroaBeforeFullSsa :=
  (Option.some_get _).symm

def sroaAfterFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program sroaAfterProg (fun _ _ _ => .undefined)).get (by rfl)

theorem sroaAfterProg_lower :
    CoreToFullSsa.program sroaAfterProg (fun _ _ _ => .undefined) = some sroaAfterFullSsa :=
  (Option.some_get _).symm

private theorem sroaFullBeam_exports (m n a : Nat) :
    sroaFullBeam.exports m n a =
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

private theorem sroaFullSsa_exports_eq (m n a : Nat) :
    sroaFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 2 else .undefined :=
  sroaFullBeam_exports m n a

private theorem sroaBeforeFullSsa_exports_eq (m n a : Nat) :
    sroaBeforeFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined := by
  by_cases hcond : m = 25 ∧ n = 26 ∧ a = 1
  · rcases hcond with ⟨rfl, rfl, rfl⟩; rfl
  · change (match [(25#u32, 26#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined
    simp [hcond]

private theorem sroaAfterFullSsa_exports_eq (m n a : Nat) :
    sroaAfterFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined := by
  by_cases hcond : m = 25 ∧ n = 26 ∧ a = 1
  · rcases hcond with ⟨rfl, rfl, rfl⟩; rfl
  · change (match [(25#u32, 26#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined
    simp [hcond]

private theorem sroaFullSsa_funs_eq : sroaFullSsa.funs = fun _ _ => none := by
  funext m i
  change (if m = 25 then ([] : List (Nat × LocalFunEntry)).lookup i else none) = none
  split <;> rfl

private theorem sroaBeforeFullSsa_funs_eq : sroaBeforeFullSsa.funs = fun _ _ => none := by
  funext m i
  rcases i with _ | _ | i
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [sroaMainBeforeFn, sroaPairBeforeFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [sroaMainBeforeFn, hm]
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [sroaMainBeforeFn, sroaPairBeforeFn][1]?
        if f.id.val ≠ 1 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [sroaPairBeforeFn, hm]
  · rfl

private theorem sroaAfterFullSsa_funs_eq : sroaAfterFullSsa.funs = fun _ _ => none := by
  funext m i
  rcases i with _ | _ | _ | i
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [sroaMainAfterFn, sroaPairWrapperFn, sroaPairWorkerFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [sroaMainAfterFn, sroaMainBeforeFn, hm]
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [sroaMainAfterFn, sroaPairWrapperFn, sroaPairWorkerFn][1]?
        if f.id.val ≠ 1 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [sroaPairWrapperFn, sroaPairBeforeFn, hm]
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [sroaMainAfterFn, sroaPairWrapperFn, sroaPairWorkerFn][2]?
        if f.id.val ≠ 2 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [sroaPairWorkerFn, hm]
  · rfl

private theorem sroaFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    TerminatesObs runtime sroaFullSsa (State.initial ⟨25, 2⟩ process [arg])
      (sroaOutcome runtime process arg).1 (sroaOutcome runtime process arg).2 := by
  have hb2 : (sroaFullSsa.blocks 25)[2]? = some (.control (.branch 3)) := by cbv
  have hb3 : (sroaFullSsa.blocks 25)[3]? =
      some (.control (.callDirect 12 [.param 1] (.keep 0))) := by cbv
  have hb4 : (sroaFullSsa.blocks 25)[4]? =
      some (.prim { op := .tupleGet 0, args := [.param 1], replacements := [1], failBlock := none }) := by cbv
  have hb5 : (sroaFullSsa.blocks 25)[5]? =
      some (.prim { op := .tupleGet 1, args := [.param 1], replacements := [2], failBlock := none }) := by cbv
  have hb6 : (sroaFullSsa.blocks 25)[6]? =
      some (.prim { op := .add, args := [.param 2, .param 3], replacements := [3], failBlock := none }) := by cbv
  have hb7 : (sroaFullSsa.blocks 25)[7]? =
      some (.prim { op := .add, args := [.param 2, .param 3], replacements := [4], failBlock := none }) := by cbv
  have hb8 : (sroaFullSsa.blocks 25)[8]? =
      some (.prim { op := .add, args := [.param 4, .param 5], replacements := [0], failBlock := none }) := by cbv
  have hb9 : (sroaFullSsa.blocks 25)[9]? = some (.control (.ret (.param 1))) := by cbv
  have hb12 : (sroaFullSsa.blocks 25)[12]? = some (.control (.branch 13)) := by cbv
  have hb13 : (sroaFullSsa.blocks 25)[13]? =
      some (.prim { op := .makeTuple, args := [.param 1, .constant (.int 15)], replacements := [0], failBlock := none }) := by cbv
  have hb14 : (sroaFullSsa.blocks 25)[14]? = some (.control (.ret (.param 1))) := by cbv
  let s0 := State.initial ⟨25, 2⟩ process [arg]
  let s1 := s0.atPc 3
  have hs0 : FullSsa.step runtime sroaFullSsa s0 = .next [] s1 := by
    unfold FullSsa.step
    change (match (sroaFullSsa.blocks 25)[2]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaFullSsa s0 b) = _
    rw [hb2]; simp [FullSsa.exec, FullSsa.execTerm, jump, s0, s1, State.initial, State.atPc]
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trCall, reds'⟩
  have her : eraseRuntimeEvents trCall = [] := eraseRuntimeEvents_charge_nil hch
  let s1c : State World := { s1 with process := { s1.process with reds := reds' } }
  let k : FullMachine.Continuation := ⟨s1c.advance.frame, 0, none⟩
  let s2 : State World := ⟨⟨⟨25, 12⟩, fun reg => ([arg] : List FullVal)[reg]?, [], none⟩, [k], s1c.process⟩
  have hs1 : FullSsa.step runtime sroaFullSsa s1 = .next trCall s2 := by
    unfold FullSsa.step
    change (match (sroaFullSsa.blocks 25)[3]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaFullSsa s1 b) = _
    rw [hb3]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, callLocal, State.charge,
      State.currentModule, enterCall, s1, s0, State.initial, State.atPc, hch, s2, s1c, k,
      TracedStep.prepend]
  let s3 := s2.atPc 13
  have hs2 : FullSsa.step runtime sroaFullSsa s2 = .next [] s3 := by
    unfold FullSsa.step
    change (match (sroaFullSsa.blocks 25)[12]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaFullSsa s2 b) = _
    rw [hb12]; simp [FullSsa.exec, FullSsa.execTerm, jump, s2, s3, State.atPc]
  let tup := FullVal.tuple [arg, .int 15]
  let s4 := (s3.withRegs (s3.frame.regs.write 0 tup)).atPc 14
  have hs3 : FullSsa.step runtime sroaFullSsa s3 = .next [] s4 := by
    unfold FullSsa.step
    change (match (sroaFullSsa.blocks 25)[13]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaFullSsa s3 b) = _
    rw [hb13]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, s3, s2, s4, tup, State.atPc, State.withRegs]
  let s5 : State World := ⟨{ k.frame with regs := k.frame.regs.write 0 tup }, [], s4.process⟩
  have hkpt : k.frame.point = ⟨25, 4⟩ := rfl
  have hs4 : FullSsa.step runtime sroaFullSsa s4 = .next [] s5 := by
    unfold FullSsa.step
    change (match (sroaFullSsa.blocks 25)[14]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaFullSsa s4 b) = _
    rw [hb14]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValue, returnValues,
      RegFile.writeMany, s4, s3, s2, s5, k, State.atPc, State.withRegs, RegFile.write]
  let s6 := (s5.withRegs (s5.frame.regs.write 1 arg)).atPc 5
  have hs5 : FullSsa.step runtime sroaFullSsa s5 = .next [] s6 := by
    unfold FullSsa.step
    change (match (sroaFullSsa.blocks 25)[4]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaFullSsa s5 b) = _
    rw [hb4]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, s5, s6, tup, hkpt, State.withRegs, State.atPc, RegFile.write]
  let s7 := (s6.withRegs (s6.frame.regs.write 2 (.int 15))).atPc 6
  have hs6 : FullSsa.step runtime sroaFullSsa s6 = .next [] s7 := by
    unfold FullSsa.step
    change (match (sroaFullSsa.blocks 25)[5]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaFullSsa s6 b) = _
    rw [hb5]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, s6, s5, s7, tup, hkpt, State.withRegs, State.atPc, RegFile.write]
  refine .step hs0 rfl (.step hs1 her (.step hs2 rfl (.step hs3 rfl (.step hs4 rfl (.step hs5 rfl (.step hs6 rfl ?_))))))
  rcases prim_eval_add_cases runtime 25 process arg (.int 15) with ⟨v1, h1⟩ | h1
  · have h1' := (prim_eval_add_process_irrel runtime 25 process s1c.process arg (.int 15)).1 v1 h1
    let s8 := (s7.withRegs (s7.frame.regs.write 3 v1)).atPc 7
    have hs7 : FullSsa.step runtime sroaFullSsa s7 = .next [] s8 := by
      unfold FullSsa.step
      change (match (sroaFullSsa.blocks 25)[6]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaFullSsa s7 b) = _
      rw [hb6]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, FullSsa.bindResults,
        State.advance, State.currentModule, s7, s6, s5, s4, s3, s2, s8, hkpt, State.withRegs,
        State.atPc, RegFile.write, h1']
    let s9 := (s8.withRegs (s8.frame.regs.write 4 v1)).atPc 8
    have hs8 : FullSsa.step runtime sroaFullSsa s8 = .next [] s9 := by
      unfold FullSsa.step
      change (match (sroaFullSsa.blocks 25)[7]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaFullSsa s8 b) = _
      rw [hb7]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, FullSsa.bindResults,
        State.advance, State.currentModule, s8, s7, s6, s5, s4, s3, s2, s9, hkpt, State.withRegs,
        State.atPc, RegFile.write, h1']
    refine .step hs7 rfl (.step hs8 rfl ?_)
    rcases prim_eval_add_cases runtime 25 process v1 v1 with ⟨v2, h2⟩ | h2
    · have h2' := (prim_eval_add_process_irrel runtime 25 process s1c.process v1 v1).1 v2 h2
      let s10 := (s9.withRegs (s9.frame.regs.write 0 v2)).atPc 9
      have hs9 : FullSsa.step runtime sroaFullSsa s9 = .next [] s10 := by
        unfold FullSsa.step
        change (match (sroaFullSsa.blocks 25)[8]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaFullSsa s9 b) = _
        rw [hb8]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, FullSsa.bindResults,
          State.advance, State.currentModule, s9, s8, s7, s6, s5, s4, s3, s2, s10, hkpt,
          State.withRegs, State.atPc, RegFile.write, h2']
      have hs10 : FullSsa.step runtime sroaFullSsa s10 = .done [.evReturn v2] (.returned v2) := by
        unfold FullSsa.step
        change (match (sroaFullSsa.blocks 25)[9]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaFullSsa s10 b) = _
        rw [hb9]
        simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValue, returnValues,
          s10, s9, s8, s7, s6, s5, State.withRegs, State.atPc, RegFile.write]
      have hout : sroaOutcome runtime process arg = (.returned v2, [.evReturn v2]) := by
        simp [sroaOutcome, h1, h2]
      rw [hout]
      exact .step hs9 rfl (.done hs10 rfl)
    · have h2' := (prim_eval_add_process_irrel runtime 25 process s1c.process v1 v1).2 _ h2
      have hs9 : FullSsa.step runtime sroaFullSsa s9 =
          .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩] (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
        unfold FullSsa.step
        change (match (sroaFullSsa.blocks 25)[8]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaFullSsa s9 b) = _
        rw [hb8]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.raise, unwind,
          TracedStep.prepend, State.currentModule, s9, s8, s7, s6, s5, s4, s3, s2, hkpt,
          State.withRegs, State.atPc, RegFile.write, h2']
        have hhandlers : k.frame.handlers = [] := rfl
        simp [hhandlers]
      have hout : sroaOutcome runtime process arg =
          (.exited ⟨.error, .atom atomBadarith, .nil⟩, [.evExit ⟨.error, .atom atomBadarith, .nil⟩]) := by
        simp [sroaOutcome, h1, h2]
      rw [hout]
      exact .done hs9 rfl
  · have h1' := (prim_eval_add_process_irrel runtime 25 process s1c.process arg (.int 15)).2 _ h1
    have hs7 : FullSsa.step runtime sroaFullSsa s7 =
        .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩] (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
      unfold FullSsa.step
      change (match (sroaFullSsa.blocks 25)[6]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaFullSsa s7 b) = _
      rw [hb6]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.raise, unwind,
        TracedStep.prepend, State.currentModule, s7, s6, s5, s4, s3, s2, hkpt,
        State.withRegs, State.atPc, RegFile.write, h1']
      have hhandlers : k.frame.handlers = [] := rfl
      simp [hhandlers]
    have hout : sroaOutcome runtime process arg =
        (.exited ⟨.error, .atom atomBadarith, .nil⟩, [.evExit ⟨.error, .atom atomBadarith, .nil⟩]) := by
      simp [sroaOutcome, h1]
    rw [hout]
    exact .done hs7 rfl

private theorem sroaBeforeFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    TerminatesObs runtime sroaBeforeFullSsa (State.initial ⟨25, 0⟩ process [arg])
      (sroaOutcome runtime process arg).1 (sroaOutcome runtime process arg).2 := by
  have hb0 : (sroaBeforeFullSsa.blocks 25)[0]? =
      some (.control (.callDirect 7 [.param 1] (.keepMany [2]))) := rfl
  have hb1 : (sroaBeforeFullSsa.blocks 25)[1]? =
      some (.prim { op := .tupleGet 0, args := [.param 3], replacements := [3], failBlock := none }) := rfl
  have hb2 : (sroaBeforeFullSsa.blocks 25)[2]? =
      some (.prim { op := .tupleGet 1, args := [.param 3], replacements := [4], failBlock := none }) := rfl
  have hb3 : (sroaBeforeFullSsa.blocks 25)[3]? =
      some (.prim { op := .add, args := [.param 4, .param 5], replacements := [5], failBlock := none }) := rfl
  have hb4 : (sroaBeforeFullSsa.blocks 25)[4]? =
      some (.prim { op := .add, args := [.param 4, .param 5], replacements := [6], failBlock := none }) := rfl
  have hb5 : (sroaBeforeFullSsa.blocks 25)[5]? =
      some (.prim { op := .add, args := [.param 6, .param 7], replacements := [7], failBlock := none }) := rfl
  have hb6 : (sroaBeforeFullSsa.blocks 25)[6]? = some (.control (.retMany [.param 8])) := rfl
  have hb7 : (sroaBeforeFullSsa.blocks 25)[7]? =
      some (.prim { op := .move, args := [.constant (.int 15)], replacements := [2], failBlock := none }) := rfl
  have hb8 : (sroaBeforeFullSsa.blocks 25)[8]? =
      some (.prim { op := .makeTuple, args := [.param 1, .param 3], replacements := [3], failBlock := none }) := rfl
  have hb9 : (sroaBeforeFullSsa.blocks 25)[9]? = some (.control (.retMany [.param 4])) := rfl
  let s0 := State.initial ⟨25, 0⟩ process [arg]
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trCall, reds'⟩
  have her : eraseRuntimeEvents trCall = [] := eraseRuntimeEvents_charge_nil hch
  let s0c : State World := { s0 with process := { s0.process with reds := reds' } }
  let k : FullMachine.Continuation := ⟨s0c.advance.frame, 0, some [2]⟩
  let b1 : State World := ⟨⟨⟨25, 7⟩, fun reg => ([arg] : List FullVal)[reg]?, [], none⟩, [k], s0c.process⟩
  have hs0 : FullSsa.step runtime sroaBeforeFullSsa s0 = .next trCall b1 := by
    unfold FullSsa.step
    change (match (sroaBeforeFullSsa.blocks 25)[0]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaBeforeFullSsa s0 b) = _
    rw [hb0]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, callLocal, State.charge,
      State.currentModule, enterCall, s0, State.initial, hch, b1, s0c, k, TracedStep.prepend]
  let b2 := (b1.withRegs (b1.frame.regs.write 2 (.int 15))).atPc 8
  have hs1 : FullSsa.step runtime sroaBeforeFullSsa b1 = .next [] b2 := by
    unfold FullSsa.step
    change (match (sroaBeforeFullSsa.blocks 25)[7]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaBeforeFullSsa b1 b) = _
    rw [hb7]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, b1, b2, State.withRegs, State.atPc]
  let tup := FullVal.tuple [arg, .int 15]
  let b3 := (b2.withRegs (b2.frame.regs.write 3 tup)).atPc 9
  have hs2 : FullSsa.step runtime sroaBeforeFullSsa b2 = .next [] b3 := by
    unfold FullSsa.step
    change (match (sroaBeforeFullSsa.blocks 25)[8]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaBeforeFullSsa b2 b) = _
    rw [hb8]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, b2, b1, b3, tup, State.withRegs, State.atPc, RegFile.write]
  let b4 : State World := ⟨{ k.frame with regs := k.frame.regs.write 2 tup }, [], b3.process⟩
  have hkpt : k.frame.point = ⟨25, 1⟩ := rfl
  have hs3 : FullSsa.step runtime sroaBeforeFullSsa b3 = .next [] b4 := by
    unfold FullSsa.step
    change (match (sroaBeforeFullSsa.blocks 25)[9]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaBeforeFullSsa b3 b) = _
    rw [hb9]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues, RegFile.writeMany,
      b3, b2, b1, b4, k, State.withRegs, State.atPc, RegFile.write]
  let b5 := (b4.withRegs (b4.frame.regs.write 3 arg)).atPc 2
  have hs4 : FullSsa.step runtime sroaBeforeFullSsa b4 = .next [] b5 := by
    unfold FullSsa.step
    change (match (sroaBeforeFullSsa.blocks 25)[1]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaBeforeFullSsa b4 b) = _
    rw [hb1]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, b4, b5, tup, hkpt, State.withRegs, State.atPc, RegFile.write]
  let b6 := (b5.withRegs (b5.frame.regs.write 4 (.int 15))).atPc 3
  have hs5 : FullSsa.step runtime sroaBeforeFullSsa b5 = .next [] b6 := by
    unfold FullSsa.step
    change (match (sroaBeforeFullSsa.blocks 25)[2]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaBeforeFullSsa b5 b) = _
    rw [hb2]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, b5, b4, b6, tup, hkpt, State.withRegs, State.atPc, RegFile.write]
  refine .step hs0 her (.step hs1 rfl (.step hs2 rfl (.step hs3 rfl (.step hs4 rfl (.step hs5 rfl ?_)))))
  rcases prim_eval_add_cases runtime 25 process arg (.int 15) with ⟨v1, h1⟩ | h1
  · have h1' := (prim_eval_add_process_irrel runtime 25 process s0c.process arg (.int 15)).1 v1 h1
    let b7 := (b6.withRegs (b6.frame.regs.write 5 v1)).atPc 4
    have hs6 : FullSsa.step runtime sroaBeforeFullSsa b6 = .next [] b7 := by
      unfold FullSsa.step
      change (match (sroaBeforeFullSsa.blocks 25)[3]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaBeforeFullSsa b6 b) = _
      rw [hb3]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, FullSsa.bindResults,
        State.advance, State.currentModule, b6, b5, b4, b3, b2, b1, b7, hkpt, State.withRegs,
        State.atPc, RegFile.write, h1']
    let b8 := (b7.withRegs (b7.frame.regs.write 6 v1)).atPc 5
    have hs7 : FullSsa.step runtime sroaBeforeFullSsa b7 = .next [] b8 := by
      unfold FullSsa.step
      change (match (sroaBeforeFullSsa.blocks 25)[4]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaBeforeFullSsa b7 b) = _
      rw [hb4]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, FullSsa.bindResults,
        State.advance, State.currentModule, b7, b6, b5, b4, b3, b2, b1, b8, hkpt, State.withRegs,
        State.atPc, RegFile.write, h1']
    refine .step hs6 rfl (.step hs7 rfl ?_)
    rcases prim_eval_add_cases runtime 25 process v1 v1 with ⟨v2, h2⟩ | h2
    · have h2' := (prim_eval_add_process_irrel runtime 25 process s0c.process v1 v1).1 v2 h2
      let b9 := (b8.withRegs (b8.frame.regs.write 7 v2)).atPc 6
      have hs8 : FullSsa.step runtime sroaBeforeFullSsa b8 = .next [] b9 := by
        unfold FullSsa.step
        change (match (sroaBeforeFullSsa.blocks 25)[5]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaBeforeFullSsa b8 b) = _
        rw [hb5]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, FullSsa.bindResults,
          State.advance, State.currentModule, b8, b7, b6, b5, b4, b3, b2, b1, b9, hkpt,
          State.withRegs, State.atPc, RegFile.write, h2']
      have hs9 : FullSsa.step runtime sroaBeforeFullSsa b9 = .done [.evReturn v2] (.returned v2) := by
        unfold FullSsa.step
        change (match (sroaBeforeFullSsa.blocks 25)[6]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaBeforeFullSsa b9 b) = _
        rw [hb6]
        simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
          b9, b8, b7, b6, b5, b4, State.withRegs, State.atPc, RegFile.write]
      have hout : sroaOutcome runtime process arg = (.returned v2, [.evReturn v2]) := by
        simp [sroaOutcome, h1, h2]
      rw [hout]
      exact .step hs8 rfl (.done hs9 rfl)
    · have h2' := (prim_eval_add_process_irrel runtime 25 process s0c.process v1 v1).2 _ h2
      have hs8 : FullSsa.step runtime sroaBeforeFullSsa b8 =
          .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩] (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
        unfold FullSsa.step
        change (match (sroaBeforeFullSsa.blocks 25)[5]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaBeforeFullSsa b8 b) = _
        rw [hb5]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.raise, unwind,
          TracedStep.prepend, State.currentModule, b8, b7, b6, b5, b4, b3, b2, b1, hkpt,
          State.withRegs, State.atPc, RegFile.write, h2']
        have hhandlers : k.frame.handlers = [] := rfl
        simp [hhandlers]
      have hout : sroaOutcome runtime process arg =
          (.exited ⟨.error, .atom atomBadarith, .nil⟩, [.evExit ⟨.error, .atom atomBadarith, .nil⟩]) := by
        simp [sroaOutcome, h1, h2]
      rw [hout]
      exact .done hs8 rfl
  · have h1' := (prim_eval_add_process_irrel runtime 25 process s0c.process arg (.int 15)).2 _ h1
    have hs6 : FullSsa.step runtime sroaBeforeFullSsa b6 =
        .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩] (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
      unfold FullSsa.step
      change (match (sroaBeforeFullSsa.blocks 25)[3]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaBeforeFullSsa b6 b) = _
      rw [hb3]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.raise, unwind,
        TracedStep.prepend, State.currentModule, b6, b5, b4, b3, b2, b1, hkpt,
        State.withRegs, State.atPc, RegFile.write, h1']
      have hhandlers : k.frame.handlers = [] := rfl
      simp [hhandlers]
    have hout : sroaOutcome runtime process arg =
        (.exited ⟨.error, .atom atomBadarith, .nil⟩, [.evExit ⟨.error, .atom atomBadarith, .nil⟩]) := by
      simp [sroaOutcome, h1]
    rw [hout]
    exact .done hs6 rfl

private theorem sroaAfterFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) (hacc : CallRep.term.accepts arg = true) :
    TerminatesObs runtime sroaAfterFullSsa (State.initial ⟨25, 0⟩ process [arg])
      (sroaOutcome runtime process arg).1 (sroaOutcome runtime process arg).2 := by
  have hb0 : (sroaAfterFullSsa.blocks 25)[0]? =
      some (.control (.callWorker 8 [.term] [.param 1] (.keepMany [8, 9]))) := rfl
  have hb1 : (sroaAfterFullSsa.blocks 25)[1]? =
      some (.prim { op := .add, args := [.param 9, .param 10], replacements := [5], failBlock := none }) := rfl
  have hb2 : (sroaAfterFullSsa.blocks 25)[2]? =
      some (.prim { op := .add, args := [.param 6, .param 6], replacements := [7], failBlock := none }) := rfl
  have hb3 : (sroaAfterFullSsa.blocks 25)[3]? = some (.control (.retMany [.param 8])) := rfl
  have hb8 : (sroaAfterFullSsa.blocks 25)[8]? =
      some (.prim { op := .move, args := [.constant (.int 15)], replacements := [2], failBlock := none }) := rfl
  have hb9 : (sroaAfterFullSsa.blocks 25)[9]? = some (.control (.retMany [.param 1, .param 3])) := rfl
  let s0 := State.initial ⟨25, 0⟩ process [arg]
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trCall, reds'⟩
  have her : eraseRuntimeEvents trCall = [] := eraseRuntimeEvents_charge_nil hch
  let s0c : State World := { s0 with process := { s0.process with reds := reds' } }
  let k : FullMachine.Continuation := ⟨s0c.advance.frame, 0, some [8, 9]⟩
  let a1 : State World := ⟨⟨⟨25, 8⟩, fun reg => ([arg] : List FullVal)[reg]?, [], none⟩, [k], s0c.process⟩
  have hs0 : FullSsa.step runtime sroaAfterFullSsa s0 = .next trCall a1 := by
    unfold FullSsa.step
    change (match (sroaAfterFullSsa.blocks 25)[0]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaAfterFullSsa s0 b) = _
    rw [hb0]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, callLocal, State.charge,
      State.currentModule, enterCall, CallRep.acceptsAll, hacc, s0, State.initial, hch, a1, s0c, k,
      TracedStep.prepend]
  let a2 := (a1.withRegs (a1.frame.regs.write 2 (.int 15))).atPc 9
  have hs1 : FullSsa.step runtime sroaAfterFullSsa a1 = .next [] a2 := by
    unfold FullSsa.step
    change (match (sroaAfterFullSsa.blocks 25)[8]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaAfterFullSsa a1 b) = _
    rw [hb8]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, a1, a2, State.withRegs, State.atPc]
  let a3 : State World :=
    ⟨{ k.frame with regs := (k.frame.regs.write 8 arg).write 9 (.int 15) }, [], a2.process⟩
  have hkpt : k.frame.point = ⟨25, 1⟩ := rfl
  have hs2 : FullSsa.step runtime sroaAfterFullSsa a2 = .next [] a3 := by
    unfold FullSsa.step
    change (match (sroaAfterFullSsa.blocks 25)[9]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaAfterFullSsa a2 b) = _
    rw [hb9]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues, RegFile.writeMany,
      a2, a1, a3, k, State.withRegs, State.atPc, RegFile.write]
  refine .step hs0 her (.step hs1 rfl (.step hs2 rfl ?_))
  rcases prim_eval_add_cases runtime 25 process arg (.int 15) with ⟨v1, h1⟩ | h1
  · have h1' := (prim_eval_add_process_irrel runtime 25 process s0c.process arg (.int 15)).1 v1 h1
    let a4 := (a3.withRegs (a3.frame.regs.write 5 v1)).atPc 2
    have hs3 : FullSsa.step runtime sroaAfterFullSsa a3 = .next [] a4 := by
      unfold FullSsa.step
      change (match (sroaAfterFullSsa.blocks 25)[1]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaAfterFullSsa a3 b) = _
      rw [hb1]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, FullSsa.bindResults,
        State.advance, State.currentModule, a3, a2, a1, a4, hkpt, State.withRegs, State.atPc,
        RegFile.write, h1']
    refine .step hs3 rfl ?_
    rcases prim_eval_add_cases runtime 25 process v1 v1 with ⟨v2, h2⟩ | h2
    · have h2' := (prim_eval_add_process_irrel runtime 25 process s0c.process v1 v1).1 v2 h2
      let a5 := (a4.withRegs (a4.frame.regs.write 7 v2)).atPc 3
      have hs4 : FullSsa.step runtime sroaAfterFullSsa a4 = .next [] a5 := by
        unfold FullSsa.step
        change (match (sroaAfterFullSsa.blocks 25)[2]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaAfterFullSsa a4 b) = _
        rw [hb2]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, FullSsa.bindResults,
          State.advance, State.currentModule, a4, a3, a2, a1, a5, hkpt, State.withRegs, State.atPc,
          RegFile.write, h2']
      have hs5 : FullSsa.step runtime sroaAfterFullSsa a5 = .done [.evReturn v2] (.returned v2) := by
        unfold FullSsa.step
        change (match (sroaAfterFullSsa.blocks 25)[3]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaAfterFullSsa a5 b) = _
        rw [hb3]
        simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
          a5, a4, a3, State.withRegs, State.atPc, RegFile.write]
      have hout : sroaOutcome runtime process arg = (.returned v2, [.evReturn v2]) := by
        simp [sroaOutcome, h1, h2]
      rw [hout]
      exact .step hs4 rfl (.done hs5 rfl)
    · have h2' := (prim_eval_add_process_irrel runtime 25 process s0c.process v1 v1).2 _ h2
      have hs4 : FullSsa.step runtime sroaAfterFullSsa a4 =
          .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩] (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
        unfold FullSsa.step
        change (match (sroaAfterFullSsa.blocks 25)[2]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaAfterFullSsa a4 b) = _
        rw [hb2]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.raise, unwind,
          TracedStep.prepend, State.currentModule, a4, a3, a2, a1, hkpt, State.withRegs,
          State.atPc, RegFile.write, h2']
        have hhandlers : k.frame.handlers = [] := rfl
        simp [hhandlers]
      have hout : sroaOutcome runtime process arg =
          (.exited ⟨.error, .atom atomBadarith, .nil⟩, [.evExit ⟨.error, .atom atomBadarith, .nil⟩]) := by
        simp [sroaOutcome, h1, h2]
      rw [hout]
      exact .done hs4 rfl
  · have h1' := (prim_eval_add_process_irrel runtime 25 process s0c.process arg (.int 15)).2 _ h1
    have hs3 : FullSsa.step runtime sroaAfterFullSsa a3 =
        .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩] (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
      unfold FullSsa.step
      change (match (sroaAfterFullSsa.blocks 25)[1]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime sroaAfterFullSsa a3 b) = _
      rw [hb1]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.raise, unwind,
        TracedStep.prepend, State.currentModule, a3, a2, a1, hkpt, State.withRegs,
        State.atPc, RegFile.write, h1']
      have hhandlers : k.frame.handlers = [] := rfl
      simp [hhandlers]
    have hout : sroaOutcome runtime process arg =
        (.exited ⟨.error, .atom atomBadarith, .nil⟩, [.evExit ⟨.error, .atom atomBadarith, .nil⟩]) := by
      simp [sroaOutcome, h1]
    rw [hout]
    exact .done hs3 rfl

/-- Stage 1 (SROA+GVN): lifted `sroaFullSsa` → `sroaBeforeFullSsa`. -/
theorem sroaPreStage :
    ProductionOptStage (fun _ => True) sroaFullSsa sroaBeforeFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, sroaFullSsa_exports_eq, sroaBeforeFullSsa_exports_eq]
        by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
        · rcases h with ⟨hm, hf, ha⟩
          simp [hm, hf, ha]
          split <;> rfl
        · simp [h]
      signatures := by simp [sroaFullSsa_funs_eq, sroaBeforeFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, sroaFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, sroaBeforeFullSsa_exports_eq] at ht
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
              exact (sroaFullSsa_terminates runtime process arg).refines
                (sroaBeforeFullSsa_terminates runtime process arg)
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering sroaBeforeProg_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, sroaBeforeFullSsa_exports_eq] at ht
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
            exact ((sroaBeforeFullSsa_terminates runtime process arg).noInf states events hrun).elim
      · simp [h] at ht))

/-- Stage 2 (SROA+GVN): real parameter-free `opt.optimize_program_with_stats`
(`sroaGvnOpt_withStats_eval`, `stats.sroa_sites = 1`, `stats.gvn_removed = 1`,
`stats.fell_back = false`) transforming `sroaBeforeFullSsa` into `sroaAfterFullSsa`. -/
theorem sroaDriverStage :
    ProductionOptStage (fun _ => True) sroaBeforeFullSsa sroaAfterFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, sroaBeforeFullSsa_exports_eq, sroaAfterFullSsa_exports_eq]
      signatures := by simp [sroaBeforeFullSsa_funs_eq, sroaAfterFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, sroaBeforeFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, sroaAfterFullSsa_exports_eq] at ht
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
              have haccArg : CallRep.term.accepts arg = true := by simpa [hargs] using hacc
              exact (sroaBeforeFullSsa_terminates runtime process arg).refines
                (sroaAfterFullSsa_terminates runtime process arg haccArg)
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering sroaAfterProg_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, sroaAfterFullSsa_exports_eq] at ht
      by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
      · rcases h with ⟨hm, hf, ha⟩
        simp only [hm, hf, ha, and_self, ↓reduceIte] at ht
        by_cases hacc : call.args.all CallRep.term.accepts = true
        · simp only [hacc, ↓reduceIte] at ht
          cases ht
          cases hargs : call.args with
          | nil => simp [hargs] at ha
          | cons arg rest =>
            cases rest with
            | cons _ _ => simp [hargs] at ha
            | nil =>
              have haccArg : CallRep.term.accepts arg = true := by simpa [hargs] using hacc
              intro states events hrun
              exact ((sroaAfterFullSsa_terminates runtime process arg haccArg).noInf states events hrun).elim
        · simp [hacc] at ht
      · simp [h] at ht))

/-- Complete 2-stage production pipeline for the `sroa` + `gvn` witness. -/
theorem sroaPipeline :
    ProductionPipeline (fun _ => True) sroaFullSsa sroaAfterFullSsa :=
  ProductionPipeline.cons sroaPreStage (ProductionPipeline.cons sroaDriverStage (ProductionPipeline.nil _))

private def sroaCall : ExportedCall := ⟨25, 26, [.int 10]⟩

private def sroaS0 : State Unit := State.initial ⟨25, 0⟩ loopProcess [.int 10]
private def sroaS0c : State Unit := (sroaS0.charge sroaRuntime 1).2
private def sroaK : FullMachine.Continuation := ⟨sroaS0c.advance.frame, 0, some [8, 9]⟩
private def sroaS1 : State Unit :=
  ⟨⟨⟨25, 8⟩, fun reg => ([FullVal.int 10] : List FullVal)[reg]?, [], none⟩, [sroaK], sroaS0c.process⟩
private def sroaS2 : State Unit := (sroaS1.withRegs (sroaS1.frame.regs.write 2 (.int 15))).atPc 9
private def sroaS3 : State Unit :=
  ⟨{ sroaK.frame with regs := (sroaK.frame.regs.write 8 (.int 10)).write 9 (.int 15) }, [], sroaS2.process⟩
private def sroaS4 : State Unit := (sroaS3.withRegs (sroaS3.frame.regs.write 5 (.int 25))).atPc 2
private def sroaS5 : State Unit := (sroaS4.withRegs (sroaS4.frame.regs.write 7 (.int 50))).atPc 3

private theorem sroaAfter_step0 :
    Sim.SsaToMach.FullTrace.step sroaRuntime (optimizePrograms [] sroaAfterFullSsa) w6wLayout sroaS0 =
      .next (sroaS0.charge sroaRuntime 1).1 sroaS1 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (sroaAfterFullSsa.blocks 25)[0]? =
      some (.control (.callWorker 8 [.term] [.param 1] (.keepMany [8, 9]))) := rfl
  unfold FullSsa.step
  change (match (sroaAfterFullSsa.blocks 25)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec sroaRuntime sroaAfterFullSsa sroaS0 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, callLocal, State.charge,
    State.currentModule, enterCall, CallRep.acceptsAll, CallRep.accepts, sroaS0, sroaS0c,
    sroaS1, sroaK, State.initial, TracedStep.prepend]

private theorem sroaAfter_step1 :
    Sim.SsaToMach.FullTrace.step sroaRuntime (optimizePrograms [] sroaAfterFullSsa) w6wLayout sroaS1 =
      .next [] sroaS2 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (sroaAfterFullSsa.blocks 25)[8]? =
      some (.prim { op := .move, args := [.constant (.int 15)], replacements := [2], failBlock := none }) := rfl
  unfold FullSsa.step
  change (match (sroaAfterFullSsa.blocks 25)[8]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec sroaRuntime sroaAfterFullSsa sroaS1 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
    FullSsa.bindResults, State.advance, sroaS1, sroaS2, State.withRegs, State.atPc]

private theorem sroaAfter_step2 :
    Sim.SsaToMach.FullTrace.step sroaRuntime (optimizePrograms [] sroaAfterFullSsa) w6wLayout sroaS2 =
      .next [] sroaS3 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (sroaAfterFullSsa.blocks 25)[9]? = some (.control (.retMany [.param 1, .param 3])) := rfl
  unfold FullSsa.step
  change (match (sroaAfterFullSsa.blocks 25)[9]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec sroaRuntime sroaAfterFullSsa sroaS2 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues, RegFile.writeMany,
    sroaS2, sroaS1, sroaS3, sroaK, State.withRegs, State.atPc, RegFile.write]

private theorem sroaAfter_step3 :
    Sim.SsaToMach.FullTrace.step sroaRuntime (optimizePrograms [] sroaAfterFullSsa) w6wLayout sroaS3 =
      .next [] sroaS4 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (sroaAfterFullSsa.blocks 25)[1]? =
      some (.prim { op := .add, args := [.param 9, .param 10], replacements := [5], failBlock := none }) := rfl
  have hadd : Prim.add.eval sroaRuntime 25 sroaS0c.process [.int 10, .int 15] = .values [.int 25] sroaS0c.process [] := rfl
  have hkpt : sroaK.frame.point = ⟨25, 1⟩ := rfl
  unfold FullSsa.step
  change (match (sroaAfterFullSsa.blocks 25)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec sroaRuntime sroaAfterFullSsa sroaS3 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
    FullSsa.bindResults, State.advance, sroaS3, sroaS2, sroaS1, sroaS4, hkpt, State.withRegs,
    State.atPc, RegFile.write, hadd]

private theorem sroaAfter_step4 :
    Sim.SsaToMach.FullTrace.step sroaRuntime (optimizePrograms [] sroaAfterFullSsa) w6wLayout sroaS4 =
      .next [] sroaS5 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (sroaAfterFullSsa.blocks 25)[2]? =
      some (.prim { op := .add, args := [.param 6, .param 6], replacements := [7], failBlock := none }) := rfl
  have hadd : Prim.add.eval sroaRuntime 25 sroaS0c.process [.int 25, .int 25] = .values [.int 50] sroaS0c.process [] := rfl
  have hkpt : sroaK.frame.point = ⟨25, 1⟩ := rfl
  unfold FullSsa.step
  change (match (sroaAfterFullSsa.blocks 25)[2]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec sroaRuntime sroaAfterFullSsa sroaS4 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
    FullSsa.bindResults, State.advance, sroaS4, sroaS3, sroaS2, sroaS1, sroaS5, hkpt, State.withRegs,
    State.atPc, RegFile.write, hadd]

private theorem sroaAfter_step5 :
    Sim.SsaToMach.FullTrace.step sroaRuntime (optimizePrograms [] sroaAfterFullSsa) w6wLayout sroaS5 =
      .done [.evReturn (.int 50)] (.returned (.int 50)) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (sroaAfterFullSsa.blocks 25)[3]? = some (.control (.retMany [.param 8])) := rfl
  unfold FullSsa.step
  change (match (sroaAfterFullSsa.blocks 25)[3]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec sroaRuntime sroaAfterFullSsa sroaS5 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
    sroaS5, sroaS4, sroaS3, State.withRegs, State.atPc, RegFile.write]

private theorem sroaMachOps_frag_a64 :
    ∀ (i : Nat) (op : mach.MachOp), sroaMachOps.val[i]? = some op → Sim.FragA64 op := by
  intro i op h
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals (try (simp [sroaMachOps] at h; subst h; simp [Sim.FragA64, Sim.A64Reg]))
  simp [sroaMachOps] at h

private theorem sroaMachOps_frag_x86 :
    ∀ (i : Nat) (op : mach.MachOp), sroaMachOps.val[i]? = some op → Sim.FragX86 op := by
  intro i op h
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals (try (simp [sroaMachOps] at h; subst h; simp [Sim.FragX86]))
  simp [sroaMachOps] at h

private theorem sroaMachOps_labels : Sim.LocalLabels sroaMachOps.val 0 := by
  have hn : ∀ i l, ¬ Sim.LabelAt sroaMachOps.val l i := by
    intro i l h
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> cases h
  refine ⟨fun i l h => (hn i l h).elim, fun i _ l h _ => (hn i l h).elim, ?_⟩
  intro i cc l h
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> cases cc <;> cases h

private def sroaM0 : Sim.MState := Sim.EndToEnd.exampleMachine
private def sroaM1 : Sim.MState := tripleMov sroaM0 10#u64
private def sroaM2 : Sim.MState := tripleAdd sroaM1 5#i32
private def sroaM3 : Sim.MState := tripleAdd sroaM2 10#i32
private def sroaM4 : Sim.MState := tripleAdd sroaM3 15#i32
private def sroaM5 : Sim.MState := tripleAdd sroaM4 10#i32

private def sroaSrcAt : Fin 6 → State Unit
  | ⟨0, _⟩ => sroaS0
  | ⟨1, _⟩ => sroaS1
  | ⟨2, _⟩ => sroaS2
  | ⟨3, _⟩ => sroaS3
  | ⟨4, _⟩ => sroaS4
  | ⟨5, _⟩ => sroaS5

private def sroaValAt : Fin 6 → BitVec 64
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 15
  | ⟨3, _⟩ => 25
  | ⟨4, _⟩ => 40
  | ⟨5, _⟩ => 50

private def sroaMachAt : Fin 6 → Sim.MState
  | ⟨0, _⟩ => sroaM0
  | ⟨1, _⟩ => sroaM1
  | ⟨2, _⟩ => sroaM2
  | ⟨3, _⟩ => sroaM3
  | ⟨4, _⟩ => sroaM4
  | ⟨5, _⟩ => sroaM5

private theorem sroaMachAt_regs (k : Fin 6) :
    (sroaMachAt k).regs 0 = sroaValAt k ∧
    (sroaMachAt k).regs 1 = sroaValAt k ∧
    (sroaMachAt k).regs 2 = sroaValAt k := by
  fin_cases k <;> exact ⟨by decide, by decide, by decide⟩

private theorem sroaValAt_inj {i j : Fin 6} (h : sroaValAt i = sroaValAt j) : i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact ((by decide : _ ≠ _) h).elim

private def sroaMachSelection :
    MachOpSelection sroaMachOps.val sroaRuntime
      (Sim.SsaToMach.FullTrace.step sroaRuntime (optimizePrograms [] sroaAfterFullSsa) w6wLayout) where
  represents src s :=
    ∃ k : Fin 6, src = sroaSrcAt k ∧ s.1.pc = 3 * k.val ∧
      s.1.regs 0 = sroaValAt k ∧ s.1.regs 1 = sroaValAt k ∧ s.1.regs 2 = sroaValAt k ∧ s.2 = ()
  group s tr t :=
    ∃ k : Fin 5, s.1 = sroaMachAt k.castSucc ∧ t.1 = sroaMachAt k.succ ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 15 ∧ s.1.regs 0 = 50 ∧ s.1.regs 1 = 50 ∧ s.1.regs 2 = 50 ∧ s.2 = () ∧
      tr = [.evReturn (.int 50)] ∧ final = .returned (.int 50)
  groupPath s tr t h := by
    rcases h with ⟨k, hs, ht, hw1, hw2, rfl⟩
    refine ⟨rfl, hw1.trans hw2.symm, ?_⟩
    rw [hs, ht]
    fin_cases k
    · exact mach_star_tripleMov rfl rfl rfl
    · exact mach_star_tripleAdd rfl rfl rfl
    · exact mach_star_tripleAdd rfl rfl rfl
    · exact mach_star_tripleAdd rfl rfl rfl
    · exact mach_star_tripleAdd rfl rfl rfl
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, _, _, rfl, rfl⟩ := h
    exact Or.inl ⟨.int 50, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    rcases hrep with ⟨k0, rfl, hpc0, _, _, _, _⟩
    rcases hgrp with ⟨k, hs, ht, _, hw2, rfl⟩
    have hkeq : k0 = k.castSucc := by
      have hpc1 : (sroaMachAt k.castSucc).pc = 3 * k.val := by fin_cases k <;> rfl
      rw [hs, hpc1] at hpc0
      ext; simp [Fin.castSucc]; omega
    subst hkeq
    have hregs := sroaMachAt_regs k.succ
    have hpcSucc : (sroaMachAt k.succ).pc = 3 * k.succ.val := by fin_cases k <;> rfl
    fin_cases k
    · exact ⟨sroaS1, (sroaS0.charge sroaRuntime 1).1, sroaAfter_step0,
        ⟨⟨1, by decide⟩, rfl, by rw [ht]; exact hpcSucc, by rw [ht]; exact hregs.1,
          by rw [ht]; exact hregs.2.1, by rw [ht]; exact hregs.2.2, hw2⟩,
        (eraseYields_charge_nil sroaRuntime sroaS0).symm⟩
    · exact ⟨sroaS2, [], sroaAfter_step1,
        ⟨⟨2, by decide⟩, rfl, by rw [ht]; exact hpcSucc, by rw [ht]; exact hregs.1,
          by rw [ht]; exact hregs.2.1, by rw [ht]; exact hregs.2.2, hw2⟩, rfl⟩
    · exact ⟨sroaS3, [], sroaAfter_step2,
        ⟨⟨3, by decide⟩, rfl, by rw [ht]; exact hpcSucc, by rw [ht]; exact hregs.1,
          by rw [ht]; exact hregs.2.1, by rw [ht]; exact hregs.2.2, hw2⟩, rfl⟩
    · exact ⟨sroaS4, [], sroaAfter_step3,
        ⟨⟨4, by decide⟩, rfl, by rw [ht]; exact hpcSucc, by rw [ht]; exact hregs.1,
          by rw [ht]; exact hregs.2.1, by rw [ht]; exact hregs.2.2, hw2⟩, rfl⟩
    · exact ⟨sroaS5, [], sroaAfter_step4,
        ⟨⟨5, by decide⟩, rfl, by rw [ht]; exact hpcSucc, by rw [ht]; exact hregs.1,
          by rw [ht]; exact hregs.2.1, by rw [ht]; exact hregs.2.2, hw2⟩, rfl⟩
  finish src s tr final hrep hstop := by
    rcases hrep with ⟨k0, rfl, hpc0, _, _, _, _⟩
    obtain ⟨hpc1, _, _, _, _, rfl, rfl⟩ := hstop
    have hk5 : k0 = ⟨5, by decide⟩ := by ext; change k0.val = 5; omega
    subst hk5
    exact ⟨[.evReturn (.int 50)], sroaAfter_step5, rfl⟩

/-- Complete Part 1 end-to-end AArch64 witness (`opt.sroa` + `opt.gvn`, zero `decodeOk` hypotheses):
decodes real 184-byte 2-function `.beam` binary `sroaGvnBeamBytes`, runs real parameter-free
`opt.optimize_program_with_stats` (`stats.sroa_sites = 1`, `stats.gvn_removed = 1`,
`stats.fell_back = false`, `sroaAfterProg ≠ sroaBeforeProg`), emits real 60-byte AArch64
machine code `sroaA64Bytes`, and proves `ObservableTraceRefines`, `VisiblePrefix`,
`PreemptionCertificate`, and active AArch64 `x27` preemption step bounds. -/
theorem example_sroa_gvn_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := w6wSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 50) (.int 50)
    opt.optimize_program_with_stats sroaBeforeProg sroaGvnWitness =
      ok (core.result.Result.Ok (sroaAfterProg, sroaExpectedStats)) ∧
    sroaExpectedStats.sroa_sites = 1#u32 ∧
    sroaExpectedStats.gvn_removed = 1#u32 ∧
    sroaExpectedStats.fell_back = false ∧
    sroaAfterProg ≠ sroaBeforeProg ∧
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi sroaRuntime (a64RedsBackend e.buf.val)
          w6wPositiveCosts
          (Sim.SsaToMach.FullTrace.step sroaRuntime
            (optimizePrograms [] sroaAfterFullSsa) w6wLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 sroaMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = sroaA64Bytes ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending sroaMachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS sroaMachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram sroaLinkage sroaGvnBeamBytes original ∧
      sroaCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces sroaLinkage sroaGvnBeamBytes sroaRuntime
          (State.initial sourceEntry loopProcess sroaCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite sroaLinkage sroaGvnBeamBytes sroaRuntime
            (State.initial sourceEntry loopProcess sroaCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep sroaRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep sroaRuntime
          (optimizePrograms [] sroaAfterFullSsa)))) ∧
      (∀ R, (∀ pc cost, w6wPositiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine w6wPositiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) w6wPositiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  refine ⟨sroaGvnOpt_withStats_eval, rfl, rfl, rfl, sroaAfterProg_ne_sroaBeforeProg, ?_⟩
  obtain ⟨out, e, addr, pending, origBeam, sourceEntry, selected, native,
    he, hbad, haddr0, hp0, hpend, hsim, hbp, hentry, href, hinf, hpre, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_a64_charging
      sroaPipeline [] sroaLinkage sroaGvnBeamBytes sroaRuntime trivial
      sroaGvnBeamModule sroaGvnBeamBytes_decode ⟨sroaFullBeam, sroaGvnBeamModule_representable⟩
      sroaGvnBeamBytes_decodeToFullSsa
      ⟨alloc.vec.Vec.new _⟩ sroaMachOps 0#u32 0#usize 0#u32
      sroaMachOps_frag_a64 sroaMachOps_labels
      (by simp [sroaMachOps]; scalar_tac) (by decide)
      (w6wSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 50) (.int 50))
      w6wPositiveCosts w6wLayout sroaCall loopProcess
      (Or.inr ⟨rfl, rfl⟩)
      (fun v hv => by simp only [sroaCall, List.mem_singleton] at hv; subst hv; exact .int 10)
      (by simp [ExportedCall.entry, optimizePrograms, sroaAfterFullSsa_exports_eq, sroaCall, CallRep.accepts])
      sroaMachSelection.toCharging sroaM0 rfl rfl
      ⟨⟨0, by omega⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun addr pending m₀ m₁ m₂ cpu tr w₁ w₂ _ _ hm₀ hm₁ hgrp src hrep => by
        rcases hrep with ⟨k0, rfl, _, hr0, hr1, hr2, _⟩
        rcases hgrp with ⟨k, hs, _, hw1, _, _⟩
        have hregs1 := sroaMachAt_regs k.castSucc
        rw [← hs] at hregs1
        have hveq := a64_regs_triple_eq hm₀.2 hm₁.2 ⟨hr0, hr1, hr2⟩ hregs1
        have hkeq := sroaValAt_inj hveq
        subst hkeq
        have hpc1 : (sroaMachAt k.castSucc).pc = 3 * k.castSucc.val := by fin_cases k <;> rfl
        exact ⟨k.castSucc, rfl, by rw [hs]; exact hpc1, hregs1.1, hregs1.2.1, hregs1.2.2, hw1⟩)
      (fun addr pending m₀ m₁ cpu tr final w _ _ hm₀ hm₁ hstop src hrep => by
        rcases hrep with ⟨k0, rfl, _, hr0, hr1, hr2, _⟩
        obtain ⟨hpc1, h10, h11, h12, hw, _, _⟩ := hstop
        have hveq := a64_regs_triple_eq hm₀.2 hm₁.2 ⟨hr0, hr1, hr2⟩
          (show m₁.regs 0 = sroaValAt ⟨5, by decide⟩ ∧ m₁.regs 1 = sroaValAt ⟨5, by decide⟩ ∧
            m₁.regs 2 = sroaValAt ⟨5, by decide⟩ from ⟨h10, h11, h12⟩)
        have hkeq := sroaValAt_inj hveq
        subst hkeq
        exact ⟨⟨5, by decide⟩, rfl, hpc1, h10, h11, h12, hw⟩)
      (fun addr pending m cpu w v hpend hm hstop => by
        obtain ⟨hpc, hreg, _, _, _, htr, _⟩ := hstop
        injection htr with hv
        injection hv with hv'
        subst hv'
        have hp : pending m.pc = none := by rw [hpc]; exact hpend
        have hregs := hm.2
        rw [hp] at hregs
        exact ⟨(hregs.regs 0 (by unfold Sim.A64Reg; decide)).trans hreg, rfl⟩)
      (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, _, _, htr, _⟩ := hstop; cases htr)
  have heBuf : e.buf.val = sroaA64Bytes := by
    have h := sroaA64_emit_eval
    rw [he, Aeneas.Std.bind_ok] at h
    exact (by simpa using h : out.bad = false ∧ e.buf.val = sroaA64Bytes).2
  exact ⟨out, e, addr, pending, origBeam, sourceEntry, selected, native,
    he, hbad, heBuf, haddr0, hp0, hpend, hsim, hbp, hentry, href, hinf, hpre, hbound⟩

/-- Complete Part 1 end-to-end x86-64 witness (`opt.sroa` + `opt.gvn`, zero `decodeOk` hypotheses):
symmetric x86-64 theorem emitting real 63-byte machine code `sroaX86Bytes` via
`encode.x86_64.emit_ops` with `cpu.r 0 = 50` and active `r14` preemption step bound. -/
theorem example_sroa_gvn_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := w6wSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 50) (.int 50)
    opt.optimize_program_with_stats sroaBeforeProg sroaGvnWitness =
      ok (core.result.Result.Ok (sroaAfterProg, sroaExpectedStats)) ∧
    sroaExpectedStats.sroa_sites = 1#u32 ∧
    sroaExpectedStats.gvn_removed = 1#u32 ∧
    sroaExpectedStats.fell_back = false ∧
    sroaAfterProg ≠ sroaBeforeProg ∧
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi sroaRuntime (x86RedsBackend e.buf.val)
          w6wPositiveCosts
          (Sim.SsaToMach.FullTrace.step sroaRuntime
            (optimizePrograms [] sroaAfterFullSsa) w6wLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 sroaMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = sroaX86Bytes ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS sroaMachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram sroaLinkage sroaGvnBeamBytes original ∧
      sroaCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces sroaLinkage sroaGvnBeamBytes sroaRuntime
          (State.initial sourceEntry loopProcess sroaCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite sroaLinkage sroaGvnBeamBytes sroaRuntime
            (State.initial sourceEntry loopProcess sroaCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep sroaRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep sroaRuntime
          (optimizePrograms [] sroaAfterFullSsa)))) ∧
      (∀ R, (∀ pc cost, w6wPositiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine w6wPositiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) w6wPositiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  refine ⟨sroaGvnOpt_withStats_eval, rfl, rfl, rfl, sroaAfterProg_ne_sroaBeforeProg, ?_⟩
  obtain ⟨out, e, addr, origBeam, sourceEntry, selected, native,
    he, hbad, haddr0, hsim, hbp, hentry, href, hinf, hpre, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_x86_charging
      sroaPipeline [] sroaLinkage sroaGvnBeamBytes sroaRuntime trivial
      sroaGvnBeamModule sroaGvnBeamBytes_decode ⟨sroaFullBeam, sroaGvnBeamModule_representable⟩
      sroaGvnBeamBytes_decodeToFullSsa
      ⟨alloc.vec.Vec.new _⟩ sroaMachOps 0#u32 0#usize 0#u32
      sroaMachOps_frag_x86 sroaMachOps_labels
      (by simp [sroaMachOps]; scalar_tac) (by decide)
      (w6wSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 50) (.int 50))
      w6wPositiveCosts w6wLayout sroaCall loopProcess
      (Or.inr ⟨rfl, rfl⟩)
      (fun v hv => by simp only [sroaCall, List.mem_singleton] at hv; subst hv; exact .int 10)
      (by simp [ExportedCall.entry, optimizePrograms, sroaAfterFullSsa_exports_eq, sroaCall, CallRep.accepts])
      sroaMachSelection.toCharging sroaM0 rfl
      ⟨⟨0, by omega⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun addr m₀ m₁ m₂ cpu tr w₁ w₂ hm₀ hm₁ hgrp src hrep => by
        rcases hrep with ⟨k0, rfl, _, hr0, _, _, _⟩
        rcases hgrp with ⟨k, hs, _, hw1, _, _⟩
        have hregs1 := sroaMachAt_regs k.castSucc
        rw [← hs] at hregs1
        have hveq : sroaValAt k0 = sroaValAt k.castSucc :=
          (hr0.symm.trans ((hm₀.2.regs 0 (by decide)).symm.trans (hm₁.2.regs 0 (by decide)))).trans hregs1.1
        have hkeq := sroaValAt_inj hveq
        subst hkeq
        have hpc1 : (sroaMachAt k.castSucc).pc = 3 * k.castSucc.val := by fin_cases k <;> rfl
        exact ⟨k.castSucc, rfl, by rw [hs]; exact hpc1, hregs1.1, hregs1.2.1, hregs1.2.2, hw1⟩)
      (fun addr m₀ m₁ cpu tr final w hm₀ hm₁ hstop src hrep => by
        rcases hrep with ⟨k0, rfl, _, hr0, _, _, _⟩
        obtain ⟨hpc1, h10, h11, h12, hw, _, _⟩ := hstop
        have hveq : sroaValAt k0 = sroaValAt ⟨5, by decide⟩ :=
          (hr0.symm.trans ((hm₀.2.regs 0 (by decide)).symm.trans (hm₁.2.regs 0 (by decide)))).trans h10
        have hkeq := sroaValAt_inj hveq
        subst hkeq
        exact ⟨⟨5, by decide⟩, rfl, hpc1, h10, h11, h12, hw⟩)
      (fun addr m cpu w v hm hstop => by
        obtain ⟨_, hreg, _, _, _, htr, _⟩ := hstop
        injection htr with hv
        injection hv with hv'
        subst hv'
        exact ⟨(hm.2.regs 0 (by decide)).trans hreg, rfl⟩)
      (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, _, _, htr, _⟩ := hstop; cases htr)
  have heBuf : e.buf.val = sroaX86Bytes := by
    have h := sroaX86_emit_eval
    rw [he, Aeneas.Std.bind_ok] at h
    exact (by simpa using h : out.bad = false ∧ e.buf.val = sroaX86Bytes).2
  exact ⟨out, e, addr, origBeam, sourceEntry, selected, native,
    he, hbad, heBuf, haddr0, hsim, hbp, hentry, href, hinf, hpre, hbound⟩

/-! ## Section 2: Part 2 — Production `opt.dualabi` + `opt.unbox` Dual-ISA Witness -/

/-- Canonical observable outcome of `m:inc/1` (`arg + 15`) on any `arg : FullVal`. -/
private def incOutcome {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) : Final × Trace :=
  match Prim.add.eval runtime 25 process [arg, .int 15] with
  | .values [v] _ _ => (.returned v, [.evReturn v])
  | .failed e _ _ => (.exited e, [.evExit e])
  | _ => (.exited ⟨.error, .atom 6, .nil⟩, [.evExit ⟨.error, .atom 6, .nil⟩])

def incFullBeam : FullBeam.Program :=
  (projectModule incLinkage incBeamModule []).get (by rfl)

theorem incBeamModule_representable :
    DecodedModuleRefines incLinkage incBeamModule incFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule incLinkage incBeamModule literals)) = ok (some incFullBeam)
  simp only [bind_tc_eq, bind_ok]
  exact congrArg ok (Option.some_get _).symm

def incFullSsa : FullSsa.Program := compile incFullBeam

theorem incBeamBytes_decodeToFullSsa :
    decodeToFullSsa incLinkage incBeamBytes = ok (.Ok (some incFullSsa)) :=
  Sim.BeamToSsa.decodeToFullSsa_of_byteProgram
    ⟨incBeamModule, incBeamBytes_decode, incBeamModule_representable⟩

def incBeforeFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program incBeforeProg (fun _ _ _ => .undefined)).get (by rfl)

theorem incBeforeProg_lower :
    CoreToFullSsa.program incBeforeProg (fun _ _ _ => .undefined) = some incBeforeFullSsa :=
  (Option.some_get _).symm

def incAfterFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program incAfterProg (fun _ _ _ => .undefined)).get (by rfl)

theorem incAfterProg_lower :
    CoreToFullSsa.program incAfterProg (fun _ _ _ => .undefined) = some incAfterFullSsa :=
  (Option.some_get _).symm

private theorem incFullBeam_exports (m n a : Nat) :
    incFullBeam.exports m n a =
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

private theorem incFullSsa_exports_eq (m n a : Nat) :
    incFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 2 else .undefined :=
  incFullBeam_exports m n a

private theorem incBeforeFullSsa_exports_eq (m n a : Nat) :
    incBeforeFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined := by
  by_cases hcond : m = 25 ∧ n = 26 ∧ a = 1
  · rcases hcond with ⟨rfl, rfl, rfl⟩; rfl
  · change (match [(25#u32, 26#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined
    simp [hcond]

private theorem incAfterFullSsa_exports_eq (m n a : Nat) :
    incAfterFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined := by
  by_cases hcond : m = 25 ∧ n = 26 ∧ a = 1
  · rcases hcond with ⟨rfl, rfl, rfl⟩; rfl
  · change (match [(25#u32, 26#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined
    simp [hcond]

private theorem incFullSsa_funs_eq : incFullSsa.funs = fun _ _ => none := by
  funext m i
  change (if m = 25 then ([] : List (Nat × LocalFunEntry)).lookup i else none) = none
  split <;> rfl

private theorem incBeforeFullSsa_funs_eq : incBeforeFullSsa.funs = fun _ _ => none := by
  funext m i
  rcases i with _ | i
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [incBeforeFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [incBeforeFn, hm]
  · rfl

private theorem incAfterFullSsa_funs_eq : incAfterFullSsa.funs = fun _ _ => none := by
  funext m i
  rcases i with _ | _ | _ | i
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [incWrapperFn, incWorkerFn, incFallbackFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [incWrapperFn, incBeforeFn, hm]
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [incWrapperFn, incWorkerFn, incFallbackFn][1]?
        if f.id.val ≠ 1 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [incWorkerFn, hm]
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [incWrapperFn, incWorkerFn, incFallbackFn][2]?
        if f.id.val ≠ 2 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [incFallbackFn, incBeforeFn, hm]
  · rfl

private theorem incFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    TerminatesObs runtime incFullSsa (State.initial ⟨25, 2⟩ process [arg])
      (incOutcome runtime process arg).1 (incOutcome runtime process arg).2 := by
  have hb2 : (incFullSsa.blocks 25)[2]? = some (.control (.branch 3)) := by cbv
  have hb3 : (incFullSsa.blocks 25)[3]? =
      some (.prim { op := .add, args := [.param 1, .constant (.int 15)], replacements := [0], failBlock := none }) := by cbv
  have hb4 : (incFullSsa.blocks 25)[4]? = some (.control (.ret (.param 1))) := by cbv
  let s0 := State.initial ⟨25, 2⟩ process [arg]
  let s1 := s0.atPc 3
  have hs0 : FullSsa.step runtime incFullSsa s0 = .next [] s1 := by
    unfold FullSsa.step
    change (match (incFullSsa.blocks 25)[2]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime incFullSsa s0 b) = _
    rw [hb2]; simp [FullSsa.exec, FullSsa.execTerm, jump, s0, s1, State.initial, State.atPc]
  refine .step hs0 rfl ?_
  rcases prim_eval_add_cases runtime 25 process arg (.int 15) with ⟨v, hv⟩ | he
  · let s2 := (s1.withRegs (s1.frame.regs.write 0 v)).atPc 4
    have hs1 : FullSsa.step runtime incFullSsa s1 = .next [] s2 := by
      unfold FullSsa.step
      change (match (incFullSsa.blocks 25)[3]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incFullSsa s1 b) = _
      rw [hb3]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, FullSsa.bindResults,
        State.advance, State.currentModule, s1, s0, s2, State.initial, State.withRegs,
        State.atPc, hv]
    have hs2 : FullSsa.step runtime incFullSsa s2 = .done [.evReturn v] (.returned v) := by
      unfold FullSsa.step
      change (match (incFullSsa.blocks 25)[4]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incFullSsa s2 b) = _
      rw [hb4]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValue, returnValues,
        s2, s1, s0, State.initial, State.withRegs, State.atPc, RegFile.write]
    have hout : incOutcome runtime process arg = (.returned v, [.evReturn v]) := by
      simp [incOutcome, hv]
    rw [hout]
    exact .step hs1 rfl (.done hs2 rfl)
  · have hs1 : FullSsa.step runtime incFullSsa s1 =
        .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩] (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
      unfold FullSsa.step
      change (match (incFullSsa.blocks 25)[3]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incFullSsa s1 b) = _
      rw [hb3]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.raise, unwind,
        TracedStep.prepend, State.currentModule, s1, s0, State.initial, State.atPc, he]
    have hout : incOutcome runtime process arg =
        (.exited ⟨.error, .atom atomBadarith, .nil⟩, [.evExit ⟨.error, .atom atomBadarith, .nil⟩]) := by
      simp [incOutcome, he]
    rw [hout]
    exact .done hs1 rfl

private theorem incBeforeFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    TerminatesObs runtime incBeforeFullSsa (State.initial ⟨25, 0⟩ process [arg])
      (incOutcome runtime process arg).1 (incOutcome runtime process arg).2 := by
  have hb0 : (incBeforeFullSsa.blocks 25)[0]? =
      some (.prim { op := .move, args := [.constant (.int 15)], replacements := [2], failBlock := none }) := rfl
  have hb1 : (incBeforeFullSsa.blocks 25)[1]? =
      some (.prim { op := .add, args := [.param 1, .param 3], replacements := [3], failBlock := none }) := rfl
  have hb2 : (incBeforeFullSsa.blocks 25)[2]? = some (.control (.retMany [.param 4])) := rfl
  let s0 := State.initial ⟨25, 0⟩ process [arg]
  let s1 := (s0.withRegs (s0.frame.regs.write 2 (.int 15))).atPc 1
  have hs0 : FullSsa.step runtime incBeforeFullSsa s0 = .next [] s1 := by
    unfold FullSsa.step
    change (match (incBeforeFullSsa.blocks 25)[0]? with
      | none => TracedStep.stuck | some b => FullSsa.exec runtime incBeforeFullSsa s0 b) = _
    rw [hb0]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
      FullSsa.bindResults, State.advance, s0, s1, State.initial, State.withRegs, State.atPc]
  refine .step hs0 rfl ?_
  rcases prim_eval_add_cases runtime 25 process arg (.int 15) with ⟨v, hv⟩ | he
  · let s2 := (s1.withRegs (s1.frame.regs.write 3 v)).atPc 2
    have hs1 : FullSsa.step runtime incBeforeFullSsa s1 = .next [] s2 := by
      unfold FullSsa.step
      change (match (incBeforeFullSsa.blocks 25)[1]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incBeforeFullSsa s1 b) = _
      rw [hb1]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, FullSsa.bindResults,
        State.advance, State.currentModule, s1, s0, s2, State.initial, State.withRegs,
        State.atPc, RegFile.write, hv]
    have hs2 : FullSsa.step runtime incBeforeFullSsa s2 = .done [.evReturn v] (.returned v) := by
      unfold FullSsa.step
      change (match (incBeforeFullSsa.blocks 25)[2]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incBeforeFullSsa s2 b) = _
      rw [hb2]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
        s2, s1, s0, State.initial, State.withRegs, State.atPc, RegFile.write]
    have hout : incOutcome runtime process arg = (.returned v, [.evReturn v]) := by
      simp [incOutcome, hv]
    rw [hout]
    exact .step hs1 rfl (.done hs2 rfl)
  · have hs1 : FullSsa.step runtime incBeforeFullSsa s1 =
        .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩] (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
      unfold FullSsa.step
      change (match (incBeforeFullSsa.blocks 25)[1]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incBeforeFullSsa s1 b) = _
      rw [hb1]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.raise, unwind,
        TracedStep.prepend, State.currentModule, s1, s0, State.initial, State.withRegs,
        State.atPc, RegFile.write, he]
    have hout : incOutcome runtime process arg =
        (.exited ⟨.error, .atom atomBadarith, .nil⟩, [.evExit ⟨.error, .atom atomBadarith, .nil⟩]) := by
      simp [incOutcome, he]
    rw [hout]
    exact .done hs1 rfl

private theorem int64_ofInt_toInt_fixnum {n : Int} (hlo : fixMin ≤ n) (hhi : n ≤ fixMax) :
    (Int64.ofInt n).toInt = n := by
  have h1 : Int64.minValue.toInt ≤ fixMin := by decide
  have h2 : fixMax ≤ Int64.maxValue.toInt := by decide
  have hmin : Int64.minValue.toInt = -2 ^ 63 := by decide
  have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := by decide
  have hsize : (Int64.size : Int) = 2 ^ 64 := by decide
  rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

private theorem int64_ofInt_toInt_fixnum_add15 {n : Int} (hlo : fixMin ≤ n) (hhi : n ≤ fixMax) :
    Int64.minValue.toInt ≤ n + 15 ∧ n + 15 ≤ Int64.maxValue.toInt ∧
      (Int64.ofInt (n + 15)).toInt = n + 15 := by
  have h1 : Int64.minValue.toInt ≤ fixMin := by decide
  have h2 : fixMax + 15 ≤ Int64.maxValue.toInt := by decide
  have hmin : Int64.minValue.toInt = -2 ^ 63 := by decide
  have hmax : Int64.maxValue.toInt = 2 ^ 63 - 1 := by decide
  have hsize : (Int64.size : Int) = 2 ^ 64 := by decide
  refine ⟨by omega, by omega, ?_⟩
  rw [Int64.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

/-- Universal execution characterization of `incAfterFullSsa` on ANY `arg : FullVal`:
- Fixnum inputs (`fixMin ≤ n ≤ fixMax`): take the unboxed `I64` fast path
  (`UnboxI64 → callWorker 3 [.i64] .tail → move .i64 15 → checkedI64 .add → boxI64 → retMany`).
- Non-fixnum inputs (bignums, floats, atoms, tuples, etc.): fail `UnboxI64` to
  block 2 (`callDirect 7 .tail`) and execute the generic boxed fallback clone. -/
private theorem incAfterFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    TerminatesObs runtime incAfterFullSsa (State.initial ⟨25, 0⟩ process [arg])
      (incOutcome runtime process arg).1 (incOutcome runtime process arg).2 := by
  have hb0 : (incAfterFullSsa.blocks 25)[0]? =
      some (.prim { op := .unboxI64, args := [.param 1], replacements := [2], failBlock := some 2 }) := rfl
  have hb1 : (incAfterFullSsa.blocks 25)[1]? =
      some (.control (.callWorker 3 [.i64] [.param 3] .tail)) := rfl
  have hb2 : (incAfterFullSsa.blocks 25)[2]? =
      some (.control (.callDirect 7 [.param 1] .tail)) := rfl
  have hb3 : (incAfterFullSsa.blocks 25)[3]? =
      some (.prim { op := .move, args := [.constant (.i64 15)], replacements := [6], failBlock := none }) := rfl
  have hb4 : (incAfterFullSsa.blocks 25)[4]? =
      some (.prim { op := .checkedI64 .add, args := [.param 1, .param 7], replacements := [7], failBlock := none }) := rfl
  have hb5 : (incAfterFullSsa.blocks 25)[5]? =
      some (.prim { op := .boxI64, args := [.param 8], replacements := [3], failBlock := none }) := rfl
  have hb6 : (incAfterFullSsa.blocks 25)[6]? = some (.control (.retMany [.param 4])) := rfl
  have hb7 : (incAfterFullSsa.blocks 25)[7]? =
      some (.prim { op := .move, args := [.constant (.int 15)], replacements := [2], failBlock := none }) := rfl
  have hb8 : (incAfterFullSsa.blocks 25)[8]? =
      some (.prim { op := .add, args := [.param 1, .param 3], replacements := [3], failBlock := none }) := rfl
  have hb9 : (incAfterFullSsa.blocks 25)[9]? = some (.control (.retMany [.param 4])) := rfl
  let s0 := State.initial ⟨25, 0⟩ process [arg]
  by_cases hfix : ∃ n : Int, arg = .int n ∧ fixMin ≤ n ∧ n ≤ fixMax
  · -- Fast path: unboxed I64 worker
    rcases hfix with ⟨n, rfl, hlo, hhi⟩
    let s1 := (s0.withRegs (s0.frame.regs.write 2 (.i64 (Int64.ofInt n)))).atPc 1
    have hs0 : FullSsa.step runtime incAfterFullSsa s0 = .next [] s1 := by
      unfold FullSsa.step
      change (match (incAfterFullSsa.blocks 25)[0]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incAfterFullSsa s0 b) = _
      rw [hb0]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, hlo, hhi,
        FullSsa.bindResults, State.advance, s0, s1, State.initial, State.withRegs, State.atPc]
    rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trCall, reds'⟩
    have her : eraseRuntimeEvents trCall = [] := eraseRuntimeEvents_charge_nil hch
    let s1c : State World := { s1 with process := { s1.process with reds := reds' } }
    let s2 : State World :=
      ⟨⟨⟨25, 3⟩, fun reg => ([FullVal.i64 (Int64.ofInt n)] : List FullVal)[reg]?, [], none⟩, [], s1c.process⟩
    have hs1 : FullSsa.step runtime incAfterFullSsa s1 = .next trCall s2 := by
      unfold FullSsa.step
      change (match (incAfterFullSsa.blocks 25)[1]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incAfterFullSsa s1 b) = _
      rw [hb1]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, callLocal, State.charge,
        State.currentModule, enterCall, CallRep.acceptsAll, CallRep.accepts,
        s1, s0, s1c, s2, State.initial, State.withRegs, State.atPc, RegFile.write, hch, TracedStep.prepend]
    let s3 := (s2.withRegs (s2.frame.regs.write 6 (.i64 15))).atPc 4
    have hs2 : FullSsa.step runtime incAfterFullSsa s2 = .next [] s3 := by
      unfold FullSsa.step
      change (match (incAfterFullSsa.blocks 25)[3]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incAfterFullSsa s2 b) = _
      rw [hb3]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
        FullSsa.bindResults, State.advance, s2, s3, State.withRegs, State.atPc]
    have hto := int64_ofInt_toInt_fixnum hlo hhi
    obtain ⟨hmin15, hmax15, hto15⟩ := int64_ofInt_toInt_fixnum_add15 hlo hhi
    have h15 : (15 : Int64).toInt = 15 := by decide
    have hchk : (Prim.checkedI64 .add).eval runtime 25 s1c.process [.i64 (Int64.ofInt n), .i64 15] =
        .values [.i64 (Int64.ofInt (n + 15))] s1c.process [] := by
      change (if Int64.minValue.toInt ≤ (Int64.ofInt n).toInt + (15 : Int64).toInt ∧
          (Int64.ofInt n).toInt + (15 : Int64).toInt ≤ Int64.maxValue.toInt then
        PrimOutcome.values [.i64 (Int64.ofInt ((Int64.ofInt n).toInt + (15 : Int64).toInt))] s1c.process []
        else PrimOutcome.failed ⟨.error, .atom atomBadarith, .nil⟩ s1c.process []) = _
      rw [hto, h15]
      simp only [hmin15, hmax15, and_self, ↓reduceIte]
    let s4 := (s3.withRegs (s3.frame.regs.write 7 (.i64 (Int64.ofInt (n + 15))))).atPc 5
    have hs3 : FullSsa.step runtime incAfterFullSsa s3 = .next [] s4 := by
      unfold FullSsa.step
      change (match (incAfterFullSsa.blocks 25)[4]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incAfterFullSsa s3 b) = _
      rw [hb4]
      simp [-Int64.ofInt_add, FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
        FullSsa.bindResults, State.advance, s3, s2, s4, State.withRegs, State.atPc,
        RegFile.write, hchk]
    have hbox : Prim.boxI64.eval runtime 25 s1c.process [.i64 (Int64.ofInt (n + 15))] =
        .values [.int (n + 15)] s1c.process [] := by
      change PrimOutcome.values [.int (Int64.ofInt (n + 15)).toInt] s1c.process [] = _
      rw [hto15]
    let s5 := (s4.withRegs (s4.frame.regs.write 3 (.int (n + 15)))).atPc 6
    have hs4 : FullSsa.step runtime incAfterFullSsa s4 = .next [] s5 := by
      unfold FullSsa.step
      change (match (incAfterFullSsa.blocks 25)[5]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incAfterFullSsa s4 b) = _
      rw [hb5]
      simp [-Int64.ofInt_add, FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
        FullSsa.bindResults, State.advance, s4, s3, s2, s5, State.withRegs, State.atPc,
        RegFile.write, hbox]
    have hs5 : FullSsa.step runtime incAfterFullSsa s5 = .done [.evReturn (.int (n + 15))] (.returned (.int (n + 15))) := by
      unfold FullSsa.step
      change (match (incAfterFullSsa.blocks 25)[6]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incAfterFullSsa s5 b) = _
      rw [hb6]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
        s5, s4, s3, s2, State.withRegs, State.atPc, RegFile.write]
    have hadd_int : Prim.add.eval runtime 25 process [.int n, .int 15] = .values [.int (n + 15)] process [] := by
      rfl
    have hout : incOutcome runtime process (.int n) = (.returned (.int (n + 15)), [.evReturn (.int (n + 15))]) := by
      simp [incOutcome, hadd_int]
    rw [hout]
    exact .step hs0 rfl (.step hs1 her (.step hs2 rfl (.step hs3 rfl (.step hs4 rfl (.done hs5 rfl)))))
  · -- Fallback path: UnboxI64 fails -> block 2 -> tail call to boxed clone incFallbackFn
    have hfail : Prim.unboxI64.eval runtime 25 process [arg] =
        .failed ⟨.error, .atom atomBadarg, .nil⟩ process [] := by
      cases arg with
      | int n =>
        have hnot : ¬ (fixMin ≤ n ∧ n ≤ fixMax) := fun h => hfix ⟨n, rfl, h.1, h.2⟩
        simp [Prim.eval, hnot]; rfl
      | _ => rfl
    let s1 := s0.atPc 2
    have hs0 : FullSsa.step runtime incAfterFullSsa s0 = .next [] s1 := by
      unfold FullSsa.step
      change (match (incAfterFullSsa.blocks 25)[0]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incAfterFullSsa s0 b) = _
      rw [hb0]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
        TracedStep.prepend, jump, s0, s1, State.initial, State.atPc, hfail]
    rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trCall, reds'⟩
    have her : eraseRuntimeEvents trCall = [] := eraseRuntimeEvents_charge_nil hch
    let s1c : State World := { s1 with process := { s1.process with reds := reds' } }
    let s2 : State World := ⟨⟨⟨25, 7⟩, fun reg => ([arg] : List FullVal)[reg]?, [], none⟩, [], s1c.process⟩
    have hs1 : FullSsa.step runtime incAfterFullSsa s1 = .next trCall s2 := by
      unfold FullSsa.step
      change (match (incAfterFullSsa.blocks 25)[2]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incAfterFullSsa s1 b) = _
      rw [hb2]
      simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, callLocal, State.charge,
        State.currentModule, enterCall, s1, s0, s1c, s2, State.initial, State.atPc, hch, TracedStep.prepend]
    let s3 := (s2.withRegs (s2.frame.regs.write 2 (.int 15))).atPc 8
    have hs2 : FullSsa.step runtime incAfterFullSsa s2 = .next [] s3 := by
      unfold FullSsa.step
      change (match (incAfterFullSsa.blocks 25)[7]? with
        | none => TracedStep.stuck | some b => FullSsa.exec runtime incAfterFullSsa s2 b) = _
      rw [hb7]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
        FullSsa.bindResults, State.advance, s2, s3, State.withRegs, State.atPc]
    refine .step hs0 rfl (.step hs1 her (.step hs2 rfl ?_))
    rcases prim_eval_add_cases runtime 25 process arg (.int 15) with ⟨v, hv⟩ | he
    · have hv' := (prim_eval_add_process_irrel runtime 25 process s1c.process arg (.int 15)).1 v hv
      let s4 := (s3.withRegs (s3.frame.regs.write 3 v)).atPc 9
      have hs3 : FullSsa.step runtime incAfterFullSsa s3 = .next [] s4 := by
        unfold FullSsa.step
        change (match (incAfterFullSsa.blocks 25)[8]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime incAfterFullSsa s3 b) = _
        rw [hb8]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, FullSsa.bindResults,
          State.advance, State.currentModule, s3, s2, s4, State.withRegs, State.atPc, RegFile.write, hv']
      have hs4 : FullSsa.step runtime incAfterFullSsa s4 = .done [.evReturn v] (.returned v) := by
        unfold FullSsa.step
        change (match (incAfterFullSsa.blocks 25)[9]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime incAfterFullSsa s4 b) = _
        rw [hb9]
        simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
          s4, s3, s2, State.withRegs, State.atPc, RegFile.write]
      have hout : incOutcome runtime process arg = (.returned v, [.evReturn v]) := by
        simp [incOutcome, hv]
      rw [hout]
      exact .step hs3 rfl (.done hs4 rfl)
    · have he' := (prim_eval_add_process_irrel runtime 25 process s1c.process arg (.int 15)).2 _ he
      have hs3 : FullSsa.step runtime incAfterFullSsa s3 =
          .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩] (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
        unfold FullSsa.step
        change (match (incAfterFullSsa.blocks 25)[8]? with
          | none => TracedStep.stuck | some b => FullSsa.exec runtime incAfterFullSsa s3 b) = _
        rw [hb8]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.raise, unwind,
          TracedStep.prepend, State.currentModule, s3, s2, State.withRegs, State.atPc, RegFile.write, he']
      have hout : incOutcome runtime process arg =
          (.exited ⟨.error, .atom atomBadarith, .nil⟩, [.evExit ⟨.error, .atom atomBadarith, .nil⟩]) := by
        simp [incOutcome, he]
      rw [hout]
      exact .done hs3 rfl

/-- Stage 1 (DualABI+Unbox): lifted `incFullSsa` → `incBeforeFullSsa`. -/
theorem incPreStage :
    ProductionOptStage (fun _ => True) incFullSsa incBeforeFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, incFullSsa_exports_eq, incBeforeFullSsa_exports_eq]
        by_cases h : call.modAtom = 25 ∧ call.funAtom = 26 ∧ call.args.length = 1
        · rcases h with ⟨hm, hf, ha⟩
          simp [hm, hf, ha]
          split <;> rfl
        · simp [h]
      signatures := by simp [incFullSsa_funs_eq, incBeforeFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, incFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, incBeforeFullSsa_exports_eq] at ht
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
              exact (incFullSsa_terminates runtime process arg).refines
                (incBeforeFullSsa_terminates runtime process arg)
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering incBeforeProg_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, incBeforeFullSsa_exports_eq] at ht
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
            exact ((incBeforeFullSsa_terminates runtime process arg).noInf states events hrun).elim
      · simp [h] at ht))

/-- Stage 2 (DualABI+Unbox): real parameter-free `opt.optimize_program_with_stats`
(`incOpt_withStats_eval`, `stats.dual_abi = 1`, `stats.unboxed = 1`,
`stats.fell_back = false`) transforming `incBeforeFullSsa` into `incAfterFullSsa`. -/
theorem incDriverStage :
    ProductionOptStage (fun _ => True) incBeforeFullSsa incAfterFullSsa := by
  refine .ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, incBeforeFullSsa_exports_eq, incAfterFullSsa_exports_eq]
      signatures := by simp [incBeforeFullSsa_funs_eq, incAfterFullSsa_funs_eq]
      atoms := rfl }
    (fun {_} runtime _ _ call process {_ _} _ ht hs => by
      simp only [ExportedCall.entry, incBeforeFullSsa_exports_eq] at hs
      simp only [ExportedCall.entry, incAfterFullSsa_exports_eq] at ht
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
              exact (incBeforeFullSsa_terminates runtime process arg).refines
                (incAfterFullSsa_terminates runtime process arg)
        · simp [hacc] at hs
      · simp [h] at hs)
    (.ofCoreLowering incAfterProg_lower (fun {_} runtime _ _ call process {_ _} _ ht _ => by
      simp only [ExportedCall.entry, incAfterFullSsa_exports_eq] at ht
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
            exact ((incAfterFullSsa_terminates runtime process arg).noInf states events hrun).elim
      · simp [h] at ht))

/-- Complete 2-stage production pipeline for the `dualabi` + `unbox` witness. -/
theorem incPipeline :
    ProductionPipeline (fun _ => True) incFullSsa incAfterFullSsa :=
  ProductionPipeline.cons incPreStage (ProductionPipeline.cons incDriverStage (ProductionPipeline.nil _))

private def incCall : ExportedCall := ⟨25, 26, [.int 10]⟩

private def incS0 : State Unit := State.initial ⟨25, 0⟩ loopProcess [.int 10]
private def incS1 : State Unit := (incS0.withRegs (incS0.frame.regs.write 2 (.i64 10))).atPc 1
private def incS1c : State Unit := (incS1.charge incRuntime 1).2
private def incS2 : State Unit :=
  ⟨⟨⟨25, 3⟩, fun reg => ([FullVal.i64 10] : List FullVal)[reg]?, [], none⟩, [], incS1c.process⟩
private def incS3 : State Unit := (incS2.withRegs (incS2.frame.regs.write 6 (.i64 15))).atPc 4
private def incS4 : State Unit := (incS3.withRegs (incS3.frame.regs.write 7 (.i64 25))).atPc 5
private def incS5 : State Unit := (incS4.withRegs (incS4.frame.regs.write 3 (.int 25))).atPc 6

private theorem incAfter_step0 :
    Sim.SsaToMach.FullTrace.step incRuntime (optimizePrograms [] incAfterFullSsa) w6wLayout incS0 =
      .next [] incS1 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (incAfterFullSsa.blocks 25)[0]? =
      some (.prim { op := .unboxI64, args := [.param 1], replacements := [2], failBlock := some 2 }) := rfl
  have hlo : fixMin ≤ (10 : Int) := by decide
  have hhi : (10 : Int) ≤ fixMax := by decide
  unfold FullSsa.step
  change (match (incAfterFullSsa.blocks 25)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec incRuntime incAfterFullSsa incS0 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, hlo, hhi,
    FullSsa.bindResults, State.advance, incS0, incS1, State.initial, State.withRegs, State.atPc]

private theorem incAfter_step1 :
    Sim.SsaToMach.FullTrace.step incRuntime (optimizePrograms [] incAfterFullSsa) w6wLayout incS1 =
      .next (incS1.charge incRuntime 1).1 incS2 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (incAfterFullSsa.blocks 25)[1]? =
      some (.control (.callWorker 3 [.i64] [.param 3] .tail)) := rfl
  unfold FullSsa.step
  change (match (incAfterFullSsa.blocks 25)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec incRuntime incAfterFullSsa incS1 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, callLocal, State.charge,
    State.currentModule, enterCall, CallRep.acceptsAll, CallRep.accepts,
    incS1, incS0, incS1c, incS2, State.initial, State.withRegs, State.atPc, RegFile.write,
    TracedStep.prepend]

private theorem incAfter_step2 :
    Sim.SsaToMach.FullTrace.step incRuntime (optimizePrograms [] incAfterFullSsa) w6wLayout incS2 =
      .next [] incS3 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (incAfterFullSsa.blocks 25)[3]? =
      some (.prim { op := .move, args := [.constant (.i64 15)], replacements := [6], failBlock := none }) := rfl
  unfold FullSsa.step
  change (match (incAfterFullSsa.blocks 25)[3]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec incRuntime incAfterFullSsa incS2 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval,
    FullSsa.bindResults, State.advance, incS2, incS3, State.withRegs, State.atPc]

private theorem incAfter_step3 :
    Sim.SsaToMach.FullTrace.step incRuntime (optimizePrograms [] incAfterFullSsa) w6wLayout incS3 =
      .next [] incS4 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (incAfterFullSsa.blocks 25)[4]? =
      some (.prim { op := .checkedI64 .add, args := [.param 1, .param 7], replacements := [7], failBlock := none }) := rfl
  have hchk : (Prim.checkedI64 .add).eval incRuntime 25 incS1c.process [.i64 10, .i64 15] =
      .values [.i64 25] incS1c.process [] := rfl
  unfold FullSsa.step
  change (match (incAfterFullSsa.blocks 25)[4]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec incRuntime incAfterFullSsa incS3 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
    FullSsa.bindResults, State.advance, incS3, incS2, incS4, State.withRegs, State.atPc,
    RegFile.write, hchk]

private theorem incAfter_step4 :
    Sim.SsaToMach.FullTrace.step incRuntime (optimizePrograms [] incAfterFullSsa) w6wLayout incS4 =
      .next [] incS5 := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (incAfterFullSsa.blocks 25)[5]? =
      some (.prim { op := .boxI64, args := [.param 8], replacements := [3], failBlock := none }) := rfl
  have hbox : Prim.boxI64.eval incRuntime 25 incS1c.process [.i64 25] =
      .values [.int 25] incS1c.process [] := rfl
  unfold FullSsa.step
  change (match (incAfterFullSsa.blocks 25)[5]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec incRuntime incAfterFullSsa incS4 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
    FullSsa.bindResults, State.advance, incS4, incS3, incS2, incS5, State.withRegs, State.atPc,
    RegFile.write, hbox]

private theorem incAfter_step5 :
    Sim.SsaToMach.FullTrace.step incRuntime (optimizePrograms [] incAfterFullSsa) w6wLayout incS5 =
      .done [.evReturn (.int 25)] (.returned (.int 25)) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have hb : (incAfterFullSsa.blocks 25)[6]? = some (.control (.retMany [.param 4])) := rfl
  unfold FullSsa.step
  change (match (incAfterFullSsa.blocks 25)[6]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec incRuntime incAfterFullSsa incS5 b) = _
  rw [hb]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues,
    incS5, incS4, incS3, incS2, State.withRegs, State.atPc, RegFile.write]

private theorem incMachOps_frag_a64 :
    ∀ (i : Nat) (op : mach.MachOp), incMachOps.val[i]? = some op → Sim.FragA64 op := by
  intro i op h
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals (try (simp [incMachOps] at h; subst h; simp [Sim.FragA64, Sim.A64Reg]))
  simp [incMachOps] at h

private theorem incMachOps_frag_x86 :
    ∀ (i : Nat) (op : mach.MachOp), incMachOps.val[i]? = some op → Sim.FragX86 op := by
  intro i op h
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i
  all_goals (try (simp [incMachOps] at h; subst h; simp [Sim.FragX86]))
  simp [incMachOps] at h

private theorem incMachOps_labels : Sim.LocalLabels incMachOps.val 0 := by
  have hn : ∀ i l, ¬ Sim.LabelAt incMachOps.val l i := by
    intro i l h
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> cases h
  refine ⟨fun i l h => (hn i l h).elim, fun i _ l h _ => (hn i l h).elim, ?_⟩
  intro i cc l h
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> cases cc <;> cases h

private def incM0 : Sim.MState := Sim.EndToEnd.exampleMachine
private def incM1 : Sim.MState := tripleMov incM0 10#u64
private def incM2 : Sim.MState := tripleAdd incM1 3#i32
private def incM3 : Sim.MState := tripleAdd incM2 3#i32
private def incM4 : Sim.MState := tripleAdd incM3 4#i32
private def incM5 : Sim.MState := tripleAdd incM4 5#i32

private def incSrcAt : Fin 6 → State Unit
  | ⟨0, _⟩ => incS0
  | ⟨1, _⟩ => incS1
  | ⟨2, _⟩ => incS2
  | ⟨3, _⟩ => incS3
  | ⟨4, _⟩ => incS4
  | ⟨5, _⟩ => incS5

private def incValAt : Fin 6 → BitVec 64
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 13
  | ⟨3, _⟩ => 16
  | ⟨4, _⟩ => 20
  | ⟨5, _⟩ => 25

private def incMachAt : Fin 6 → Sim.MState
  | ⟨0, _⟩ => incM0
  | ⟨1, _⟩ => incM1
  | ⟨2, _⟩ => incM2
  | ⟨3, _⟩ => incM3
  | ⟨4, _⟩ => incM4
  | ⟨5, _⟩ => incM5

private theorem incMachAt_regs (k : Fin 6) :
    (incMachAt k).regs 0 = incValAt k ∧
    (incMachAt k).regs 1 = incValAt k ∧
    (incMachAt k).regs 2 = incValAt k := by
  fin_cases k <;> exact ⟨by decide, by decide, by decide⟩

private theorem incValAt_inj {i j : Fin 6} (h : incValAt i = incValAt j) : i = j := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact ((by decide : _ ≠ _) h).elim

private def incMachSelection :
    MachOpSelection incMachOps.val incRuntime
      (Sim.SsaToMach.FullTrace.step incRuntime (optimizePrograms [] incAfterFullSsa) w6wLayout) where
  represents src s :=
    ∃ k : Fin 6, src = incSrcAt k ∧ s.1.pc = 3 * k.val ∧
      s.1.regs 0 = incValAt k ∧ s.1.regs 1 = incValAt k ∧ s.1.regs 2 = incValAt k ∧ s.2 = ()
  group s tr t :=
    ∃ k : Fin 5, s.1 = incMachAt k.castSucc ∧ t.1 = incMachAt k.succ ∧ s.2 = () ∧ t.2 = () ∧ tr = []
  stops s tr final :=
    s.1.pc = 15 ∧ s.1.regs 0 = 25 ∧ s.1.regs 1 = 25 ∧ s.1.regs 2 = 25 ∧ s.2 = () ∧
      tr = [.evReturn (.int 25)] ∧ final = .returned (.int 25)
  groupPath s tr t h := by
    rcases h with ⟨k, hs, ht, hw1, hw2, rfl⟩
    refine ⟨rfl, hw1.trans hw2.symm, ?_⟩
    rw [hs, ht]
    fin_cases k
    · exact mach_star_tripleMov rfl rfl rfl
    · exact mach_star_tripleAdd rfl rfl rfl
    · exact mach_star_tripleAdd rfl rfl rfl
    · exact mach_star_tripleAdd rfl rfl rfl
    · exact mach_star_tripleAdd rfl rfl rfl
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, _, _, rfl, rfl⟩ := h
    exact Or.inl ⟨.int 25, rfl, rfl⟩
  step src s tr t hrep hgrp := by
    rcases hrep with ⟨k0, rfl, hpc0, _, _, _, _⟩
    rcases hgrp with ⟨k, hs, ht, _, hw2, rfl⟩
    have hkeq : k0 = k.castSucc := by
      have hpc1 : (incMachAt k.castSucc).pc = 3 * k.val := by fin_cases k <;> rfl
      rw [hs, hpc1] at hpc0
      ext; simp [Fin.castSucc]; omega
    subst hkeq
    have hregs := incMachAt_regs k.succ
    have hpcSucc : (incMachAt k.succ).pc = 3 * k.succ.val := by fin_cases k <;> rfl
    fin_cases k
    · exact ⟨incS1, [], incAfter_step0,
        ⟨⟨1, by decide⟩, rfl, by rw [ht]; exact hpcSucc, by rw [ht]; exact hregs.1,
          by rw [ht]; exact hregs.2.1, by rw [ht]; exact hregs.2.2, hw2⟩, rfl⟩
    · exact ⟨incS2, (incS1.charge incRuntime 1).1, incAfter_step1,
        ⟨⟨2, by decide⟩, rfl, by rw [ht]; exact hpcSucc, by rw [ht]; exact hregs.1,
          by rw [ht]; exact hregs.2.1, by rw [ht]; exact hregs.2.2, hw2⟩,
        (eraseYields_charge_nil incRuntime incS1).symm⟩
    · exact ⟨incS3, [], incAfter_step2,
        ⟨⟨3, by decide⟩, rfl, by rw [ht]; exact hpcSucc, by rw [ht]; exact hregs.1,
          by rw [ht]; exact hregs.2.1, by rw [ht]; exact hregs.2.2, hw2⟩, rfl⟩
    · exact ⟨incS4, [], incAfter_step3,
        ⟨⟨4, by decide⟩, rfl, by rw [ht]; exact hpcSucc, by rw [ht]; exact hregs.1,
          by rw [ht]; exact hregs.2.1, by rw [ht]; exact hregs.2.2, hw2⟩, rfl⟩
    · exact ⟨incS5, [], incAfter_step4,
        ⟨⟨5, by decide⟩, rfl, by rw [ht]; exact hpcSucc, by rw [ht]; exact hregs.1,
          by rw [ht]; exact hregs.2.1, by rw [ht]; exact hregs.2.2, hw2⟩, rfl⟩
  finish src s tr final hrep hstop := by
    rcases hrep with ⟨k0, rfl, hpc0, _, _, _, _⟩
    obtain ⟨hpc1, _, _, _, _, rfl, rfl⟩ := hstop
    have hk5 : k0 = ⟨5, by decide⟩ := by ext; change k0.val = 5; omega
    subst hk5
    exact ⟨[.evReturn (.int 25)], incAfter_step5, rfl⟩

/-- Complete Part 2 end-to-end AArch64 witness (`opt.dualabi` + `opt.unbox`, zero `decodeOk` hypotheses):
decodes real 136-byte `.beam` binary `incBeamBytes`, runs real parameter-free
`opt.optimize_program_with_stats` (`stats.dual_abi = 1`, `stats.unboxed = 1`,
`stats.fell_back = false`, `incAfterProg ≠ incBeforeProg`), emits real 60-byte
AArch64 machine code `incA64Bytes`, and proves `ObservableTraceRefines`,
`VisiblePrefix`, `PreemptionCertificate`, and active AArch64 `x27` preemption
step bounds. -/
theorem example_dualabi_unbox_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := w6wSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 25) (.int 25)
    opt.optimize_program_with_stats incBeforeProg incWitness =
      ok (core.result.Result.Ok (incAfterProg, incExpectedStats)) ∧
    incExpectedStats.dual_abi = 1#u32 ∧
    incExpectedStats.unboxed = 1#u32 ∧
    incExpectedStats.fell_back = false ∧
    incAfterProg ≠ incBeforeProg ∧
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi incRuntime (a64RedsBackend e.buf.val)
          w6wPositiveCosts
          (Sim.SsaToMach.FullTrace.step incRuntime
            (optimizePrograms [] incAfterFullSsa) w6wLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 incMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = incA64Bytes ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending incMachOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS incMachOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram incLinkage incBeamBytes original ∧
      incCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces incLinkage incBeamBytes incRuntime
          (State.initial sourceEntry loopProcess incCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite incLinkage incBeamBytes incRuntime
            (State.initial sourceEntry loopProcess incCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep incRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep incRuntime
          (optimizePrograms [] incAfterFullSsa)))) ∧
      (∀ R, (∀ pc cost, w6wPositiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine w6wPositiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) w6wPositiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  refine ⟨incOpt_withStats_eval, rfl, rfl, rfl, incAfterProg_ne_incBeforeProg, ?_⟩
  obtain ⟨out, e, addr, pending, origBeam, sourceEntry, selected, native,
    he, hbad, haddr0, hp0, hpend, hsim, hbp, hentry, href, hinf, hpre, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_a64_charging
      incPipeline [] incLinkage incBeamBytes incRuntime trivial
      incBeamModule incBeamBytes_decode ⟨incFullBeam, incBeamModule_representable⟩
      incBeamBytes_decodeToFullSsa
      ⟨alloc.vec.Vec.new _⟩ incMachOps 0#u32 0#usize 0#u32
      incMachOps_frag_a64 incMachOps_labels
      (by simp [incMachOps]; scalar_tac) (by decide)
      (w6wSingleReturnAbi (fun s : Sim.A64St => s.x 0 = 25) (.int 25))
      w6wPositiveCosts w6wLayout incCall loopProcess
      (Or.inr ⟨rfl, rfl⟩)
      (fun v hv => by simp only [incCall, List.mem_singleton] at hv; subst hv; exact .int 10)
      (by simp [ExportedCall.entry, optimizePrograms, incAfterFullSsa_exports_eq, incCall, CallRep.accepts])
      incMachSelection.toCharging incM0 rfl rfl
      ⟨⟨0, by decide⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun addr pending m₀ m₁ m₂ cpu tr w₁ w₂ _ _ hm₀ hm₁ hgrp src hrep => by
        rcases hrep with ⟨k0, rfl, _, hr0, hr1, hr2, _⟩
        rcases hgrp with ⟨k, hs, _, hw1, _, _⟩
        have hregs1 := incMachAt_regs k.castSucc
        rw [← hs] at hregs1
        have hveq := a64_regs_triple_eq hm₀.2 hm₁.2 ⟨hr0, hr1, hr2⟩ hregs1
        have hkeq := incValAt_inj hveq
        subst hkeq
        have hpc1 : (incMachAt k.castSucc).pc = 3 * k.castSucc.val := by fin_cases k <;> rfl
        exact ⟨k.castSucc, rfl, by rw [hs]; exact hpc1, hregs1.1, hregs1.2.1, hregs1.2.2, hw1⟩)
      (fun addr pending m₀ m₁ cpu tr final w _ _ hm₀ hm₁ hstop src hrep => by
        rcases hrep with ⟨k0, rfl, _, hr0, hr1, hr2, _⟩
        obtain ⟨hpc1, h10, h11, h12, hw, _, _⟩ := hstop
        have hveq := a64_regs_triple_eq hm₀.2 hm₁.2 ⟨hr0, hr1, hr2⟩
          (show m₁.regs 0 = incValAt ⟨5, by decide⟩ ∧ m₁.regs 1 = incValAt ⟨5, by decide⟩ ∧
            m₁.regs 2 = incValAt ⟨5, by decide⟩ from ⟨h10, h11, h12⟩)
        have hkeq := incValAt_inj hveq
        subst hkeq
        exact ⟨⟨5, by decide⟩, rfl, hpc1, h10, h11, h12, hw⟩)
      (fun addr pending m cpu w v hpend hm hstop => by
        obtain ⟨hpc, hreg, _, _, _, htr, _⟩ := hstop
        injection htr with hv
        injection hv with hv'
        subst hv'
        have hp : pending m.pc = none := by rw [hpc]; exact hpend
        have hregs := hm.2
        rw [hp] at hregs
        exact ⟨(hregs.regs 0 (by unfold Sim.A64Reg; decide)).trans hreg, rfl⟩)
      (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, _, _, htr, _⟩ := hstop; cases htr)
  have heBuf : e.buf.val = incA64Bytes := by
    have h := incA64_emit_eval
    rw [he, Aeneas.Std.bind_ok] at h
    exact (by simpa using h : out.bad = false ∧ e.buf.val = incA64Bytes).2
  exact ⟨out, e, addr, pending, origBeam, sourceEntry, selected, native,
    he, hbad, heBuf, haddr0, hp0, hpend, hsim, hbp, hentry, href, hinf, hpre, hbound⟩

/-- Complete Part 2 end-to-end x86-64 witness (`opt.dualabi` + `opt.unbox`, zero `decodeOk` hypotheses):
symmetric x86-64 theorem emitting real 63-byte machine code `incX86Bytes` via
`encode.x86_64.emit_ops` with `cpu.r 0 = 25` and active `r14` preemption step bound. -/
theorem example_dualabi_unbox_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := w6wSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 25) (.int 25)
    opt.optimize_program_with_stats incBeforeProg incWitness =
      ok (core.result.Result.Ok (incAfterProg, incExpectedStats)) ∧
    incExpectedStats.dual_abi = 1#u32 ∧
    incExpectedStats.unboxed = 1#u32 ∧
    incExpectedStats.fell_back = false ∧
    incAfterProg ≠ incBeforeProg ∧
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi incRuntime (x86RedsBackend e.buf.val)
          w6wPositiveCosts
          (Sim.SsaToMach.FullTrace.step incRuntime
            (optimizePrograms [] incAfterFullSsa) w6wLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 incMachOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = incX86Bytes ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS incMachOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram incLinkage incBeamBytes original ∧
      incCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces incLinkage incBeamBytes incRuntime
          (State.initial sourceEntry loopProcess incCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite incLinkage incBeamBytes incRuntime
            (State.initial sourceEntry loopProcess incCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep incRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep incRuntime
          (optimizePrograms [] incAfterFullSsa)))) ∧
      (∀ R, (∀ pc cost, w6wPositiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine w6wPositiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) w6wPositiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  refine ⟨incOpt_withStats_eval, rfl, rfl, rfl, incAfterProg_ne_incBeforeProg, ?_⟩
  obtain ⟨out, e, addr, origBeam, sourceEntry, selected, native,
    he, hbad, haddr0, hsim, hbp, hentry, href, hinf, hpre, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_x86_charging
      incPipeline [] incLinkage incBeamBytes incRuntime trivial
      incBeamModule incBeamBytes_decode ⟨incFullBeam, incBeamModule_representable⟩
      incBeamBytes_decodeToFullSsa
      ⟨alloc.vec.Vec.new _⟩ incMachOps 0#u32 0#usize 0#u32
      incMachOps_frag_x86 incMachOps_labels
      (by simp [incMachOps]; scalar_tac) (by decide)
      (w6wSingleReturnAbi (fun s : Sim.X86St => s.r 0 = 25) (.int 25))
      w6wPositiveCosts w6wLayout incCall loopProcess
      (Or.inr ⟨rfl, rfl⟩)
      (fun v hv => by simp only [incCall, List.mem_singleton] at hv; subst hv; exact .int 10)
      (by simp [ExportedCall.entry, optimizePrograms, incAfterFullSsa_exports_eq, incCall, CallRep.accepts])
      incMachSelection.toCharging incM0 rfl
      ⟨⟨0, by decide⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
      (fun addr m₀ m₁ m₂ cpu tr w₁ w₂ hm₀ hm₁ hgrp src hrep => by
        rcases hrep with ⟨k0, rfl, _, hr0, _, _, _⟩
        rcases hgrp with ⟨k, hs, _, hw1, _, _⟩
        have hregs1 := incMachAt_regs k.castSucc
        rw [← hs] at hregs1
        have hveq : incValAt k0 = incValAt k.castSucc :=
          (hr0.symm.trans ((hm₀.2.regs 0 (by decide)).symm.trans (hm₁.2.regs 0 (by decide)))).trans hregs1.1
        have hkeq := incValAt_inj hveq
        subst hkeq
        have hpc1 : (incMachAt k.castSucc).pc = 3 * k.castSucc.val := by fin_cases k <;> rfl
        exact ⟨k.castSucc, rfl, by rw [hs]; exact hpc1, hregs1.1, hregs1.2.1, hregs1.2.2, hw1⟩)
      (fun addr m₀ m₁ cpu tr final w hm₀ hm₁ hstop src hrep => by
        rcases hrep with ⟨k0, rfl, _, hr0, _, _, _⟩
        obtain ⟨hpc1, h10, h11, h12, hw, _, _⟩ := hstop
        have hveq : incValAt k0 = incValAt ⟨5, by decide⟩ :=
          (hr0.symm.trans ((hm₀.2.regs 0 (by decide)).symm.trans (hm₁.2.regs 0 (by decide)))).trans h10
        have hkeq := incValAt_inj hveq
        subst hkeq
        exact ⟨⟨5, by decide⟩, rfl, hpc1, h10, h11, h12, hw⟩)
      (fun addr m cpu w v hm hstop => by
        obtain ⟨_, hreg, _, _, _, htr, _⟩ := hstop
        injection htr with hv
        injection hv with hv'
        subst hv'
        exact ⟨(hm.2.regs 0 (by decide)).trans hreg, rfl⟩)
      (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, _, _, htr, _⟩ := hstop; cases htr)
  have heBuf : e.buf.val = incX86Bytes := by
    have h := incX86_emit_eval
    rw [he, Aeneas.Std.bind_ok] at h
    exact (by simpa using h : out.bad = false ∧ e.buf.val = incX86Bytes).2
  exact ⟨out, e, addr, origBeam, sourceEntry, selected, native,
    he, hbad, heBuf, haddr0, hsim, hbp, hentry, href, hinf, hpre, hbound⟩

end BeamcProofs.Opt.FullPassSound.SroaGvnAndDualAbiWitnesses
