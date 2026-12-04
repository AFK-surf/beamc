import BeamcProofs.Opt.FullPassSound.All12.SpecLoopOptCbv

namespace BeamcProofs.Opt.FullPassSound.SpecLoopRefinement

open Aeneas Aeneas.Std Result beamc_core BeamcCore.Opt
open Frontend Spec FullMachine
open Sim.BeamToSsa (decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Opt.Extracted
open BeamcProofs.Opt.FullPassSound.CheckedFactsBridge
open BeamcProofs.Opt.FullPassSound.SpecLoopCheckedFactsCbv

/-! # Wave 3.6y Full-Input Semantics, Overflow/Bignum Deopt Witnesses, & `CheckedFactsBridge` Non-Vacuity

Establishes:
1. `bumpFullSsa`, `bumpBeforeFullSsa`, `bumpAfterFullSsa` and exact export/closure tables.
2. Full-input (`∀ arg : FullVal`) exact `TerminatesObs` agreement across all three programs
   for `bumpOutcome arg` (fixnum `1` -> `.int 3`, other int `n` -> `.int (n + 1)`,
   non-int -> `badarith`).
3. Explicit standalone deopt witnesses on `bumpAfterFullSsa`:
   - `bumpAfterFullSsa_bignum_entry_deopt`: bignum input `fixMax + 1` takes preheader `b6`
     (`UnboxI64` failure -> `callWorker 22` cloned resume worker `fn 1`) and returns exact
     bignum `.int (fixMax + 2)`.
   - `bumpAfterFullSsa_i64_overflow_deopt`: speculative `checkedI64 .add` at PC 6 on
     `Int64.maxValue + 1` overflows -> takes deopt block `b5` (PC 15..18: `BoxI64` +
     `callWorker 22` cloned resume worker `fn 1`) and returns exact Erlang bignum
     `.int (Int64.maxValue.toInt + 1)`.
4. Non-vacuous concrete `CheckedFactsBridge` instantiation `bump_checked_facts_bridge_witness`
   consuming real `opt.wf.check_program` (`bumpWf_eval`) and real `opt.facts.check`
   (`bumpFactsCheck_eval`, `v2 ∈ SmallInt [1, 1]`) with zero external `ValueFacts` or
   `StableInstalledFacts` hypotheses. -/

/-- Exact termination + erased observable trace witness. -/
structure TerminatesObs {World : Type} (runtime : Runtime World)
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

theorem TerminatesObs.done {World : Type} {runtime : Runtime World} {p : FullSsa.Program}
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

theorem TerminatesObs.step {World : Type} {runtime : Runtime World} {p : FullSsa.Program}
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

theorem TerminatesObs.refines {World : Type} {runtime : Runtime World}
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

theorem eraseRuntimeEvents_charge_nil {slice budget cost : Nat} {tr : Trace} {reds' : Nat}
    (h : Spec.charge slice budget cost = (tr, reds')) : eraseRuntimeEvents tr = [] := by
  unfold Spec.charge at h
  split at h <;> cases h <;> rfl

def bumpExternal : Exports := fun _ _ _ => .undefined

def bumpFullBeam : FullBeam.Program :=
  (projectModule bumpLinkage bumpBeamModule []).get (by rfl)

theorem bumpBeamModule_representable :
    DecodedModuleRefines bumpLinkage bumpBeamModule bumpFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule bumpLinkage bumpBeamModule literals)) = ok (some bumpFullBeam)
  simp only [bind_tc_eq, bind_ok]
  exact congrArg ok (Option.some_get _).symm

def bumpFullSsa : FullSsa.Program := compile bumpFullBeam

theorem bumpBeamBytes_decodeToFullSsa :
    decodeToFullSsa bumpLinkage bumpBeamBytes = ok (.Ok (some bumpFullSsa)) :=
  Sim.BeamToSsa.decodeToFullSsa_of_byteProgram
    ⟨bumpBeamModule, bumpBeamBytes_decode, bumpBeamModule_representable⟩

def bumpBeforeFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program bumpBeforeProg bumpExternal).get (by rfl)

def bumpAfterFullSsa : FullSsa.Program :=
  (CoreToFullSsa.program bumpAfterProg bumpExternal).get (by rfl)

theorem bumpBeforeProg_lower :
    CoreToFullSsa.program bumpBeforeProg bumpExternal = some bumpBeforeFullSsa :=
  (Option.some_get _).symm

theorem bumpAfterProg_lower :
    CoreToFullSsa.program bumpAfterProg bumpExternal = some bumpAfterFullSsa :=
  (Option.some_get _).symm

theorem bumpFullSsa_exports_eq (m n a : Nat) :
    bumpFullSsa.exports m n a =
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

theorem bumpBeforeFullSsa_exports_eq (m n a : Nat) :
    bumpBeforeFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined := by
  by_cases hcond : m = 25 ∧ n = 26 ∧ a = 1
  · rcases hcond with ⟨rfl, rfl, rfl⟩; rfl
  · change (match [(25#u32, 26#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined
    simp [hcond]

theorem bumpAfterFullSsa_exports_eq (m n a : Nat) :
    bumpAfterFullSsa.exports m n a =
      if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined := by
  by_cases hcond : m = 25 ∧ n = 26 ∧ a = 1
  · rcases hcond with ⟨rfl, rfl, rfl⟩; rfl
  · change (match [(25#u32, 26#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = if m = 25 ∧ n = 26 ∧ a = 1 then .function 0 else .undefined
    simp [hcond]

theorem bumpFullSsa_funs_eq : bumpFullSsa.funs = fun _ _ => none := by
  funext m i
  change (if m = 25 then ([] : List (Nat × LocalFunEntry)).lookup i else none) = none
  split <;> rfl

theorem bumpBeforeFullSsa_funs_eq : bumpBeforeFullSsa.funs = fun _ _ => none := by
  funext m i
  rcases i with _ | i
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [bumpBeforeFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [bumpBeforeFn, hm]
  · rfl

theorem bumpAfterFullSsa_funs_eq : bumpAfterFullSsa.funs = fun _ _ => none := by
  funext m i
  rcases i with _ | _ | i
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [bumpAfterFn0, bumpAfterFn1][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [bumpAfterFn0, bumpBeforeFn, hm]
  · by_cases hm : m = 25
    · subst hm; rfl
    · change (do
        let f ← [bumpAfterFn0, bumpAfterFn1][1]?
        if f.id.val ≠ 1 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [bumpAfterFn1, hm]
  · rfl

/-- Unified observable outcome of `m:bump/1` for every `arg : FullVal`. -/
def bumpOutcome (arg : FullVal) : Final × Trace :=
  match arg with
  | .int n =>
    let res := if n = 1 then FullVal.int 3 else FullVal.int (n + 1)
    (.returned res, [.evReturn res])
  | _ =>
    let exc : Exception := ⟨.error, .atom atomBadarith, .nil⟩
    (.exited exc, [.evExit exc])

@[local simp] private theorem primEval_add_int {World : Type} (runtime : Runtime World)
    (modAtom : Nat) (process : Process World) (a b : Int) :
    Prim.add.eval runtime modAtom process [.int a, .int b] = .values [.int (a + b)] process := rfl

private theorem primEval_add_nonint {World : Type} (runtime : Runtime World)
    (modAtom : Nat) (process : Process World) (v : FullVal) (b : Int) (h : ∀ n, v ≠ .int n) :
    Prim.add.eval runtime modAtom process [v, .int b] =
      .failed ⟨.error, .atom atomBadarith, .nil⟩ process := by
  cases v with
  | int n => exact absurd rfl (h n)
  | _ => rfl

private theorem int64_toInt_ofInt_eq {n : Int}
    (hlo : Int64.minValue.toInt ≤ n) (hhi : n ≤ Int64.maxValue.toInt) :
    (Int64.ofInt n).toInt = n := by
  have hmin : Int64.minValue.toInt = -9223372036854775808 := rfl
  have hmax : Int64.maxValue.toInt = 9223372036854775807 := rfl
  rw [Int64.toInt_ofInt]
  change n.bmod 18446744073709551616 = n
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem primEval_checkedI64_add {World : Type} (runtime : Runtime World)
    (modAtom : Nat) (process : Process World) (a b : Int64)
    (hlo : Int64.minValue.toInt ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt ≤ Int64.maxValue.toInt) :
    (Prim.checkedI64 .add).eval runtime modAtom process [.i64 a, .i64 b] =
      .values [.i64 (Int64.ofInt (a.toInt + b.toInt))] process := by
  change (if Int64.minValue.toInt ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt ≤ Int64.maxValue.toInt
    then PrimOutcome.values [.i64 (Int64.ofInt (a.toInt + b.toInt))] process
    else PrimOutcome.failed ⟨.error, .atom atomBadarith, .nil⟩ process) = _
  simp only [hlo, hhi, and_self, ↓reduceIte]

/-! ## Section 1: `bumpFullSsa` Full-Input Termination -/

private theorem bumpFullSsa_terminates_int_ne {World : Type} (runtime : Runtime World)
    (process : Process World) (n : Int) (hne : n ≠ 1) :
    TerminatesObs runtime bumpFullSsa (State.initial ⟨25, 2⟩ process [.int n])
      (.returned (.int (n + 1))) [.evReturn (.int (n + 1))] := by
  let s0 := State.initial ⟨25, 2⟩ process [.int n]
  let s1 := s0.atPc 3
  let s2 := (s1.withRegs (s1.frame.regs.write 1 (.int (n + 1)))).atPc 4
  let s3 := s2.atPc 7
  let s4 := s3.atPc 8
  let s5 := (s4.withRegs (s4.frame.regs.write 0 (.int (n + 1)))).atPc 9
  have h0 : FullSsa.step runtime bumpFullSsa s0 = .next [] s1 := by
    have hb : (bumpFullSsa.blocks 25)[2]? = some (.control (.branch 3)) := by cbv
    unfold FullSsa.step
    change (match (bumpFullSsa.blocks 25)[2]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpFullSsa s0 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, jump, s0, s1, State.initial, State.atPc]
  have h1 : FullSsa.step runtime bumpFullSsa s1 = .next [] s2 := by
    have hb : (bumpFullSsa.blocks 25)[3]? =
        some (.prim { op := .add, args := [.param 1, .constant (.int 1)], replacements := [1], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpFullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpFullSsa s1 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, primEval_add_int, FullSsa.bindResults,
      State.advance, s1, s0, s2, State.initial, State.withRegs, State.atPc]
  have h2 : FullSsa.step runtime bumpFullSsa s2 = .next [] s3 := by
    have hb : (bumpFullSsa.blocks 25)[4]? =
        some (.prim { op := .requireExact, args := [.param 1, .constant (.int 1)], replacements := [], failBlock := some 7 }) := by cbv
    unfold FullSsa.step
    change (match (bumpFullSsa.blocks 25)[4]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpFullSsa s2 b) = _
    rw [hb]
    have hneq : (FullVal.int n).exactEq (.int 1) = false := by simp [FullVal.exactEq, hne]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, jump, TracedStep.prepend,
      s2, s1, s0, s3, State.initial, State.withRegs, State.atPc, RegFile.write, hneq]
  have h3 : FullSsa.step runtime bumpFullSsa s3 = .next [] s4 := by
    have hb : (bumpFullSsa.blocks 25)[7]? = some (.control (.branch 8)) := by cbv
    unfold FullSsa.step
    change (match (bumpFullSsa.blocks 25)[7]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpFullSsa s3 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, jump, s3, s4, State.atPc]
  have h4 : FullSsa.step runtime bumpFullSsa s4 = .next [] s5 := by
    have hb : (bumpFullSsa.blocks 25)[8]? =
        some (.prim { op := .move, args := [.param 2], replacements := [0], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpFullSsa.blocks 25)[8]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpFullSsa s4 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
      State.advance, s4, s3, s2, s5, State.withRegs, State.atPc, RegFile.write]
  have h5 : FullSsa.step runtime bumpFullSsa s5 = .done [.evReturn (.int (n + 1))] (.returned (.int (n + 1))) := by
    have hb : (bumpFullSsa.blocks 25)[9]? = some (.control (.ret (.param 1))) := by cbv
    unfold FullSsa.step
    change (match (bumpFullSsa.blocks 25)[9]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpFullSsa s5 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValue, returnValues,
      s5, s4, s3, s2, s1, s0, State.initial, State.withRegs, State.atPc, RegFile.write]
  exact .step h0 rfl (.step h1 rfl (.step h2 rfl (.step h3 rfl (.step h4 rfl (.done h5 rfl)))))

theorem bumpFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    TerminatesObs runtime bumpFullSsa (State.initial ⟨25, 2⟩ process [arg])
      (bumpOutcome arg).1 (bumpOutcome arg).2 := by
  let s0 := State.initial ⟨25, 2⟩ process [arg]
  let s1 := s0.atPc 3
  have h0 : FullSsa.step runtime bumpFullSsa s0 = .next [] s1 := by
    have hb : (bumpFullSsa.blocks 25)[2]? = some (.control (.branch 3)) := by cbv
    unfold FullSsa.step
    change (match (bumpFullSsa.blocks 25)[2]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpFullSsa s0 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, jump, s0, s1, State.initial, State.atPc]
  have hb3 : (bumpFullSsa.blocks 25)[3]? =
      some (.prim { op := .add, args := [.param 1, .constant (.int 1)], replacements := [1], failBlock := none }) := by cbv
  cases arg with
  | int n =>
    by_cases h1eq : n = 1
    · subst h1eq
      let s2 := (s1.withRegs (s1.frame.regs.write 1 (.int 2))).atPc 4
      let s3 := s2.atPc 5
      let s4 := (s3.withRegs (s3.frame.regs.write 0 (.int 2))).atPc 6
      rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trC, reds'⟩
      have herC : eraseRuntimeEvents trC = [] := eraseRuntimeEvents_charge_nil hch
      let process' : Process World := { process with reds := reds' }
      let s5 := State.initial ⟨25, 2⟩ process' [.int 2]
      have h1 : FullSsa.step runtime bumpFullSsa s1 = .next [] s2 := by
        unfold FullSsa.step
        change (match (bumpFullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpFullSsa s1 b) = _
        rw [hb3]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, primEval_add_int, FullSsa.bindResults,
          State.advance, s1, s0, s2, State.initial, State.withRegs, State.atPc]
      have h2 : FullSsa.step runtime bumpFullSsa s2 = .next [] s3 := by
        have hb : (bumpFullSsa.blocks 25)[4]? =
            some (.prim { op := .requireExact, args := [.param 1, .constant (.int 1)], replacements := [], failBlock := some 7 }) := by cbv
        unfold FullSsa.step
        change (match (bumpFullSsa.blocks 25)[4]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpFullSsa s2 b) = _
        rw [hb]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
          FullVal.exactEq, State.advance, State.withRegs, s2, s1, s0, s3, State.initial, State.atPc, RegFile.write]
      have h3 : FullSsa.step runtime bumpFullSsa s3 = .next [] s4 := by
        have hb : (bumpFullSsa.blocks 25)[5]? =
            some (.prim { op := .move, args := [.param 2], replacements := [0], failBlock := none }) := by cbv
        unfold FullSsa.step
        change (match (bumpFullSsa.blocks 25)[5]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpFullSsa s3 b) = _
        rw [hb]
        simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults,
          State.advance, s3, s2, s4, State.withRegs, State.atPc, RegFile.write]
      have h4 : FullSsa.step runtime bumpFullSsa s4 = .next trC s5 := by
        have hb : (bumpFullSsa.blocks 25)[6]? = some (.control (.callDirect 2 [.param 1] .tail)) := by cbv
        unfold FullSsa.step
        change (match (bumpFullSsa.blocks 25)[6]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpFullSsa s4 b) = _
        rw [hb]
        simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, callLocal, State.charge,
          State.currentModule, enterCall, TracedStep.prepend, s4, s3, s2, s1, s0, s5, process',
          State.initial, State.withRegs, State.atPc, RegFile.write, hch]
      simpa [bumpOutcome] using .step h0 rfl (.step h1 rfl (.step h2 rfl (.step h3 rfl (.step h4 herC
        (bumpFullSsa_terminates_int_ne runtime process' 2 (by omega))))))
    · simpa [bumpOutcome, h1eq] using bumpFullSsa_terminates_int_ne runtime process n h1eq
  | _ =>
    have h1 : FullSsa.step runtime bumpFullSsa s1 =
        .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩] (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
      unfold FullSsa.step
      change (match (bumpFullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpFullSsa s1 b) = _
      rw [hb3]
      simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule,
        s1, s0, State.initial, State.atPc]
      rw [primEval_add_nonint _ _ _ _ _ (by intro _ h; cases h)]
      simp [State.raise, unwind, TracedStep.prepend]
    exact .step h0 rfl (.done h1 rfl)

/-! ## Section 2: `bumpBeforeFullSsa` Full-Input Termination -/

private theorem bumpBeforeFullSsa_from_pc1_int_ne {World : Type} (runtime : Runtime World)
    (process : Process World) (regs : RegFile) (n : Int) (hr2 : regs 2 = some (.int n))
    (hfix : fixMin ≤ n ∧ n ≤ fixMax) (hne : n ≠ 1) :
    TerminatesObs runtime bumpBeforeFullSsa
      ⟨⟨⟨25, 1⟩, regs, [], none⟩, [], process⟩
      (.returned (.int (n + 1))) [.evReturn (.int (n + 1))] := by
  let s1 : State World := ⟨⟨⟨25, 1⟩, regs, [], none⟩, [], process⟩
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trR, reds'⟩
  have herR : eraseRuntimeEvents trR = [] := eraseRuntimeEvents_charge_nil hch
  let s2 : State World := { (s1.atPc 2) with process := { process with reds := reds' } }
  let s3 : State World := (s2.withRegs (s2.frame.regs.write 3 (.int 1))).atPc 3
  let s4 : State World := (s3.withRegs (s3.frame.regs.write 5 (.i64 (Int64.ofInt n)))).atPc 4
  let s5 : State World := (s4.withRegs (s4.frame.regs.write 4 (.int (n + 1)))).atPc 5
  let s6 : State World := (s5.withRegs (s5.frame.regs.write 6 (.i64 1))).atPc 6
  have hcmp : (Int64.ofInt n == (1 : Int64)) = false := by
    have hlo : Int64.minValue.toInt ≤ n := Int.le_trans (by decide) hfix.1
    have hhi : n ≤ Int64.maxValue.toInt := Int.le_trans hfix.2 (by decide)
    cases hc : (Int64.ofInt n == (1 : Int64)) with
    | false => rfl
    | true =>
      have heq := congrArg Int64.toInt (eq_of_beq hc)
      rw [int64_toInt_ofInt_eq hlo hhi] at heq
      exact (hne heq).elim
  let s7 : State World := (s6.withRegs (s6.frame.regs.write 7 (.bool false))).atPc 7
  let s8 : State World := s7.atPc 8
  have h1 : FullSsa.step runtime bumpBeforeFullSsa s1 = .next trR s2 := by
    have hb : (bumpBeforeFullSsa.blocks 25)[1]? = some (.control (.checkReductions 1)) := by cbv
    unfold FullSsa.step
    change (match (bumpBeforeFullSsa.blocks 25)[1]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s1 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, State.charge, State.advance, s1, s2, State.atPc, hch]
  have h2 : FullSsa.step runtime bumpBeforeFullSsa s2 = .next [] s3 := by
    have hb : (bumpBeforeFullSsa.blocks 25)[2]? =
        some (.prim { op := .move, args := [.constant (.int 1)], replacements := [3], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpBeforeFullSsa.blocks 25)[2]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s2 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s2, s3, State.withRegs, State.atPc]
  have h3 : FullSsa.step runtime bumpBeforeFullSsa s3 = .next [] s4 := by
    have hb : (bumpBeforeFullSsa.blocks 25)[3]? =
        some (.prim { op := .unboxI64, args := [.param 3], replacements := [5], failBlock := some 10 }) := by cbv
    unfold FullSsa.step
    change (match (bumpBeforeFullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s3 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s3, s2, s1, s4, State.withRegs, State.atPc, RegFile.write, hr2, hfix]
  have h4 : FullSsa.step runtime bumpBeforeFullSsa s4 = .next [] s5 := by
    have hb : (bumpBeforeFullSsa.blocks 25)[4]? =
        some (.prim { op := .add, args := [.param 3, .param 4], replacements := [4], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpBeforeFullSsa.blocks 25)[4]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s4 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, primEval_add_int, FullSsa.bindResults, State.advance, s4, s3, s2, s1, s5, State.withRegs, State.atPc, RegFile.write, hr2]
  have h5 : FullSsa.step runtime bumpBeforeFullSsa s5 = .next [] s6 := by
    have hb : (bumpBeforeFullSsa.blocks 25)[5]? =
        some (.prim { op := .move, args := [.constant (.i64 1)], replacements := [6], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpBeforeFullSsa.blocks 25)[5]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s5 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s5, s6, State.withRegs, State.atPc]
  have h6 : FullSsa.step runtime bumpBeforeFullSsa s6 = .next [] s7 := by
    have hb : (bumpBeforeFullSsa.blocks 25)[6]? =
        some (.prim { op := .cmpI64Eq, args := [.param 6, .param 7], replacements := [7], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpBeforeFullSsa.blocks 25)[6]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s6 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s6, s5, s4, s7, State.withRegs, State.atPc, RegFile.write, hcmp]
  have h7 : FullSsa.step runtime bumpBeforeFullSsa s7 = .next [] s8 := by
    have hb : (bumpBeforeFullSsa.blocks 25)[7]? =
        some (.control (.condBr (.param 8) { target := 9, arguments := [] } { target := 8, arguments := [] })) := by cbv
    unfold FullSsa.step
    change (match (bumpBeforeFullSsa.blocks 25)[7]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s7 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, s7, s8, State.withRegs, State.atPc, RegFile.write]
  have h8 : FullSsa.step runtime bumpBeforeFullSsa s8 = .done [.evReturn (.int (n + 1))] (.returned (.int (n + 1))) := by
    have hb : (bumpBeforeFullSsa.blocks 25)[8]? = some (.control (.retMany [.param 5])) := by cbv
    unfold FullSsa.step
    change (match (bumpBeforeFullSsa.blocks 25)[8]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s8 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues, s8, s7, s6, s5, s4, s3, s2, s1, State.withRegs, State.atPc, RegFile.write]
  exact .step h1 herR (.step h2 rfl (.step h3 rfl (.step h4 rfl (.step h5 rfl (.step h6 rfl (.step h7 rfl (.done h8 rfl)))))))

theorem bumpBeforeFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal) :
    TerminatesObs runtime bumpBeforeFullSsa (State.initial ⟨25, 0⟩ process [arg])
      (bumpOutcome arg).1 (bumpOutcome arg).2 := by
  let s0 := State.initial ⟨25, 0⟩ process [arg]
  let regs1 := s0.frame.regs.write 2 arg
  let s1 : State World := ⟨⟨⟨25, 1⟩, regs1, [], none⟩, [], process⟩
  have h0 : FullSsa.step runtime bumpBeforeFullSsa s0 = .next [] s1 := by
    have hb : (bumpBeforeFullSsa.blocks 25)[0]? =
        some (.control (.condBr (.constant (.bool true)) { target := 1, arguments := [(2, .param 1)] } { target := 1, arguments := [(2, .param 1)] })) := by cbv
    unfold FullSsa.step
    change (match (bumpBeforeFullSsa.blocks 25)[0]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s0 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, s0, s1, regs1, State.initial, State.withRegs, State.atPc]
  refine .step h0 rfl ?_
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trR, reds'⟩
  have herR : eraseRuntimeEvents trR = [] := eraseRuntimeEvents_charge_nil hch
  let s2 : State World := { (s1.atPc 2) with process := { process with reds := reds' } }
  let s3 : State World := (s2.withRegs (s2.frame.regs.write 3 (.int 1))).atPc 3
  have h1 : FullSsa.step runtime bumpBeforeFullSsa s1 = .next trR s2 := by
    have hb : (bumpBeforeFullSsa.blocks 25)[1]? = some (.control (.checkReductions 1)) := by cbv
    unfold FullSsa.step
    change (match (bumpBeforeFullSsa.blocks 25)[1]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s1 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, State.charge, State.advance, s1, s2, State.atPc, hch]
  have h2 : FullSsa.step runtime bumpBeforeFullSsa s2 = .next [] s3 := by
    have hb : (bumpBeforeFullSsa.blocks 25)[2]? =
        some (.prim { op := .move, args := [.constant (.int 1)], replacements := [3], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpBeforeFullSsa.blocks 25)[2]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s2 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s2, s3, State.withRegs, State.atPc]
  have hb3 : (bumpBeforeFullSsa.blocks 25)[3]? =
      some (.prim { op := .unboxI64, args := [.param 3], replacements := [5], failBlock := some 10 }) := by cbv
  have hb10 : (bumpBeforeFullSsa.blocks 25)[10]? =
      some (.prim { op := .add, args := [.param 3, .param 4], replacements := [8], failBlock := none }) := by cbv
  cases arg with
  | int n =>
    by_cases hfix : fixMin ≤ n ∧ n ≤ fixMax
    · by_cases h1eq : n = 1
      · subst h1eq
        let s4 : State World := (s3.withRegs (s3.frame.regs.write 5 (.i64 1))).atPc 4
        let s5 : State World := (s4.withRegs (s4.frame.regs.write 4 (.int 2))).atPc 5
        let s6 : State World := (s5.withRegs (s5.frame.regs.write 6 (.i64 1))).atPc 6
        let s7 : State World := (s6.withRegs (s6.frame.regs.write 7 (.bool true))).atPc 7
        let s9 : State World := s7.atPc 9
        rcases hch2 : Spec.charge runtime.sliceReds reds' 1 with ⟨trR2, reds2⟩
        have herR2 : eraseRuntimeEvents trR2 = [] := eraseRuntimeEvents_charge_nil hch2
        let regs1' := s9.frame.regs.write 2 (.int 2)
        let s1' : State World := ⟨⟨⟨25, 1⟩, regs1', [], none⟩, [], { process with reds := reds2 }⟩
        have h3 : FullSsa.step runtime bumpBeforeFullSsa s3 = .next [] s4 := by
          unfold FullSsa.step
          change (match (bumpBeforeFullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s3 b) = _
          rw [hb3]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s3, s2, s1, regs1, s4, State.withRegs, State.atPc, RegFile.write, hfix]
        have h4 : FullSsa.step runtime bumpBeforeFullSsa s4 = .next [] s5 := by
          have hb : (bumpBeforeFullSsa.blocks 25)[4]? = some (.prim { op := .add, args := [.param 3, .param 4], replacements := [4], failBlock := none }) := by cbv
          unfold FullSsa.step
          change (match (bumpBeforeFullSsa.blocks 25)[4]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s4 b) = _
          rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, primEval_add_int, FullSsa.bindResults, State.advance, s4, s3, s2, s1, regs1, s5, State.withRegs, State.atPc, RegFile.write]
        have h5 : FullSsa.step runtime bumpBeforeFullSsa s5 = .next [] s6 := by
          have hb : (bumpBeforeFullSsa.blocks 25)[5]? = some (.prim { op := .move, args := [.constant (.i64 1)], replacements := [6], failBlock := none }) := by cbv
          unfold FullSsa.step
          change (match (bumpBeforeFullSsa.blocks 25)[5]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s5 b) = _
          rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s5, s6, State.withRegs, State.atPc]
        have h6 : FullSsa.step runtime bumpBeforeFullSsa s6 = .next [] s7 := by
          have hb : (bumpBeforeFullSsa.blocks 25)[6]? = some (.prim { op := .cmpI64Eq, args := [.param 6, .param 7], replacements := [7], failBlock := none }) := by cbv
          unfold FullSsa.step
          change (match (bumpBeforeFullSsa.blocks 25)[6]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s6 b) = _
          rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s6, s5, s4, s7, State.withRegs, State.atPc, RegFile.write]
        have h7 : FullSsa.step runtime bumpBeforeFullSsa s7 = .next [] s9 := by
          have hb : (bumpBeforeFullSsa.blocks 25)[7]? = some (.control (.condBr (.param 8) { target := 9, arguments := [] } { target := 8, arguments := [] })) := by cbv
          unfold FullSsa.step
          change (match (bumpBeforeFullSsa.blocks 25)[7]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s7 b) = _
          rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, s7, s9, State.withRegs, State.atPc, RegFile.write]
        have h9 : FullSsa.step runtime bumpBeforeFullSsa s9 = .next trR2 s1' := by
          have hb : (bumpBeforeFullSsa.blocks 25)[9]? = some (.control (.condBr (.constant (.bool true)) { target := 1, arguments := [(2, .param 5)] } { target := 1, arguments := [(2, .param 5)] })) := by cbv
          unfold FullSsa.step
          change (match (bumpBeforeFullSsa.blocks 25)[9]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s9 b) = _
          rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, State.charge, s9, s7, s6, s5, s4, s3, s2, s1, s1', regs1', State.withRegs, State.atPc, RegFile.write, hch2]
        simpa [bumpOutcome] using .step h1 herR (.step h2 rfl (.step h3 rfl (.step h4 rfl (.step h5 rfl (.step h6 rfl (.step h7 rfl (.step h9 herR2
          (bumpBeforeFullSsa_from_pc1_int_ne runtime { process with reds := reds2 } regs1' 2
            (by simp [regs1', RegFile.write]) (by decide) (by omega)))))))))
      · simpa [bumpOutcome, h1eq] using bumpBeforeFullSsa_from_pc1_int_ne runtime process regs1 n (by simp [regs1, RegFile.write]) hfix h1eq
    · have hne1 : n ≠ 1 := by intro h; subst h; exact hfix (by decide)
      let s10 : State World := s3.atPc 10
      let s11 : State World := (s10.withRegs (s10.frame.regs.write 8 (.int (n + 1)))).atPc 11
      have h3 : FullSsa.step runtime bumpBeforeFullSsa s3 = .next [] s10 := by
        unfold FullSsa.step
        change (match (bumpBeforeFullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s3 b) = _
        rw [hb3]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, jump, TracedStep.prepend, s3, s2, s1, regs1, s10, State.withRegs, State.atPc, RegFile.write, hfix]
      have h10 : FullSsa.step runtime bumpBeforeFullSsa s10 = .next [] s11 := by
        unfold FullSsa.step
        change (match (bumpBeforeFullSsa.blocks 25)[10]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s10 b) = _
        rw [hb10]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, primEval_add_int, FullSsa.bindResults, State.advance, s10, s3, s2, s1, regs1, s11, State.withRegs, State.atPc, RegFile.write]
      have h11 : FullSsa.step runtime bumpBeforeFullSsa s11 = .done [.evReturn (.int (n + 1))] (.returned (.int (n + 1))) := by
        have hb : (bumpBeforeFullSsa.blocks 25)[11]? = some (.control (.retMany [.param 9])) := by cbv
        unfold FullSsa.step
        change (match (bumpBeforeFullSsa.blocks 25)[11]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s11 b) = _
        rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues, s11, s10, s3, s2, s1, State.withRegs, State.atPc, RegFile.write]
      simpa [bumpOutcome, hne1] using .step h1 herR (.step h2 rfl (.step h3 rfl (.step h10 rfl (.done h11 rfl))))
  | _ =>
    let s10 : State World := s3.atPc 10
    have h3 : FullSsa.step runtime bumpBeforeFullSsa s3 = .next [] s10 := by
      unfold FullSsa.step
      change (match (bumpBeforeFullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s3 b) = _
      rw [hb3]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, jump, TracedStep.prepend, s3, s2, s1, regs1, s10, State.withRegs, State.atPc, RegFile.write]
    have h10 : FullSsa.step runtime bumpBeforeFullSsa s10 =
        .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩] (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
      unfold FullSsa.step
      change (match (bumpBeforeFullSsa.blocks 25)[10]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpBeforeFullSsa s10 b) = _
      rw [hb10]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule, s10, s3, s2, s1, regs1, State.withRegs, State.atPc, RegFile.write]
      rw [primEval_add_nonint _ _ _ _ _ (by intro _ h; cases h)]
      simp [State.raise, unwind, TracedStep.prepend]
    exact .step h1 herR (.step h2 rfl (.step h3 rfl (.done h10 rfl)))

/-! ## Section 3: `bumpAfterFullSsa` Full-Input Termination & Explicit Deopt Witnesses -/

set_option maxHeartbeats 1200000 in
/-- Generic `Term` resume worker (`fn 1` at PC 22..31) handles any bignum or non-int input. -/
private theorem bumpAfterFullSsa_worker_nonfix {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal)
    (hnonfix : ∀ n : Int, arg = .int n → ¬ (fixMin ≤ n ∧ n ≤ fixMax)) :
    TerminatesObs runtime bumpAfterFullSsa
      (State.initial ⟨25, 22⟩ process [arg, .int 1, .i64 1])
      (bumpOutcome arg).1 (bumpOutcome arg).2 := by
  let s22 := State.initial ⟨25, 22⟩ process [arg, .int 1, .i64 1]
  let regs23 := s22.frame.regs.write 4 arg
  let s23 : State World := ⟨⟨⟨25, 23⟩, regs23, [], none⟩, [], process⟩
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trR, reds'⟩
  have herR : eraseRuntimeEvents trR = [] := eraseRuntimeEvents_charge_nil hch
  let s24 : State World := { (s23.atPc 24) with process := { process with reds := reds' } }
  let s30 : State World := s24.atPc 30
  have h22 : FullSsa.step runtime bumpAfterFullSsa s22 = .next [] s23 := by
    have hb : (bumpAfterFullSsa.blocks 25)[22]? =
        some (.control (.condBr (.constant (.bool true)) { target := 23, arguments := [(4, .param 1)] } { target := 23, arguments := [(4, .param 1)] })) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[22]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s22 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, s22, s23, regs23, State.initial, State.withRegs, State.atPc]
  have h23 : FullSsa.step runtime bumpAfterFullSsa s23 = .next trR s24 := by
    have hb : (bumpAfterFullSsa.blocks 25)[23]? = some (.control (.checkReductions 1)) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[23]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s23 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, State.charge, State.advance, s23, s24, State.atPc, hch]
  have hb24 : (bumpAfterFullSsa.blocks 25)[24]? =
      some (.prim { op := .unboxI64, args := [.param 5], replacements := [7], failBlock := some 30 }) := by cbv
  have hb30 : (bumpAfterFullSsa.blocks 25)[30]? =
      some (.prim { op := .add, args := [.param 5, .param 2], replacements := [10], failBlock := none }) := by cbv
  cases arg with
  | int n =>
    have hnf := hnonfix n rfl
    have hne1 : n ≠ 1 := by intro h; subst h; exact hnf (by decide)
    let s31 : State World := (s30.withRegs (s30.frame.regs.write 10 (.int (n + 1)))).atPc 31
    have h24 : FullSsa.step runtime bumpAfterFullSsa s24 = .next [] s30 := by
      unfold FullSsa.step
      change (match (bumpAfterFullSsa.blocks 25)[24]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s24 b) = _
      rw [hb24]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, jump, TracedStep.prepend, s24, s23, regs23, s30, State.atPc, RegFile.write, hnf]
    have h30 : FullSsa.step runtime bumpAfterFullSsa s30 = .next [] s31 := by
      unfold FullSsa.step
      change (match (bumpAfterFullSsa.blocks 25)[30]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s30 b) = _
      rw [hb30]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, primEval_add_int, FullSsa.bindResults, State.advance, s30, s24, s23, regs23, s22, s31, State.initial, State.withRegs, State.atPc, RegFile.write]
    have h31 : FullSsa.step runtime bumpAfterFullSsa s31 = .done [.evReturn (.int (n + 1))] (.returned (.int (n + 1))) := by
      have hb : (bumpAfterFullSsa.blocks 25)[31]? = some (.control (.retMany [.param 11])) := by cbv
      unfold FullSsa.step
      change (match (bumpAfterFullSsa.blocks 25)[31]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s31 b) = _
      rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues, s31, s30, s24, s23, State.withRegs, State.atPc, RegFile.write]
    simpa [bumpOutcome, hne1] using .step h22 rfl (.step h23 herR (.step h24 rfl (.step h30 rfl (.done h31 rfl))))
  | _ =>
    have h24 : FullSsa.step runtime bumpAfterFullSsa s24 = .next [] s30 := by
      unfold FullSsa.step
      change (match (bumpAfterFullSsa.blocks 25)[24]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s24 b) = _
      rw [hb24]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, jump, TracedStep.prepend, s24, s23, regs23, s30, State.atPc, RegFile.write]
    have h30 : FullSsa.step runtime bumpAfterFullSsa s30 =
        .done [.evExit ⟨.error, .atom atomBadarith, .nil⟩] (.exited ⟨.error, .atom atomBadarith, .nil⟩) := by
      unfold FullSsa.step
      change (match (bumpAfterFullSsa.blocks 25)[30]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s30 b) = _
      rw [hb30]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule, s30, s24, s23, regs23, s22, State.initial, State.atPc, RegFile.write]
      rw [primEval_add_nonint _ _ _ _ _ (by intro _ h; cases h)]
      simp [State.raise, unwind, TracedStep.prepend]
    exact .step h22 rfl (.step h23 herR (.step h24 rfl (.done h30 rfl)))

set_option maxHeartbeats 1200000 in
/-- Speculative `I64` loop header (`PC 3..10`) for any fixnum `n ≠ 1` (including the
sunk `BoxI64 3 9` at PC 9). -/
private theorem bumpAfterFullSsa_from_pc3_fix_ne {World : Type} (runtime : Runtime World)
    (process : Process World) (regs : RegFile) (n : Int)
    (hr9 : regs 9 = some (.i64 (Int64.ofInt n))) (hr6 : regs 6 = some (.i64 1))
    (hfix : fixMin ≤ n ∧ n ≤ fixMax) (hne : n ≠ 1) :
    TerminatesObs runtime bumpAfterFullSsa
      ⟨⟨⟨25, 3⟩, regs, [], none⟩, [], process⟩
      (.returned (.int (n + 1))) [.evReturn (.int (n + 1))] := by
  have hlo : Int64.minValue.toInt ≤ n := Int.le_trans (by decide) hfix.1
  have hhi : n ≤ Int64.maxValue.toInt := Int.le_trans hfix.2 (by decide)
  have hto : (Int64.ofInt n).toInt = n := int64_toInt_ofInt_eq hlo hhi
  have hlo1 : Int64.minValue.toInt ≤ n + 1 := by
    have h1 : Int64.minValue.toInt ≤ fixMin := by decide
    omega
  have hhi1 : n + 1 ≤ Int64.maxValue.toInt := by
    have h2 : fixMax + 1 ≤ Int64.maxValue.toInt := by decide
    omega
  have hto1 : (Int64.ofInt (n + 1)).toInt = n + 1 := int64_toInt_ofInt_eq hlo1 hhi1
  have hcmp : (Int64.ofInt n == (1 : Int64)) = false := by
    cases hc : (Int64.ofInt n == (1 : Int64)) with
    | false => rfl
    | true =>
      have heq := congrArg Int64.toInt (eq_of_beq hc)
      rw [hto] at heq; exact (hne heq).elim
  let s3 : State World := ⟨⟨⟨25, 3⟩, regs, [], none⟩, [], process⟩
  let s4 : State World := (s3.withRegs (s3.frame.regs.write 2 (.int n))).atPc 4
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trR, reds'⟩
  have herR : eraseRuntimeEvents trR = [] := eraseRuntimeEvents_charge_nil hch
  let s5 : State World := { (s4.atPc 5) with process := { process with reds := reds' } }
  let s6 : State World := (s5.withRegs (s5.frame.regs.write 5 (.i64 (Int64.ofInt n)))).atPc 6
  let s7 : State World := (s6.withRegs (s6.frame.regs.write 10 (.i64 (Int64.ofInt (n + 1))))).atPc 7
  let s8 : State World := (s7.withRegs (s7.frame.regs.write 7 (.bool false))).atPc 8
  let s9 : State World := s8.atPc 9
  let s10 : State World := (s9.withRegs (s9.frame.regs.write 4 (.int (n + 1)))).atPc 10
  have h3 : FullSsa.step runtime bumpAfterFullSsa s3 = .next [] s4 := by
    have hb : (bumpAfterFullSsa.blocks 25)[3]? =
        some (.prim { op := .boxI64, args := [.param 10], replacements := [2], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s3 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s3, s4, State.withRegs, State.atPc, hr9, hto]
  have h4 : FullSsa.step runtime bumpAfterFullSsa s4 = .next trR s5 := by
    have hb : (bumpAfterFullSsa.blocks 25)[4]? = some (.control (.checkReductions 1)) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[4]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s4 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, State.charge, State.advance, s4, s3, s5, State.withRegs, State.atPc, hch]
  have h5 : FullSsa.step runtime bumpAfterFullSsa s5 = .next [] s6 := by
    have hb : (bumpAfterFullSsa.blocks 25)[5]? =
        some (.prim { op := .unboxI64, args := [.param 3], replacements := [5], failBlock := some 12 }) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[5]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s5 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s5, s4, s6, State.withRegs, State.atPc, RegFile.write, hfix]
  have h6 : FullSsa.step runtime bumpAfterFullSsa s6 = .next [] s7 := by
    have hb : (bumpAfterFullSsa.blocks 25)[6]? =
        some (.prim { op := .checkedI64 .add, args := [.param 10, .param 7], replacements := [10], failBlock := some 15 }) := by cbv
    have hchk : (Prim.checkedI64 .add).eval runtime 25 { process with reds := reds' }
        [.i64 (Int64.ofInt n), .i64 1] = .values [.i64 (Int64.ofInt (n + 1))] { process with reds := reds' } := by
      have h1 : (1 : Int64).toInt = 1 := rfl
      simpa [hto, h1] using primEval_checkedI64_add runtime 25 { process with reds := reds' }
        (Int64.ofInt n) 1 (by rw [hto, h1]; exact hlo1) (by rw [hto, h1]; exact hhi1)
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[6]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s6 b) = _
    rw [hb]; simp [-Int64.ofInt_add, FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule, hchk, FullSsa.bindResults, State.advance, s6, s5, s4, s3, s7, State.withRegs, State.atPc, RegFile.write, hr9, hr6]
  have h7 : FullSsa.step runtime bumpAfterFullSsa s7 = .next [] s8 := by
    have hb : (bumpAfterFullSsa.blocks 25)[7]? =
        some (.prim { op := .cmpI64Eq, args := [.param 6, .param 7], replacements := [7], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[7]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s7 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s7, s6, s5, s4, s3, s8, State.withRegs, State.atPc, RegFile.write, hr6, hcmp]
  have h8 : FullSsa.step runtime bumpAfterFullSsa s8 = .next [] s9 := by
    have hb : (bumpAfterFullSsa.blocks 25)[8]? =
        some (.control (.condBr (.param 8) { target := 11, arguments := [] } { target := 9, arguments := [] })) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[8]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s8 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, s8, s9, State.withRegs, State.atPc, RegFile.write]
  have h9 : FullSsa.step runtime bumpAfterFullSsa s9 = .next [] s10 := by
    have hb : (bumpAfterFullSsa.blocks 25)[9]? =
        some (.prim { op := .boxI64, args := [.param 11], replacements := [4], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[9]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s9 b) = _
    rw [hb]; simp [-Int64.ofInt_add, FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s9, s8, s7, s10, State.withRegs, State.atPc, RegFile.write, hto1]
  have h10 : FullSsa.step runtime bumpAfterFullSsa s10 = .done [.evReturn (.int (n + 1))] (.returned (.int (n + 1))) := by
    have hb : (bumpAfterFullSsa.blocks 25)[10]? = some (.control (.retMany [.param 5])) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[10]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s10 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, returnValues, s10, s9, s8, s7, s6, s5, s4, s3, State.withRegs, State.atPc, RegFile.write]
  exact .step h3 rfl (.step h4 herR (.step h5 rfl (.step h6 rfl (.step h7 rfl (.step h8 rfl (.step h9 rfl (.done h10 rfl)))))))

set_option maxHeartbeats 1200000 in
private theorem bumpAfterFullSsa_from_pc19_deopt {World : Type} (runtime : Runtime World)
    (process : Process World) (regs : RegFile) (arg : FullVal) (hr0 : regs 0 = some arg)
    (hterm : CallRep.term.accepts arg = true)
    (hnonfix : ∀ n : Int, arg = .int n → ¬ (fixMin ≤ n ∧ n ≤ fixMax)) :
    TerminatesObs runtime bumpAfterFullSsa
      ⟨⟨⟨25, 19⟩, regs, [], none⟩, [], process⟩
      (bumpOutcome arg).1 (bumpOutcome arg).2 := by
  let s19 : State World := ⟨⟨⟨25, 19⟩, regs, [], none⟩, [], process⟩
  let s20 : State World := (s19.withRegs (s19.frame.regs.write 18 (.int 1))).atPc 20
  let s21 : State World := (s20.withRegs (s20.frame.regs.write 19 (.i64 1))).atPc 21
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trC, reds'⟩
  have herC : eraseRuntimeEvents trC = [] := eraseRuntimeEvents_charge_nil hch
  let process' : Process World := { process with reds := reds' }
  let s22 := State.initial ⟨25, 22⟩ process' [arg, .int 1, .i64 1]
  have h19 : FullSsa.step runtime bumpAfterFullSsa s19 = .next [] s20 := by
    have hb : (bumpAfterFullSsa.blocks 25)[19]? =
        some (.prim { op := .move, args := [.constant (.int 1)], replacements := [18], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[19]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s19 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s19, s20, State.withRegs, State.atPc]
  have h20 : FullSsa.step runtime bumpAfterFullSsa s20 = .next [] s21 := by
    have hb : (bumpAfterFullSsa.blocks 25)[20]? =
        some (.prim { op := .move, args := [.constant (.i64 1)], replacements := [19], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[20]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s20 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s20, s21, State.withRegs, State.atPc]
  have h21 : FullSsa.step runtime bumpAfterFullSsa s21 = .next trC s22 := by
    have hb : (bumpAfterFullSsa.blocks 25)[21]? =
        some (.control (.callWorker 22 [.term, .term, .i64] [.param 1, .param 19, .param 20] .tail)) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[21]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s21 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, CallRep.acceptsAll, CallRep.accepts,
      callLocal, State.charge, State.currentModule, enterCall, TracedStep.prepend,
      s21, s20, s19, s22, process', State.initial, State.withRegs, State.atPc, RegFile.write, hr0, hch]
    exact hterm
  exact .step h19 rfl (.step h20 rfl (.step h21 herC
    (bumpAfterFullSsa_worker_nonfix runtime process' arg hnonfix)))

set_option maxHeartbeats 1200000 in
theorem bumpAfterFullSsa_terminates {World : Type} (runtime : Runtime World)
    (process : Process World) (arg : FullVal)
    (hterm : CallRep.term.accepts arg = true) :
    TerminatesObs runtime bumpAfterFullSsa (State.initial ⟨25, 0⟩ process [arg])
      (bumpOutcome arg).1 (bumpOutcome arg).2 := by
  let s0 := State.initial ⟨25, 0⟩ process [arg]
  let s1 := (s0.withRegs (s0.frame.regs.write 6 (.i64 1))).atPc 1
  have h0 : FullSsa.step runtime bumpAfterFullSsa s0 = .next [] s1 := by
    have hb : (bumpAfterFullSsa.blocks 25)[0]? =
        some (.prim { op := .move, args := [.constant (.i64 1)], replacements := [6], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[0]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s0 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s0, s1, State.initial, State.withRegs, State.atPc]
  refine .step h0 rfl ?_
  have hb1 : (bumpAfterFullSsa.blocks 25)[1]? =
      some (.prim { op := .unboxI64, args := [.param 1], replacements := [12], failBlock := some 19 }) := by cbv
  cases arg with
  | int n =>
    by_cases hfix : fixMin ≤ n ∧ n ≤ fixMax
    · let s2 := (s1.withRegs (s1.frame.regs.write 12 (.i64 (Int64.ofInt n)))).atPc 2
      let regs3 := s2.frame.regs.write 9 (.i64 (Int64.ofInt n))
      let s3 : State World := ⟨⟨⟨25, 3⟩, regs3, [], none⟩, [], process⟩
      have h1 : FullSsa.step runtime bumpAfterFullSsa s1 = .next [] s2 := by
        unfold FullSsa.step
        change (match (bumpAfterFullSsa.blocks 25)[1]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s1 b) = _
        rw [hb1]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s1, s0, s2, State.initial, State.withRegs, State.atPc, RegFile.write, hfix]
      have h2 : FullSsa.step runtime bumpAfterFullSsa s2 = .next [] s3 := by
        have hb : (bumpAfterFullSsa.blocks 25)[2]? =
            some (.control (.condBr (.constant (.bool true)) { target := 3, arguments := [(9, .param 13)] } { target := 3, arguments := [(9, .param 13)] })) := by cbv
        unfold FullSsa.step
        change (match (bumpAfterFullSsa.blocks 25)[2]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s2 b) = _
        rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, s2, s1, s0, s3, regs3, State.initial, State.withRegs, State.atPc, RegFile.write]
      refine .step h1 rfl (.step h2 rfl ?_)
      by_cases h1eq : n = 1
      · subst h1eq
        let s4 := (s3.withRegs (s3.frame.regs.write 2 (.int 1))).atPc 4
        rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trR, reds'⟩
        have herR : eraseRuntimeEvents trR = [] := eraseRuntimeEvents_charge_nil hch
        let s5 : State World := { (s4.atPc 5) with process := { process with reds := reds' } }
        let s6 := (s5.withRegs (s5.frame.regs.write 5 (.i64 1))).atPc 6
        let s7 := (s6.withRegs (s6.frame.regs.write 10 (.i64 2))).atPc 7
        let s8 := (s7.withRegs (s7.frame.regs.write 7 (.bool true))).atPc 8
        let s11 := s8.atPc 11
        rcases hch2 : Spec.charge runtime.sliceReds reds' 1 with ⟨trR2, reds2⟩
        have herR2 : eraseRuntimeEvents trR2 = [] := eraseRuntimeEvents_charge_nil hch2
        let regs3' := s11.frame.regs.write 9 (.i64 2)
        have h3 : FullSsa.step runtime bumpAfterFullSsa s3 = .next [] s4 := by
          have hb : (bumpAfterFullSsa.blocks 25)[3]? = some (.prim { op := .boxI64, args := [.param 10], replacements := [2], failBlock := none }) := by cbv
          unfold FullSsa.step
          change (match (bumpAfterFullSsa.blocks 25)[3]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s3 b) = _
          rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s3, regs3, s4, State.withRegs, State.atPc, RegFile.write]
        have h4 : FullSsa.step runtime bumpAfterFullSsa s4 = .next trR s5 := by
          have hb : (bumpAfterFullSsa.blocks 25)[4]? = some (.control (.checkReductions 1)) := by cbv
          unfold FullSsa.step
          change (match (bumpAfterFullSsa.blocks 25)[4]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s4 b) = _
          rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, State.charge, State.advance, s4, s3, s5, State.withRegs, State.atPc, hch]
        have h5 : FullSsa.step runtime bumpAfterFullSsa s5 = .next [] s6 := by
          have hb : (bumpAfterFullSsa.blocks 25)[5]? = some (.prim { op := .unboxI64, args := [.param 3], replacements := [5], failBlock := some 12 }) := by cbv
          unfold FullSsa.step
          change (match (bumpAfterFullSsa.blocks 25)[5]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s5 b) = _
          rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s5, s4, s6, State.withRegs, State.atPc, RegFile.write, hfix]
        have h6 : FullSsa.step runtime bumpAfterFullSsa s6 = .next [] s7 := by
          have hb : (bumpAfterFullSsa.blocks 25)[6]? = some (.prim { op := .checkedI64 .add, args := [.param 10, .param 7], replacements := [10], failBlock := some 15 }) := by cbv
          have hchk : (Prim.checkedI64 .add).eval runtime 25 { process with reds := reds' }
              [.i64 1, .i64 1] = .values [.i64 2] { process with reds := reds' } :=
            primEval_checkedI64_add runtime 25 { process with reds := reds' } 1 1 (by decide) (by decide)
          unfold FullSsa.step
          change (match (bumpAfterFullSsa.blocks 25)[6]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s6 b) = _
          rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, State.currentModule, hchk, FullSsa.bindResults, State.advance, s6, s5, s4, s3, regs3, s2, s1, s7, State.withRegs, State.atPc, RegFile.write]
        have h7 : FullSsa.step runtime bumpAfterFullSsa s7 = .next [] s8 := by
          have hb : (bumpAfterFullSsa.blocks 25)[7]? = some (.prim { op := .cmpI64Eq, args := [.param 6, .param 7], replacements := [7], failBlock := none }) := by cbv
          unfold FullSsa.step
          change (match (bumpAfterFullSsa.blocks 25)[7]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s7 b) = _
          rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s7, s6, s5, s4, s3, regs3, s2, s1, s8, State.withRegs, State.atPc, RegFile.write]
        have h8 : FullSsa.step runtime bumpAfterFullSsa s8 = .next [] s11 := by
          have hb : (bumpAfterFullSsa.blocks 25)[8]? = some (.control (.condBr (.param 8) { target := 11, arguments := [] } { target := 9, arguments := [] })) := by cbv
          unfold FullSsa.step
          change (match (bumpAfterFullSsa.blocks 25)[8]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s8 b) = _
          rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, s8, s11, State.withRegs, State.atPc, RegFile.write]
        have h11 : FullSsa.step runtime bumpAfterFullSsa s11 = .next trR2 ⟨⟨⟨25, 3⟩, regs3', [], none⟩, [], { process with reds := reds2 }⟩ := by
          have hb : (bumpAfterFullSsa.blocks 25)[11]? = some (.control (.condBr (.constant (.bool true)) { target := 3, arguments := [(9, .param 11)] } { target := 3, arguments := [(9, .param 11)] })) := by cbv
          unfold FullSsa.step
          change (match (bumpAfterFullSsa.blocks 25)[11]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s11 b) = _
          rw [hb]; simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, jump, State.charge, s11, s8, s7, s6, s5, s4, s3, regs3', State.withRegs, State.atPc, RegFile.write, hch2]
        simpa [bumpOutcome] using .step h3 rfl (.step h4 herR (.step h5 rfl (.step h6 rfl (.step h7 rfl (.step h8 rfl (.step h11 herR2
          (bumpAfterFullSsa_from_pc3_fix_ne runtime { process with reds := reds2 } regs3' 2
            (by simp [regs3', RegFile.write])
            (by simp [regs3', s11, s8, s7, s6, s5, s4, s3, regs3, s2, s1, State.withRegs, State.atPc, RegFile.write])
            (by decide) (by omega))))))))
      · simpa [bumpOutcome, h1eq] using bumpAfterFullSsa_from_pc3_fix_ne runtime process regs3 n
          (by simp [regs3, RegFile.write])
          (by simp [regs3, s2, s1, State.withRegs, State.atPc, RegFile.write]) hfix h1eq
    · have h1 : FullSsa.step runtime bumpAfterFullSsa s1 = .next [] (s1.atPc 19) := by
        unfold FullSsa.step
        change (match (bumpAfterFullSsa.blocks 25)[1]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s1 b) = _
        rw [hb1]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, jump, TracedStep.prepend, s1, s0, State.initial, State.withRegs, State.atPc, RegFile.write, hfix]
      exact .step h1 rfl (bumpAfterFullSsa_from_pc19_deopt runtime process s1.frame.regs (.int n)
        (by simp [s1, s0, State.initial, State.withRegs, State.atPc, RegFile.write])
        rfl
        (fun m hm => by cases hm; exact hfix))
  | _ =>
    have h1 : FullSsa.step runtime bumpAfterFullSsa s1 = .next [] (s1.atPc 19) := by
      unfold FullSsa.step
      change (match (bumpAfterFullSsa.blocks 25)[1]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s1 b) = _
      rw [hb1]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, jump, TracedStep.prepend, s1, s0, State.initial, State.withRegs, State.atPc, RegFile.write]
    exact .step h1 rfl (bumpAfterFullSsa_from_pc19_deopt runtime process s1.frame.regs _
      (by simp [s1, s0, State.initial, State.withRegs, State.atPc, RegFile.write])
      hterm
      (fun _ h => by cases h))

/-- Explicit bignum entry deopt witness: on bignum `fixMax + 1`, `bumpAfterFullSsa`
fails `UnboxI64` at PC 1, jumps to preheader deopt block `b6` (PC 19..21), tail-calls
cloned generic `Term` resume worker `fn 1` (`callWorker 22`), and returns exact
Erlang bignum `.int (fixMax + 2)`. -/
theorem bumpAfterFullSsa_bignum_entry_deopt {World : Type} (runtime : Runtime World)
    (process : Process World) :
    TerminatesObs runtime bumpAfterFullSsa
      (State.initial ⟨25, 0⟩ process [.int (fixMax + 1)])
      (.returned (.int (fixMax + 2))) [.evReturn (.int (fixMax + 2))] := by
  have h := bumpAfterFullSsa_terminates runtime process (.int (fixMax + 1)) rfl
  have hne : fixMax + 1 ≠ 1 := by decide
  simpa [bumpOutcome, hne, Int.add_assoc] using h

set_option maxHeartbeats 1200000 in
/-- Explicit `I64` overflow deopt witness: at speculative loop body PC 6
(`checkedI64 .add`), adding `Int64.maxValue + 1` overflows, jumps to overflow deopt
block `b5` (PC 15..18: `BoxI64` + `callWorker 22`), and resumes in cloned generic
`Term` worker `fn 1` to return the exact Erlang bignum `.int (Int64.maxValue.toInt + 1)`. -/
theorem bumpAfterFullSsa_i64_overflow_deopt {World : Type} (runtime : Runtime World)
    (process : Process World) (regs : RegFile)
    (hr9 : regs 9 = some (.i64 Int64.maxValue)) (hr6 : regs 6 = some (.i64 1)) :
    TerminatesObs runtime bumpAfterFullSsa
      ⟨⟨⟨25, 6⟩, regs, [], none⟩, [], process⟩
      (.returned (.int (Int64.maxValue.toInt + 1)))
      [.evReturn (.int (Int64.maxValue.toInt + 1))] := by
  let s6 : State World := ⟨⟨⟨25, 6⟩, regs, [], none⟩, [], process⟩
  let s15 : State World := s6.atPc 15
  let s16 : State World := (s15.withRegs (s15.frame.regs.write 11 (.int Int64.maxValue.toInt))).atPc 16
  let s17 : State World := (s16.withRegs (s16.frame.regs.write 16 (.int 1))).atPc 17
  let s18 : State World := (s17.withRegs (s17.frame.regs.write 17 (.i64 1))).atPc 18
  rcases hch : Spec.charge runtime.sliceReds process.reds 1 with ⟨trC, reds'⟩
  have herC : eraseRuntimeEvents trC = [] := eraseRuntimeEvents_charge_nil hch
  let process' : Process World := { process with reds := reds' }
  let s22 := State.initial ⟨25, 22⟩ process' [.int Int64.maxValue.toInt, .int 1, .i64 1]
  have h6 : FullSsa.step runtime bumpAfterFullSsa s6 = .next [] s15 := by
    have hb : (bumpAfterFullSsa.blocks 25)[6]? =
        some (.prim { op := .checkedI64 .add, args := [.param 10, .param 7], replacements := [10], failBlock := some 15 }) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[6]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s6 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, I64Op.eval, jump, TracedStep.prepend, s6, s15, State.atPc, hr9, hr6]
  have h15 : FullSsa.step runtime bumpAfterFullSsa s15 = .next [] s16 := by
    have hb : (bumpAfterFullSsa.blocks 25)[15]? =
        some (.prim { op := .boxI64, args := [.param 10], replacements := [11], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[15]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s15 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s15, s6, s16, State.withRegs, State.atPc, hr9]
  have h16 : FullSsa.step runtime bumpAfterFullSsa s16 = .next [] s17 := by
    have hb : (bumpAfterFullSsa.blocks 25)[16]? =
        some (.prim { op := .move, args := [.constant (.int 1)], replacements := [16], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[16]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s16 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s16, s17, State.withRegs, State.atPc]
  have h17 : FullSsa.step runtime bumpAfterFullSsa s17 = .next [] s18 := by
    have hb : (bumpAfterFullSsa.blocks 25)[17]? =
        some (.prim { op := .move, args := [.constant (.i64 1)], replacements := [17], failBlock := none }) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[17]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s17 b) = _
    rw [hb]; simp [FullSsa.exec, FullSsa.execPrim, FullSsa.Operand.read, Prim.eval, FullSsa.bindResults, State.advance, s17, s18, State.withRegs, State.atPc]
  have h18 : FullSsa.step runtime bumpAfterFullSsa s18 = .next trC s22 := by
    have hb : (bumpAfterFullSsa.blocks 25)[18]? =
        some (.control (.callWorker 22 [.term, .term, .i64] [.param 12, .param 17, .param 18] .tail)) := by cbv
    unfold FullSsa.step
    change (match (bumpAfterFullSsa.blocks 25)[18]? with | none => TracedStep.stuck | some b => FullSsa.exec runtime bumpAfterFullSsa s18 b) = _
    rw [hb]
    simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, CallRep.acceptsAll, CallRep.accepts,
      callLocal, State.charge, State.currentModule, enterCall, TracedStep.prepend,
      s18, s17, s16, s15, s6, s22, process', State.initial, State.withRegs, State.atPc, RegFile.write, hch]
  have hnf : ∀ m : Int, FullVal.int Int64.maxValue.toInt = .int m → ¬ (fixMin ≤ m ∧ m ≤ fixMax) := by
    intro m hm; cases hm; decide
  have hne : Int64.maxValue.toInt ≠ 1 := by decide
  simpa [bumpOutcome, hne] using .step h6 rfl (.step h15 rfl (.step h16 rfl (.step h17 rfl (.step h18 herC
    (bumpAfterFullSsa_worker_nonfix runtime process' (.int Int64.maxValue.toInt) hnf)))))

/-! ## Section 4: Non-Vacuous `CheckedFactsBridge` Instantiation (Zero External `ValueFacts`) -/

private theorem bumpBeforeProg_foldExternal :
    Fold.FoldExternalEntries bumpBeforeProg bumpExternal :=
  Fold.FoldExternalEntries.of_builtin_or_missing (fun _ _ _ => Or.inr rfl)

private theorem bumpBeforeProg_runtimeReplayInputs {World : Type} (runtime : Runtime World)
    (hedges : ∀ graph, ssa.verify.build_segments bumpBeforeFn = ok graph → graph.slist.val.length < 2 ^ 32) :
    FactSoundness.RuntimeReplayInputs bumpBeforeProg bumpFactWitness bumpCheckedFacts
      runtime bumpBeforeFullSsa where
  verified := by
    intro fi f hfound
    cases hfi : fi.val with
    | zero =>
      simp only [bumpBeforeProg, hfi] at hfound
      cases Option.some.inj hfound
      exact bumpVerifyCode_eval
    | succ n =>
      simp only [bumpBeforeProg, hfi] at hfound
      cases hfound
  edges := by
    intro fi f hfound
    cases hfi : fi.val with
    | zero =>
      simp only [bumpBeforeProg, hfi] at hfound
      cases Option.some.inj hfound
      exact hedges
    | succ n =>
      simp only [bumpBeforeProg, hfi] at hfound
      cases hfound
  transfers := by
    intro fi f base code hfound
    cases hfi : fi.val with
    | zero =>
      simp only [bumpBeforeProg, hfi] at hfound
      cases Option.some.inj hfound
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro row column block dst n hrow hinstr
        rcases row with _ | _ | _ | _ | _ | r
        · cases Option.some.inj hrow; simp at hinstr
        · cases Option.some.inj hrow
          rcases column with _ | _ | _ | _ | _ | _ | c
          · cases hinstr
          · cases Option.some.inj hinstr; exact Or.inl rfl
          · cases hinstr
          · cases hinstr
          · cases Option.some.inj hinstr; exact Or.inr rfl
          · cases hinstr
          · simp at hinstr
        · cases Option.some.inj hrow; simp at hinstr
        · cases Option.some.inj hrow; simp at hinstr
        · cases Option.some.inj hrow; rcases column with _ | c <;> simp at hinstr
        · simp [bumpBeforeFn] at hrow
      · intro row column block dst lhs rhs op exit value hrow hinstr
        rcases row with _ | _ | _ | _ | _ | r
        · cases Option.some.inj hrow; simp at hinstr
        · cases Option.some.inj hrow
          rcases column with _ | _ | _ | _ | _ | _ | c
          · cases op <;> simp [Fold.arithmeticInstruction] at hinstr
          · cases op <;> simp [Fold.arithmeticInstruction] at hinstr
          · cases op <;> simp [Fold.arithmeticInstruction] at hinstr
          · cases op <;> simp [Fold.arithmeticInstruction] at hinstr
          · cases op <;> simp [Fold.arithmeticInstruction] at hinstr
          · cases op <;> simp [Fold.arithmeticInstruction] at hinstr
          · simp at hinstr
        · cases Option.some.inj hrow; simp at hinstr
        · cases Option.some.inj hrow; simp at hinstr
        · cases Option.some.inj hrow
          rcases column with _ | c
          · cases op <;> simp [Fold.arithmeticInstruction] at hinstr
          · simp at hinstr
        · simp [bumpBeforeFn] at hrow
      · intro row column block dst elements needsCheck hrow hinstr
        rcases row with _ | _ | _ | _ | _ | r
        · cases Option.some.inj hrow; simp at hinstr
        · cases Option.some.inj hrow
          rcases column with _ | _ | _ | _ | _ | _ | c <;> simp at hinstr
        · cases Option.some.inj hrow; simp at hinstr
        · cases Option.some.inj hrow; simp at hinstr
        · cases Option.some.inj hrow; rcases column with _ | c <;> simp at hinstr
        · simp [bumpBeforeFn] at hrow
      · intro id elements hlit; simp [bumpBeforeProg] at hlit
    | succ n =>
      simp only [bumpBeforeProg, hfi] at hfound
      cases hfound
  builtins := by
    intro fi f base code hfound row column block dsts args intrinsic modAtom funAtom fail dst value hrow hinstr
    cases hfi : fi.val with
    | zero =>
      simp only [bumpBeforeProg, hfi] at hfound
      cases Option.some.inj hfound
      rcases row with _ | _ | _ | _ | _ | r
      · cases Option.some.inj hrow; simp at hinstr
      · cases Option.some.inj hrow
        rcases column with _ | _ | _ | _ | _ | _ | c <;> simp at hinstr
      · cases Option.some.inj hrow; simp at hinstr
      · cases Option.some.inj hrow; simp at hinstr
      · cases Option.some.inj hrow; rcases column with _ | c <;> simp at hinstr
      · simp [bumpBeforeFn] at hrow
    | succ n =>
      simp only [bumpBeforeProg, hfi] at hfound
      cases hfound
  float := by
    intro run fi f base code table _ hfound _ row column block dsts args fail hrow hinstr
    cases hfi : fi.val with
    | zero =>
      simp only [bumpBeforeProg, hfi] at hfound
      cases Option.some.inj hfound
      rcases row with _ | _ | _ | _ | _ | r
      · cases Option.some.inj hrow; simp at hinstr
      · cases Option.some.inj hrow
        rcases column with _ | _ | _ | _ | _ | _ | c <;> simp at hinstr
      · cases Option.some.inj hrow; simp at hinstr
      · cases Option.some.inj hrow; simp at hinstr
      · cases Option.some.inj hrow; rcases column with _ | c <;> simp at hinstr
      · simp [bumpBeforeFn] at hrow
    | succ n =>
      simp only [bumpBeforeProg, hfi] at hfound
      cases hfound

/-- Non-vacuous concrete `CheckedFactsBridge` instantiation on `bumpBeforeProg` +
`bumpFactWitness` (`v2 ∈ SmallInt [1, 1]`), with zero external `ValueFacts` or
`StableInstalledFacts` hypotheses. -/
theorem bump_checked_facts_bridge_witness {World : Type} (runtime : Runtime World)
    (hseg : ∀ cfg, opt.cfg.build_seg bumpBeforeFn = ok cfg → Gvn.SegmentEdgesFit bumpBeforeFn cfg)
    (hedges : ∀ graph, ssa.verify.build_segments bumpBeforeFn = ok graph → graph.slist.val.length < 2 ^ 32)
    {base : Nat} {code : Gvn.ReferenceFunctionCode bumpBeforeFullSsa bumpBeforeFn base}
    (placed : Fold.InstalledCodePlacement bumpBeforeProg bumpBeforeFn base)
    (resolver : code.resolve = fun _ => none)
    (link : code.link = CoreToFullSsa.programLink bumpBeforeProg) :
    Fold.FactsWellFormed bumpCheckedFacts ∧
    Fold.CallDestinationFacts code runtime 0#usize bumpCheckedFacts.rets ∧
    Fold.ValueFacts (Fold.ReferenceSlotValues code runtime 0#usize) bumpCheckedFacts.vals ∧
    Fold.RawOverflowHasUnknownFact code runtime 0#usize bumpCheckedFacts := by
  have bounds : FactReadScope.IndexBounds bumpBeforeProg :=
    { functions := by simp [bumpBeforeProg]; scalar_tac
      instructions := by
        intro f hf
        simp [bumpBeforeProg] at hf
        subst hf
        decide
      edges := by
        intro f hf
        simp [bumpBeforeProg] at hf
        subst hf
        exact hseg }
  have checks := bumpBeforeProg_runtimeReplayInputs runtime hedges
  have wf := checked_facts_well_formed bounds bumpWf_eval bumpFactsCheck_eval
  have ⟨rets, vals⟩ := FactSoundness.runtime_program_facts (fi := 0#usize) bounds bumpWf_eval bumpFactsCheck_eval
    bumpBeforeProg_lower bumpBeforeProg_foldExternal checks (by rfl) placed resolver link
  have raw : Fold.RawOverflowHasUnknownFact code runtime 0#usize bumpCheckedFacts :=
    checked_raw_overflow_unknown (fi := 0#usize) bounds bumpWf_eval bumpFactsCheck_eval
      bumpBeforeProg_lower bumpBeforeProg_foldExternal checks (by rfl) placed resolver link
  exact ⟨wf, rets, vals, raw⟩

end BeamcProofs.Opt.FullPassSound.SpecLoopRefinement
