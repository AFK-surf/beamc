import BeamcProofs.Opt.FullPassSound.All12.DecodePipeline
import BeamcProofs.Opt.FullPassSound.All12.AutoBoundary
import BeamcProofs.Opt.FullPassSound.All12.WitnessInputs
import BeamcProofs.Opt.FullPassSound.All12.WitnessDecode.Loop

namespace BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open WitnessInputs

section YieldModel

set_option maxHeartbeats 3000000

/-- Concrete `FullBeam.Program` projected from `loopBeamModule`:
`pc = 2` jumps forward to `3`, `pc = 3` jumps backward to `2` (charging 1 reduction). -/
def loopFullBeam : FullBeam.Program :=
  (projectModule identityLinkage loopBeamModule []).get (by rfl)

theorem loopBeamModule_representable :
    DecodedModuleRefines identityLinkage loopBeamModule loopFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule identityLinkage loopBeamModule literals)) = ok (some loopFullBeam)
  simp only [bind_tc_eq, bind_ok]
  exact congrArg ok (Option.some_get _).symm

/-- Compiled reference `FullSsa.Program` for `loopBeamModule`. -/
def loopFullSsa : FullSsa.Program := compile loopFullBeam

theorem loopBeamBytes_decodeToFullSsa {bytes : Slice U8}
    (decoded : beam.decode_module bytes = ok (.Ok loopBeamModule)) :
    decodeToFullSsa identityLinkage bytes = ok (.Ok (some loopFullSsa)) :=
  Sim.BeamToSsa.decodeToFullSsa_of_byteProgram
    ⟨loopBeamModule, decoded, loopBeamModule_representable⟩

/-- 1-block self-loop `ssa.SsaFunction` (`b0(0): Jump 0 [0]`). -/
def loopCoreFn : BeamcCore.Opt.ssa.SsaFunction :=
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
          term := .Jump 0#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term] (by scalar_tac) }

/-- Concrete `ssa.SsaProgram` containing `loopCoreFn`. -/
def loopCoreSsa : BeamcCore.Opt.ssa.SsaProgram :=
  { atom_table := alloc.vec.Vec.from ["m", "f", "erlang", "load_nif"] (by scalar_tac)
    functions := alloc.vec.Vec.from [loopCoreFn] (by scalar_tac)
    exports := alloc.vec.Vec.from [(0#u32, 1#u32, 1#u32, 0#u32)] (by scalar_tac)
    literals := alloc.vec.Vec.new _
    on_load := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _ }

/-- Lowered 1-block self-loop `FullSsa.Program` via `CoreToFullSsa.program`. -/
def loopTargetSsa : FullSsa.Program :=
  (Opt.Extracted.CoreToFullSsa.program loopCoreSsa (fun _ _ _ => .undefined)).get (by rfl)

theorem loopCoreSsa_lower :
    Opt.Extracted.CoreToFullSsa.program loopCoreSsa (fun _ _ _ => .undefined) =
      some loopTargetSsa :=
  (Option.some_get _).symm

/-- Runtime with `sliceReds = 0` so every backward jump at `reds = 0` triggers
`Event.evYield` and preserves `reds = 0`. -/
def loopRuntime : Runtime Unit :=
  { identityRuntime with sliceReds := 0 }

/-- Initial process with `reds = 0` so the very first backward jump triggers
`Event.evYield`. -/
def loopProcess : Process Unit :=
  { identityProcess with reds := 0 }

/-- Canonical fixed-point state of `loopTargetSsa` at `pc = 0`. -/
def loopState0 : State Unit :=
  State.initial ⟨0, 0⟩ loopProcess [.int 42]

private theorem loopFullBeam_exports (m n a : Nat) :
    loopFullBeam.exports m n a =
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 2 else .undefined := by
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (if m = 0 then
      match #[((1, 1), 2)].findSome? (fun (key, pc) =>
        if key = (n, a) then some pc else none) with
      | some pc => Export.function pc
      | none => Export.undefined
    else Export.undefined) = _
    simp [hm, hn, ha]

private theorem loopTargetSsa_exports_isSome (call : ExportedCall) :
    (call.entry loopTargetSsa).isSome = (call.entry loopFullSsa).isSome := by
  unfold ExportedCall.entry
  by_cases ha : call.args.all CallRep.term.accepts = true
  · simp [ha]
    by_cases hm : call.modAtom = 0 <;> by_cases hn : call.funAtom = 1 <;> by_cases hl : call.args.length = 1
    · have h1 : loopTargetSsa.exports call.modAtom call.funAtom call.args.length = .function 0 := by
        rw [hm, hn, hl]; rfl
      have h2 : loopFullSsa.exports call.modAtom call.funAtom call.args.length = .function 2 := by
        change loopFullBeam.exports call.modAtom call.funAtom call.args.length = .function 2
        rw [loopFullBeam_exports]; simp [hm, hn, hl]
      rw [h1, h2]; rfl
    all_goals
      have h1 : loopTargetSsa.exports call.modAtom call.funAtom call.args.length = Export.undefined := by
        change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
          if modAtom.val = call.modAtom ∧ funAtom.val = call.funAtom ∧ arity.val = call.args.length then some id else none) with
          | some id => _
          | none => Export.undefined) = Export.undefined
        simp [hm, hn, hl]
      have h2 : loopFullSsa.exports call.modAtom call.funAtom call.args.length = Export.undefined := by
        change loopFullBeam.exports call.modAtom call.funAtom call.args.length = Export.undefined
        rw [loopFullBeam_exports]; simp [hm, hn, hl]
      rw [h1, h2]
  · simp [ha]

private theorem loopTargetSsa_funs_eq : loopTargetSsa.funs = loopFullSsa.funs := by
  funext m i
  have h1 : loopTargetSsa.funs m i = none := by
    cases i with
    | zero =>
      by_cases hm : m = 0
      · subst hm; rfl
      · change (do
          let f ← [loopCoreFn][0]?
          if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
        simp [loopCoreFn, hm]
    | succ k => rfl
  have h2 : loopFullSsa.funs m i = none := by
    change (if m = 0 then ([] : List (Nat × LocalFunEntry)).lookup i else none) = none
    split <;> rfl
  rw [h1, h2]

private theorem loopFullSsa_step2 {World : Type} (runtime : Runtime World) (s : State World)
    (hm : s.currentModule = 0) (hpc : s.frame.point.pc = 2) :
    FullSsa.step runtime loopFullSsa s = .next [] (s.atPc 3) := by
  have h2 : (loopFullSsa.blocks 0)[2]? = some (.control (.branch 3)) := by
    simp only [loopFullSsa, compile, Array.getElem?_map]; rfl
  simp [FullSsa.step, hm, hpc, h2, FullSsa.exec, FullSsa.execTerm, jump]

private theorem loopFullSsa_step3 {World : Type} (runtime : Runtime World) (s : State World)
    (hm : s.currentModule = 0) (hpc : s.frame.point.pc = 3) :
    FullSsa.step runtime loopFullSsa s =
      let (tr, next) := s.charge runtime 1
      .next tr (next.atPc 2) := by
  have h3 : (loopFullSsa.blocks 0)[3]? = some (.control (.branch 2)) := by
    simp only [loopFullSsa, compile, Array.getElem?_map]; rfl
  simp [FullSsa.step, hm, hpc, h3, FullSsa.exec, FullSsa.execTerm, jump]

theorem loopTargetSsa_step0 {World : Type} (runtime : Runtime World) (s : State World)
    (hm : s.currentModule = 0) (hpc : s.frame.point.pc = 0)
    (hreg0 : ∃ v, s.frame.regs 0 = some v) :
    FullSsa.step runtime loopTargetSsa s =
      let (tr, next) := s.charge runtime 1
      .next tr (next.atPc 0) := by
  obtain ⟨v, hv⟩ := hreg0
  have h0 : (loopTargetSsa.blocks 0)[0]? =
      some (.control (.condBr (.constant (.bool true)) ⟨0, [(0, .param 1)]⟩ ⟨0, [(0, .param 1)]⟩)) := rfl
  unfold FullSsa.step
  rw [hm, hpc, h0]
  have hupd : s.frame.regs.write 0 v = s.frame.regs := by
    funext r
    by_cases hr : r = 0
    · subst hr; simp [RegFile.write, hv]
    · simp [RegFile.write, hr]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.Operand.read, FullSsa.execEdge, hv, hupd,
    State.withRegs, jump]

theorem loopTargetSsa_step_yield :
    FullSsa.step loopRuntime loopTargetSsa loopState0 = .next [.evYield] loopState0 := by
  rw [loopTargetSsa_step0 loopRuntime loopState0 rfl rfl ⟨.int 42, rfl⟩]
  simp [loopState0, State.initial, State.charge, Spec.charge, loopRuntime, loopProcess,
    Spec.yieldTrace, State.atPc]

private theorem loopFullSsa_entry_eq {call : ExportedCall} {pt : Point}
    (h : call.entry loopFullSsa = some pt) : pt = ⟨0, 2⟩ ∧ call.args.length = 1 := by
  unfold ExportedCall.entry at h
  change (if call.args.all CallRep.term.accepts = true then
    match loopFullBeam.exports call.modAtom call.funAtom call.args.length with
    | .function pc => some ⟨call.modAtom, pc⟩
    | _ => none
  else none) = some pt at h
  rw [loopFullBeam_exports] at h
  by_cases hcond : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
  · rcases hcond with ⟨hm, hn, ha⟩
    simp only [hm, hn, ha, and_self, ↓reduceIte] at h
    split at h
    · exact ⟨Option.some.inj h.symm, ha⟩
    · cases h
  · simp only [hcond, ↓reduceIte] at h
    split at h <;> cases h

private theorem loopTargetSsa_entry_eq {call : ExportedCall} {pt : Point}
    (h : call.entry loopTargetSsa = some pt) : pt = ⟨0, 0⟩ ∧ call.args.length = 1 := by
  unfold ExportedCall.entry at h
  by_cases hcond : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
  · rcases hcond with ⟨hm, hn, ha⟩
    have hexp : loopTargetSsa.exports call.modAtom call.funAtom call.args.length = .function 0 := by
      rw [hm, hn, ha]; rfl
    rw [hexp] at h
    split at h
    · simp only [hm] at h
      exact ⟨Option.some.inj h.symm, ha⟩
    · cases h
  · have hexp : loopTargetSsa.exports call.modAtom call.funAtom call.args.length = Export.undefined := by
      change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
        if modAtom.val = call.modAtom ∧ funAtom.val = call.funAtom ∧ arity.val = call.args.length then some id else none) with
        | some id => _
        | none => Export.undefined) = Export.undefined
      simp [hcond]
    rw [hexp] at h
    split at h <;> cases h

/-- `ProductionOptStage` collapsing the decoded `loopFullSsa` (`pc 2: branch 3`,
`pc 3: branch 2`) into the 1-block self-loop `loopTargetSsa` (`CoreToFullSsa.program loopCoreSsa`),
with non-trivial diverging `InfiniteTraceRefinesAt` and automatic preemption certificate
via `StageProgress.ofCoreLowering loopCoreSsa_lower`. -/
theorem loopCollapseStage :
    ProductionOptStage (fun _ => True) loopFullSsa loopTargetSsa := by
  refine ProductionOptStage.ofRefines
    { exports := loopTargetSsa_exports_isSome
      signatures := congrArg funSignatures loopTargetSsa_funs_eq
      atoms := rfl }
    (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, hlen⟩ := loopTargetSsa_entry_eq ht
      obtain ⟨hptS, _⟩ := loopFullSsa_entry_eq hs
      subst hptT; subst hptS
      have hreg0Init : ∃ v, (State.initial ⟨0, 0⟩ process call.args).frame.regs 0 = some v := by
        cases hargs : call.args with
        | nil => simp [hargs] at hlen
        | cons x xs => exact ⟨x, rfl⟩
      have hsim : ∀ fuel (st : State World), st.currentModule = 0 → st.frame.point.pc = 0 →
          (∃ v, st.frame.regs 0 = some v) →
          eraseInternalEvents (TracedStep.run (FullSsa.step runtime loopTargetSsa) fuel st).1 = [] ∧
          (∀ fin, (TracedStep.run (FullSsa.step runtime loopTargetSsa) fuel st).2 ≠ some (.inl fin)) ∧
          eraseInternalEvents (TracedStep.run (FullSsa.step runtime loopFullSsa) (2 * fuel) (st.atPc 2)).1 = [] := by
        intro fuel
        induction fuel with
        | zero =>
          intro _ _ _ _
          exact ⟨rfl, fun _ h => by simp [TracedStep.run] at h, rfl⟩
        | succ k ih =>
          intro st hm hpc hreg
          have hT := loopTargetSsa_step0 runtime st hm hpc hreg
          have hF2 := loopFullSsa_step2 runtime (st.atPc 2) hm rfl
          have hF3 := loopFullSsa_step3 runtime (st.atPc 3) hm rfl
          have hch : (st.atPc 3).charge runtime 1 = ((st.charge runtime 1).1, (st.charge runtime 1).2.atPc 3) := by
            simp [State.charge, State.atPc]
          have hev : eraseInternalEvents (st.charge runtime 1).1 = [] := by
            simp only [State.charge, Spec.charge]
            split <;> rfl
          have hih := ih ((st.charge runtime 1).2.atPc 0)
            (by simp [State.atPc, State.charge]; exact hm) rfl
            (by simpa [State.atPc, State.charge] using hreg)
          refine ⟨?_, ?_, ?_⟩
          · simp only [TracedStep.run, hT, eraseInternalEvents_append, hev, List.nil_append]
            exact hih.1
          · intro fin
            simp only [TracedStep.run, hT]
            exact hih.2.1 fin
          · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
            have hat23 : (st.atPc 2).atPc 3 = st.atPc 3 := rfl
            have hat32 : ((st.charge runtime 1).2.atPc 3).atPc 2 = ((st.charge runtime 1).2.atPc 0).atPc 2 := rfl
            simp only [TracedStep.run, hF2, hat23, hF3, hch, hat32, eraseInternalEvents_append,
              hev, List.nil_append]
            exact hih.2.2
      unfold Opt.Extracted.ForwardRewrite.Refines
      have hinit2 : (State.initial ⟨0, 0⟩ process call.args).atPc 2 =
          State.initial ⟨0, 2⟩ process call.args := rfl
      constructor
      · rintro visible ⟨actual, ⟨fuel, rfl⟩, rfl⟩
        obtain ⟨hT, _, hF⟩ := hsim fuel (State.initial ⟨0, 0⟩ process call.args) rfl rfl hreg0Init
        rw [hinit2] at hF
        exact ⟨(TracedStep.run (FullSsa.step runtime loopFullSsa) (2 * fuel)
          (State.initial ⟨0, 2⟩ process call.args)).1, ⟨2 * fuel, rfl⟩, hF.trans hT.symm⟩
      · intro fuel trace final hfin
        obtain ⟨_, hnoFin, _⟩ := hsim fuel (State.initial ⟨0, 0⟩ process call.args) rfl rfl hreg0Init
        have hpair : (TracedStep.run (FullSsa.step runtime loopTargetSsa) fuel
            (State.initial ⟨0, 0⟩ process call.args)).2 = some (Sum.inl final) := by
          rw [hfin]
        exact (hnoFin final hpair).elim)
    (StageProgress.ofCoreLowering loopCoreSsa_lower (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, hlen⟩ := loopTargetSsa_entry_eq ht
      obtain ⟨hptS, _⟩ := loopFullSsa_entry_eq hs
      subst hptT; subst hptS
      have hreg0Init : ∃ v, (State.initial ⟨0, 0⟩ process call.args).frame.regs 0 = some v := by
        cases hargs : call.args with
        | nil => simp [hargs] at hlen
        | cons x xs => exact ⟨x, rfl⟩
      intro states events ⟨h0, hsteps⟩
      have hinv : ∀ n, (states n).currentModule = 0 ∧ (states n).frame.point.pc = 0 ∧
          (∃ v, (states n).frame.regs 0 = some v) ∧ eraseInternalEvents (events n) = [] := by
        intro n
        have hpc : (states n).currentModule = 0 ∧ (states n).frame.point.pc = 0 ∧
            (∃ v, (states n).frame.regs 0 = some v) := by
          induction n with
          | zero => rw [h0]; exact ⟨rfl, rfl, hreg0Init⟩
          | succ k ih =>
            have hk := hsteps k
            rw [loopTargetSsa_step0 runtime (states k) ih.1 ih.2.1 ih.2.2] at hk
            injection hk with _ hst
            rw [← hst]
            exact ⟨by simp [State.atPc]; exact ih.1, rfl,
              by simpa [State.atPc, State.charge] using ih.2.2⟩
        have hn := hsteps n
        rw [loopTargetSsa_step0 runtime (states n) hpc.1 hpc.2.1 hpc.2.2] at hn
        injection hn with hev _
        refine ⟨hpc.1, hpc.2.1, hpc.2.2, ?_⟩
        rw [← hev]
        change eraseInternalEvents (Spec.charge runtime.sliceReds (states n).process.reds 1).1 = []
        unfold Spec.charge
        split <;> rfl
      let srcStates : Nat → State World := fun k =>
        if k % 2 = 0 then (states (k / 2)).atPc 2 else (states (k / 2)).atPc 3
      let srcEvents : Nat → Trace := fun k =>
        if k % 2 = 0 then [] else events (k / 2)
      refine ⟨srcStates, srcEvents, ⟨by simp [srcStates, h0, State.initial, State.atPc], ?_⟩, ?_⟩
      · intro k
        by_cases heven : k % 2 = 0
        · have hodd : (k + 1) % 2 ≠ 0 := by omega
          have hdiv : (k + 1) / 2 = k / 2 := by omega
          simp only [srcStates, srcEvents, heven, hodd, ↓reduceIte, hdiv]
          exact loopFullSsa_step2 runtime ((states (k / 2)).atPc 2) (hinv (k / 2)).1 rfl
        · have hneven : (k + 1) % 2 = 0 := by omega
          have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
          simp only [srcStates, srcEvents, heven, hneven, ↓reduceIte, hdiv]
          rw [loopFullSsa_step3 runtime ((states (k / 2)).atPc 3) (hinv (k / 2)).1 rfl]
          have hch : ((states (k / 2)).atPc 3).charge runtime 1 =
              (((states (k / 2)).charge runtime 1).1, ((states (k / 2)).charge runtime 1).2.atPc 3) := by
            simp [State.charge, State.atPc]
          rw [hch]
          dsimp only
          have hst := hsteps (k / 2)
          rw [loopTargetSsa_step0 runtime (states (k / 2)) (hinv (k / 2)).1 (hinv (k / 2)).2.1 (hinv (k / 2)).2.2.1] at hst
          injection hst with hevEq hstEq
          exact congrArg₂ TracedStep.next hevEq (by rw [← hstEq]; rfl)
      · intro visible
        have hSrcNil : ∀ m, eraseInternalEvents (accumulated srcEvents m) = [] := by
          intro m
          induction m with
          | zero => rfl
          | succ k ih =>
            simp only [accumulated, eraseInternalEvents_append, ih, List.nil_append, srcEvents]
            split
            · rfl
            · exact (hinv (k / 2)).2.2.2
        have hTgtNil : ∀ m, eraseInternalEvents (accumulated events m) = [] := by
          intro m
          induction m with
          | zero => rfl
          | succ k ih =>
            simp only [accumulated, eraseInternalEvents_append, ih, List.nil_append]
            exact (hinv k).2.2.2
        constructor
        · rintro ⟨m, suf, hm⟩
          rw [hSrcNil m] at hm
          exact ⟨0, suf, hm⟩
        · rintro ⟨m, suf, hm⟩
          rw [hTgtNil m] at hm
          exact ⟨0, suf, hm⟩))

/-- `ProductionPipeline` for the diverging reduction-checking loop. -/
theorem loopPipeline :
    ProductionPipeline (fun _ => True) loopFullSsa loopTargetSsa :=
  ProductionPipeline.cons loopCollapseStage (ProductionPipeline.nil _)

end YieldModel

end BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
