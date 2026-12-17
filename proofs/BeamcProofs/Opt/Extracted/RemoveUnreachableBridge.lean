/-
  Front A-27: Zero-Callback Concrete Bridge for `opt.rewrite.remove_unreachable` on `CoreToFullSsa.program`

  Part 2 (`RemoveUnreachableBridge.lean`):
  - `RuEnv`: bundled static environment for a transforming `RemoveUnreachable.Layout f f'`.
  - `RuFrameRel` (`.body` / `.ext`), `RuContRel`, `RuRel` (exact register + process equality).
  - `RuStepResult`: bundles finite `MatchStep` + infinite `PairedStepProgress` (pure 1-to-1 lockstep).
  - `ru_initial_rel`, `ru_raise_step`, `ru_returnValues_step`, `ru_enterCall_step`,
    `ru_callLocal_step`, `ru_callExt_step`, `ru_callFun_step`, `ru_apply_step`.
-/
import BeamcProofs.Opt.Extracted.CoreToFullSsaModuleLayout
import BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete
import BeamcProofs.Opt.Extracted.TcoBridge
import BeamcProofs.Opt.FullPassSound.All12.MatchProgress

namespace BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete

open Aeneas Aeneas.Std Result ControlFlow BeamcCore.Opt
open BeamcProofs.Spec FullMachine FullSsa FullPassSound
open BeamcProofs.Opt.Extracted (Reaches liveIndices)
open BeamcProofs.Opt.Extracted.RemoveUnreachable (Layout)

/-! ### 1. Bundled environment `RuEnv` -/

/-- Bundled static environment for a transforming `RemoveUnreachable.Layout f f'`. -/
structure RuEnv {p q : ssa.SsaProgram} {fi : Usize}
    {f f' : ssa.SsaFunction} {external : Exports} {source target : Program}
    (layout : Layout f f')
    (hwf : RuProgramWf p fi external)
    (hfi : p.functions.val[fi.val]? = some f)
    (hq : q = { p with functions := p.functions.set fi f' })
    (hsrc : CoreToFullSsa.program (funIndex := none) p external = some source)
    (htgt : CoreToFullSsa.program (funIndex := none) q external = some target) where
  info : CoreToFullSsa.ProgramReplaceInfo p q fi f f' external source target
  origEntry : ssa.SsaBlock
  origEntryAt : f.blocks.val[0]? = some origEntry
  outEntry : ssa.SsaBlock
  outEntryAt : f'.blocks.val[0]? = some outEntry
  entryParamsEq : outEntry.params = origEntry.params

namespace RuEnv

variable {p q : ssa.SsaProgram} {fi : Usize}
  {f f' : ssa.SsaFunction} {external : Exports} {source target : Program}
  {layout : Layout f f'} {hwf : RuProgramWf p fi external}
  {hfi : p.functions.val[fi.val]? = some f}
  {hq : q = { p with functions := p.functions.set fi f' }}
  {hsrc : CoreToFullSsa.program (funIndex := none) p external = some source}
  {htgt : CoreToFullSsa.program (funIndex := none) q external = some target}

abbrev base (env : RuEnv layout hwf hfi hq hsrc htgt) : Nat := env.info.baseBefore
abbrev modAtom (_env : RuEnv layout hwf hfi hq hsrc htgt) : Nat := f.mod_atom.val
abbrev entry (env : RuEnv layout hwf hfi hq hsrc htgt) : List ssa.ValId := env.origEntry.params.val
abbrev linkS (_env : RuEnv layout hwf hfi hq hsrc htgt) : CoreToFullSsa.Link := CoreToFullSsa.programLink (funIndex := none) p
abbrev linkT (_env : RuEnv layout hwf hfi hq hsrc htgt) : CoreToFullSsa.Link := CoreToFullSsa.programLink (funIndex := none) q

/-- PC of `(b, pos)` in `source` for function `fi`. -/
def srcPc (env : RuEnv layout hwf hfi hq hsrc htgt) (b pos : Nat) : Nat :=
  CoreToFullSsa.blockPc f env.base b + pos

/-- PC of `(tb, pos)` in `target` for function `fi`. -/
def tgtPc (env : RuEnv layout hwf hfi hq hsrc htgt) (tb pos : Nat) : Nat :=
  CoreToFullSsa.blockPc f' env.base tb + pos

/-- Shifted PC for code outside function `fi`. -/
def shiftPc (env : RuEnv layout hwf hfi hq hsrc htgt) (m pcS : Nat) : Nat :=
  if m = env.modAtom then
    if pcS < env.base then pcS
    else env.base + env.info.arrT.size + (pcS - (env.base + env.info.arrS.size))
  else pcS

/-- Side-condition that `(m, pcS)` lies outside function `fi`'s code range. -/
def extPcOk (env : RuEnv layout hwf hfi hq hsrc htgt) (m pcS : Nat) : Prop :=
  m = env.modAtom → pcS < env.base ∨ env.base + env.info.arrS.size ≤ pcS

theorem origEntry_head (env : RuEnv layout hwf hfi hq hsrc htgt) :
    f.blocks.val.head? = some env.origEntry := by
  cases h : f.blocks.val with
  | nil => have := env.origEntryAt; rw [h] at this; cases this
  | cons b _ => have := env.origEntryAt; rw [h] at this; simpa using this

theorem outEntry_head (env : RuEnv layout hwf hfi hq hsrc htgt) :
    f'.blocks.val.head? = some env.outEntry := by
  cases h : f'.blocks.val with
  | nil => have := env.outEntryAt; rw [h] at this; cases this
  | cons b _ => have := env.outEntryAt; rw [h] at this; simpa using this

/-- Build `RuEnv` directly from `layout` and `ProgramReplaceInfo`. -/
noncomputable def mkOfInfo
    (info : CoreToFullSsa.ProgramReplaceInfo p q fi f f' external source target) :
    RuEnv layout hwf hfi hq hsrc htgt := by
  have hfHead : ∃ eb, f.blocks.val[0]? = some eb := by
    obtain ⟨_, _, hfn⟩ := CoreToFullSsa.program_function_some hsrc (List.mem_of_getElem? hfi)
    unfold CoreToFullSsa.function at hfn
    cases h : f.blocks.val with
    | nil => simp [h] at hfn
    | cons eb _ => exact ⟨eb, by simp⟩
  let origEntry := hfHead.choose
  have origEntryAt : f.blocks.val[0]? = some origEntry := hfHead.choose_spec
  have hEnt := layout.entry origEntryAt
  exact ⟨info, origEntry, origEntryAt, hEnt.choose, hEnt.choose_spec.1, hEnt.choose_spec.2.2⟩

/-! ### 2. Simulation relation `RuFrameRel`, `RuContRel`, `RuRel` -/

/-- Frame correspondence between `source` and `target` (exact register equality). -/
inductive RuFrameRel (env : RuEnv layout hwf hfi hq hsrc htgt) : Frame → Frame → Prop where
  | body {fS fT : Frame} (b : Nat) (origBlk : ssa.SsaBlock) (dense : U32) (outBlk : ssa.SsaBlock)
      (pos : Nat) :
      Reaches layout.graph b →
      f.blocks.val[b]? = some origBlk →
      layout.ids.val[b]? = some dense →
      f'.blocks.val[dense.val]? = some outBlk →
      pos ≤ origBlk.instrs.val.length →
      fS.point = ⟨env.modAtom, env.srcPc b pos⟩ →
      fT.point = ⟨env.modAtom, env.tgtPc dense.val pos⟩ →
      fS.regs = fT.regs →
      fS.handlers = [] → fT.handlers = [] →
      fS.caught = none → fT.caught = none →
      RuFrameRel env fS fT
  | ext {fS fT : Frame} :
      fS.point.modAtom = fT.point.modAtom →
      env.extPcOk fS.point.modAtom fS.point.pc →
      fT.point.pc = env.shiftPc fS.point.modAtom fS.point.pc →
      fS.regs = fT.regs →
      fS.handlers = [] → fT.handlers = [] →
      fS.caught = none → fT.caught = none →
      RuFrameRel env fS fT

/-- Saved continuation correspondence (uniform across `.body` and `.ext`). -/
structure RuContRel (env : RuEnv layout hwf hfi hq hsrc htgt) (cS cT : Continuation) : Prop where
  frame : env.RuFrameRel cS.frame cT.frame
  dst : cS.dst = cT.dst
  workerDsts : cS.workerDsts = cT.workerDsts
  /-- Reference code saves no protected call's exception edge. -/
  plain : cS.callHandler = none ∧ cT.callHandler = none

/-- Whole-state simulation relation for `opt.rewrite.remove_unreachable`. -/
structure RuRel (env : RuEnv layout hwf hfi hq hsrc htgt) {World : Type}
    (s t : State World) : Prop where
  frame : env.RuFrameRel s.frame t.frame
  stack : List.Forall₂ env.RuContRel s.stack t.stack
  process : s.process = t.process

theorem RuFrameRel.handlers_eq {env : RuEnv layout hwf hfi hq hsrc htgt} {fS fT : Frame}
    (h : env.RuFrameRel fS fT) : fS.handlers = [] ∧ fT.handlers = [] := by
  cases h <;> exact ⟨‹_›, ‹_›⟩

theorem RuFrameRel.regs_eq {env : RuEnv layout hwf hfi hq hsrc htgt} {fS fT : Frame}
    (h : env.RuFrameRel fS fT) : fS.regs = fT.regs := by
  cases h <;> assumption

theorem RuFrameRel.withRegs {env : RuEnv layout hwf hfi hq hsrc htgt} {fS fT : Frame}
    (h : env.RuFrameRel fS fT) (regs : RegFile) :
    env.RuFrameRel { fS with regs := regs } { fT with regs := regs } := by
  cases h with
  | body b origBlk dense outBlk pos hr ho hm hout hpos hpS hpT _ hhS hhT hcS hcT =>
    exact .body b origBlk dense outBlk pos hr ho hm hout hpos hpS hpT rfl hhS hhT hcS hcT
  | ext hm hext hsh _ hhS hhT hcS hcT =>
    exact .ext hm hext hsh rfl hhS hhT hcS hcT

/-! ### 3. Pure 1-to-1 step result `RuStepResult` -/

/-- Bundles finite `MatchStep` and infinite `Segment` progress (pure 1-to-1 lockstep). -/
structure RuStepResult {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) (s t : State World) : Prop where
  matched : ProgramSimulation.MatchStep (FullSsa.step runtime source) env.RuRel s
    (FullSsa.step runtime target t)
  progress : ∀ {obs t'}, FullSsa.step runtime target t = .next obs t' →
    ∃ n trace s',
      Segment (FullSsa.step runtime source) s n trace s' ∧
      env.RuRel s' t' ∧
      eraseInternalEvents trace = eraseInternalEvents obs ∧
      (n = 0 → (0 : Nat) < 0)
  /-- The lockstep also covers stuck targets: the source is stuck at the same pair. -/
  stuck : FullSsa.step runtime target t = .stuck → FullSsa.step runtime source s = .stuck

theorem RuStepResult.of_lockstep_next {World : Type} {runtime : Runtime World}
    {env : RuEnv layout hwf hfi hq hsrc htgt} {s t s' t' : State World} {ev : Trace}
    (hS : FullSsa.step runtime source s = .next ev s')
    (hT : FullSsa.step runtime target t = .next ev t')
    (hrel : env.RuRel s' t') :
    RuStepResult runtime env s t :=
  ⟨by rw [hT]; exact ⟨ev, s', by simpa using ProgramSimulation.Steps.next hS (.refl s'), rfl, hrel⟩,
   (fun h => by
     rw [hT] at h; cases h
     exact ⟨1, ev ++ [], s', .cons hS (.nil s'), hrel, by simp, fun h0 => by omega⟩),
   (fun h => by rw [hT] at h; cases h)⟩

theorem RuStepResult.of_lockstep_done {World : Type} {runtime : Runtime World}
    {env : RuEnv layout hwf hfi hq hsrc htgt} {s t : State World} {ev : Trace} {fin : Final}
    (hS : FullSsa.step runtime source s = .done ev fin)
    (hT : FullSsa.step runtime target t = .done ev fin) :
    RuStepResult runtime env s t :=
  ⟨by rw [hT]; exact ⟨[], ev, s, .refl s, hS, by simp⟩,
   (fun h => by rw [hT] at h; cases h),
   (fun h => by rw [hT] at h; cases h)⟩

theorem RuStepResult.of_lockstep_blocked {World : Type} {runtime : Runtime World}
    {env : RuEnv layout hwf hfi hq hsrc htgt} {s t s' t' : State World} {ev : Trace}
    (hS : FullSsa.step runtime source s = .blocked ev s')
    (hT : FullSsa.step runtime target t = .blocked ev t')
    (hrel : env.RuRel s' t') :
    RuStepResult runtime env s t :=
  ⟨by rw [hT]; exact ⟨[], ev, s, s', .refl s, hS, by simp, hrel⟩,
   (fun h => by rw [hT] at h; cases h),
   (fun h => by rw [hT] at h; cases h)⟩

theorem RuStepResult.of_stuck {World : Type} {runtime : Runtime World}
    {env : RuEnv layout hwf hfi hq hsrc htgt} {s t : State World}
    (hT : FullSsa.step runtime target t = .stuck)
    (hS : FullSsa.step runtime source s = .stuck) :
    RuStepResult runtime env s t :=
  ⟨by rw [hT]; trivial,
   (fun h => by rw [hT] at h; cases h),
   fun _ => hS⟩

/-! ### 4. Entry frame & initial-state relation -/

/-- Entry frame of function `fi` is related by `.body 0 ... 0` (since block 0 is trivially reachable
and `layout.ids[0] = some 0#u32`). -/
theorem entry_frame_rel (env : RuEnv layout hwf hfi hq hsrc htgt) (regs : RegFile) :
    env.RuFrameRel ⟨⟨env.modAtom, env.base⟩, regs, [], none⟩
                   ⟨⟨env.modAtom, env.base⟩, regs, [], none⟩ := by
  have bound := (List.getElem?_eq_some_iff.mp env.origEntryAt).1
  have graphLength := (FullPassSound.Gvn.production_block_successors layout.graphRun).1
  have atEntry : Reaches layout.graph 0 := .entry (by omega)
  obtain ⟨dense0, out0, _, hmap0, hout0, _, _, _, _⟩ := layout.retained env.origEntryAt atEntry
  have atZero : (liveIndices layout.live f.blocks.val.length)[0]? = some 0 := by
    cases lengthEq : f.blocks.val.length with
    | zero => omega
    | succ n =>
      have rangeZero : List.range (n + 1) = 0 :: List.range' 1 n := by
        rw [List.range_eq_range']; rfl
      simp [liveIndices, rangeZero, (layout.reach 0).mpr atEntry]
  obtain ⟨zeroId, zeroAt, zeroVal⟩ := layout.indexed 0 0 atZero
  have hdense0 : dense0 = 0#u32 := by
    have same : dense0 = zeroId := Option.some.inj (hmap0.symm.trans zeroAt)
    exact same.trans (UScalar.eq_of_val_eq (by simpa using zeroVal))
  subst hdense0
  exact .body 0 env.origEntry 0#u32 out0 0 atEntry env.origEntryAt hmap0 hout0 (Nat.zero_le _)
    (by simp [srcPc, CoreToFullSsa.blockPc]) (by simp [tgtPc, CoreToFullSsa.blockPc])
    rfl rfl rfl rfl rfl

theorem ru_initial_rel (env : RuEnv layout hwf hfi hq hsrc htgt) {World : Type}
    (call : ExportedCall) (process : Process World) {s t : Point}
    (hs : call.entry source = some s) (ht : call.entry target = some t) :
    env.RuRel (State.initial s process call.args) (State.initial t process call.args) := by
  unfold ExportedCall.entry at hs ht
  cases heid : (CoreToFullSsa.programLink (funIndex := none) p).exportId call.modAtom call.funAtom call.args.length with
  | none =>
    obtain ⟨hS, hT⟩ := env.info.exportsEqExternal call.modAtom call.funAtom call.args.length heid
    rw [hS] at hs; rw [hT] at ht
    cases hExp : external call.modAtom call.funAtom call.args.length with
    | function pc =>
      simp only [hExp] at hs ht
      split at hs <;> cases hs
      simp_all only [↓reduceIte, Option.some.injEq]
      have hneMod : call.modAtom ≠ env.modAtom := fun hEq =>
        hwf.externalNoMod f hfi call.funAtom call.args.length pc
          (by change call.modAtom = f.mod_atom.val at hEq; rw [← hEq]; exact hExp)
      subst ht
      exact ⟨.ext rfl (fun h => absurd h hneMod) (by simp [State.initial, shiftPc, hneMod])
        rfl rfl rfl rfl rfl, .nil, rfl⟩
    | builtin => simp [hExp] at hs
    | undefined => simp [hExp] at hs
  | some id =>
    obtain ⟨_, _, hfnS, _⟩ := env.info.exportsInternal call.modAtom call.funAtom call.args.length id heid
    cases hExpS : source.exports call.modAtom call.funAtom call.args.length with
    | builtin => simp [hExpS] at hs
    | undefined => simp [hExpS] at hs
    | function sp =>
      simp only [hExpS] at hs
      obtain ⟨tp, hExpT, hcases⟩ := hfnS sp hExpS
      simp only [hExpT] at ht
      split at hs <;> cases hs
      simp_all only [↓reduceIte, Option.some.injEq]
      subst ht
      rcases hcases with ⟨hm, hsp, htp, _⟩ | ⟨hout, htp⟩
      · have hfr := env.entry_frame_rel (fun reg => call.args[reg]?)
        have hm' : call.modAtom = env.modAtom := hm
        refine ⟨?_, .nil, rfl⟩
        simpa only [State.initial, hm', hsp, htp] using hfr
      · exact ⟨.ext rfl hout htp rfl rfl rfl rfl rfl, .nil, rfl⟩

/-! ### 5. Shared call, return, raise, export, closure & apply step helpers -/

private theorem unwind_empty_handlers {World : Type} (proc : Process World) (exc : Exception)
    (frame : Frame) (stack : List Continuation)
    (hf : frame.handlers = []) (hs : ∀ c ∈ stack, c.frame.handlers = [])
    (hp : ∀ c ∈ stack, c.callHandler = none) :
    unwind proc exc frame stack = .done [.evExit exc] (.exited exc) := by
  induction stack generalizing frame with
  | nil => unfold unwind; rw [hf]
  | cons c rest ih =>
    unfold unwind; rw [hf]
    simp only [hp c (List.mem_cons_self ..)]
    exact ih c.frame (hs c (List.mem_cons_self ..)) (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      (fun x hx => hp x (List.mem_cons_of_mem _ hx))

theorem stack_plain (env : RuEnv layout hwf hfi hq hsrc htgt)
    {sStk tStk : List Continuation} (hstack : List.Forall₂ env.RuContRel sStk tStk) :
    (∀ c ∈ sStk, c.callHandler = none) ∧ (∀ c ∈ tStk, c.callHandler = none) := by
  induction hstack with
  | nil => exact ⟨by simp, by simp⟩
  | cons hc _ ih =>
    exact ⟨fun c h => by rcases List.mem_cons.mp h with rfl | h; exact hc.plain.1; exact ih.1 c h,
           fun c h => by rcases List.mem_cons.mp h with rfl | h; exact hc.plain.2; exact ih.2 c h⟩

theorem stack_handlers_empty (env : RuEnv layout hwf hfi hq hsrc htgt)
    {sStk tStk : List Continuation} (hstack : List.Forall₂ env.RuContRel sStk tStk) :
    (∀ c ∈ sStk, c.frame.handlers = []) ∧ (∀ c ∈ tStk, c.frame.handlers = []) := by
  induction hstack with
  | nil => exact ⟨by simp, by simp⟩
  | cons hc _ ih =>
    obtain ⟨hhS, hhT⟩ := hc.frame.handlers_eq
    exact ⟨fun c h => by rcases List.mem_cons.mp h with rfl | h; exact hhS; exact ih.1 c h,
           fun c h => by rcases List.mem_cons.mp h with rfl | h; exact hhT; exact ih.2 c h⟩

theorem ru_raise_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t s1 t1 : State World}
    {pre : Trace} {exc : Exception}
    (hstepS : FullSsa.step runtime source s = (s1.raise exc).prepend pre)
    (hstepT : FullSsa.step runtime target t = (t1.raise exc).prepend pre)
    (hhS : s1.frame.handlers = []) (hhT : t1.frame.handlers = [])
    (hstack : List.Forall₂ env.RuContRel s1.stack t1.stack) :
    RuStepResult runtime env s t := by
  obtain ⟨hsH, htH⟩ := env.stack_handlers_empty hstack
  obtain ⟨hsP, htP⟩ := env.stack_plain hstack
  have hS : FullSsa.step runtime source s = .done (pre ++ [.evExit exc]) (.exited exc) := by
    rw [hstepS, State.raise, unwind_empty_handlers _ _ _ _ hhS hsH hsP]; rfl
  have hT : FullSsa.step runtime target t = .done (pre ++ [.evExit exc]) (.exited exc) := by
    rw [hstepT, State.raise, unwind_empty_handlers _ _ _ _ hhT htH htP]; rfl
  exact .of_lockstep_done hS hT

theorem ru_returnValues_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t s1 t1 : State World}
    {pre : Trace} {vals : List FullVal}
    (hstepS : FullSsa.step runtime source s = (returnValues s1 vals).prepend pre)
    (hstepT : FullSsa.step runtime target t = (returnValues t1 vals).prepend pre)
    (hstack : List.Forall₂ env.RuContRel s1.stack t1.stack)
    (hproc : s1.process = t1.process) :
    RuStepResult runtime env s t := by
  cases hsStk : s1.stack with
  | nil =>
    rw [hsStk] at hstack
    have htStk : t1.stack = [] := List.forall₂_nil_left_iff.mp hstack
    cases vals with
    | nil => exact .of_stuck (by rw [hstepT]; simp [returnValues, htStk, TracedStep.prepend])
               (by rw [hstepS]; simp [returnValues, hsStk, TracedStep.prepend])
    | cons v rest =>
      cases rest with
      | nil =>
        have hS : FullSsa.step runtime source s = .done (pre ++ [.evReturn v]) (.returned v) := by
          rw [hstepS]; simp [returnValues, hsStk, TracedStep.prepend]
        have hT : FullSsa.step runtime target t = .done (pre ++ [.evReturn v]) (.returned v) := by
          rw [hstepT]; simp [returnValues, htStk, TracedStep.prepend]
        exact .of_lockstep_done hS hT
      | cons _ _ => exact .of_stuck (by rw [hstepT]; simp [returnValues, htStk, TracedStep.prepend])
                      (by rw [hstepS]; simp [returnValues, hsStk, TracedStep.prepend])
  | cons cS restS =>
    rw [hsStk] at hstack
    cases htStk : t1.stack with
    | nil => rw [htStk] at hstack; cases hstack
    | cons cT restT =>
      rw [htStk] at hstack
      cases hstack with
      | cons hc hrest =>
        have hregEq : cS.frame.regs = cT.frame.regs := hc.frame.regs_eq
        have hwdEq : cS.workerDsts.getD [cS.dst] = cT.workerDsts.getD [cT.dst] := by rw [hc.dst, hc.workerDsts]
        cases hw : cS.frame.regs.writeMany (cS.workerDsts.getD [cS.dst]) vals with
        | none =>
          have hwT : cT.frame.regs.writeMany (cT.workerDsts.getD [cT.dst]) vals = none := by
            rw [← hregEq, ← hwdEq]; exact hw
          exact .of_stuck (by rw [hstepT]; simp [returnValues, htStk, hwT, TracedStep.prepend])
            (by rw [hstepS]; simp [returnValues, hsStk, hw, TracedStep.prepend])
        | some regs' =>
          have hwT : cT.frame.regs.writeMany (cT.workerDsts.getD [cT.dst]) vals = some regs' := by
            rw [← hregEq, ← hwdEq]; exact hw
          have hS : FullSsa.step runtime source s =
              .next (pre ++ []) ⟨{ cS.frame with regs := regs' }, restS, s1.process⟩ := by
            rw [hstepS]; simp [returnValues, hsStk, hw, TracedStep.prepend]
          have hT : FullSsa.step runtime target t =
              .next (pre ++ []) ⟨{ cT.frame with regs := regs' }, restT, t1.process⟩ := by
            rw [hstepT]; simp [returnValues, htStk, hwT, TracedStep.prepend]
          exact .of_lockstep_next hS hT ⟨hc.frame.withRegs regs', hrest, hproc⟩

theorem ru_enterCall_step {World : Type} (runtime : Runtime World)
    (env : RuEnv layout hwf hfi hq hsrc htgt) {s t s1 t1 : State World}
    {pre : Trace} {m pcS pcT : Nat} {vals : List FullVal} {mode : CallMode}
    (hstepS : FullSsa.step runtime source s = (enterCall s1 ⟨m, pcS⟩ vals mode).prepend pre)
    (hstepT : FullSsa.step runtime target t = (enterCall t1 ⟨m, pcT⟩ vals mode).prepend pre)
    (hframeCallee : env.RuFrameRel
      ⟨⟨m, pcS⟩, fun reg => vals[reg]?, [], none⟩
      ⟨⟨m, pcT⟩, fun reg => vals[reg]?, [], none⟩)
    (hcontKeep : ∀ dst, mode = .keep dst →
      env.RuContRel ⟨s1.advance.frame, dst, none, none⟩ ⟨t1.advance.frame, dst, none, none⟩)
    (hcontMany : ∀ dsts, mode = .keepMany dsts →
      env.RuContRel ⟨s1.advance.frame, 0, some dsts, none⟩ ⟨t1.advance.frame, 0, some dsts, none⟩)
    (hstack : List.Forall₂ env.RuContRel s1.stack t1.stack)
    (hproc : s1.process = t1.process) :
    RuStepResult runtime env s t := by
  cases mode with
  | tail =>
    exact .of_lockstep_next (ev := pre)
      (s' := ⟨⟨⟨m, pcS⟩, fun reg => vals[reg]?, [], none⟩, s1.stack, s1.process⟩)
      (t' := ⟨⟨⟨m, pcT⟩, fun reg => vals[reg]?, [], none⟩, t1.stack, t1.process⟩)
      (hstepS.trans (by simp [enterCall, TracedStep.prepend]))
      (hstepT.trans (by simp [enterCall, TracedStep.prepend]))
      ⟨hframeCallee, hstack, hproc⟩
  | keep dst =>
    exact .of_lockstep_next (ev := pre)
      (s' := ⟨⟨⟨m, pcS⟩, fun reg => vals[reg]?, [], none⟩, ⟨s1.advance.frame, dst, none, none⟩ :: s1.stack, s1.process⟩)
      (t' := ⟨⟨⟨m, pcT⟩, fun reg => vals[reg]?, [], none⟩, ⟨t1.advance.frame, dst, none, none⟩ :: t1.stack, t1.process⟩)
      (hstepS.trans (by simp [enterCall, TracedStep.prepend]))
      (hstepT.trans (by simp [enterCall, TracedStep.prepend]))
      ⟨hframeCallee, .cons (hcontKeep dst rfl) hstack, hproc⟩
  | keepMany dsts =>
    exact .of_lockstep_next (ev := pre)
      (s' := ⟨⟨⟨m, pcS⟩, fun reg => vals[reg]?, [], none⟩, ⟨s1.advance.frame, 0, some dsts, none⟩ :: s1.stack, s1.process⟩)
      (t' := ⟨⟨⟨m, pcT⟩, fun reg => vals[reg]?, [], none⟩, ⟨t1.advance.frame, 0, some dsts, none⟩ :: t1.stack, t1.process⟩)
      (hstepS.trans (by simp [enterCall, TracedStep.prepend]))
      (hstepT.trans (by simp [enterCall, TracedStep.prepend]))
      ⟨hframeCallee, .cons (hcontMany dsts rfl) hstack, hproc⟩

end RuEnv

end BeamcProofs.Opt.Extracted.RemoveUnreachableConcrete
