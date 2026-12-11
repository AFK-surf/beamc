import BeamcProofs.Spec.FullSsaFrame
import BeamcProofs.Refine.Resumable

/-!
# From frame simulations to program simulations

A `FrameSim` relates frames of a target program to frames of a source program and says, one
target frame step at a time, how the source frame matches it (`FullSsa.Frame.frameStep`): it stays
in the frame and lands related, or it ends with one frame step of the same outcome (a call saving
related callers, a return of the same values, the same exception, the same final outcome). It also
says how saved callers are resumed: by a return of equal values (`returns`) and by an exception
caught in them (`unwinds`).

`FrameSim.stuttering` lifts it to a `StutteringSimulation` of the whole programs, whatever the
callers are (`step_eq_resume`): states are related when their active frames are, their processes
are, and their saved callers are pairwise. `FrameSim.hop` is the resulting `ResumableHop`.

Nothing here knows which function a frame runs: a frame simulation of a whole program is the
union of the simulations of its functions (`StageResumable.of_funwise`).
-/

namespace BeamcProofs.Refine.FrameLift

open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.FullSsa.Frame
open BeamcProofs.Opt.FullPassSound (StepFn StutteringSimulation Segment eraseRuntimeEvents
  eraseRuntimeEvents_append)
open BeamcProofs.Top (ResumableHop resumeStep resumeStep_next)

variable {World : Type}

/-- A step of a state with the frame, callers and process spelled out. -/
theorem step_mk (runtime : Runtime World) (p : FullSsa.Program) (frame : Frame)
    (stack : List Continuation) (process : Process World) :
    FullSsa.step runtime p ⟨frame, stack, process⟩ =
      (frameStep runtime p frame process).resume stack :=
  step_eq_resume runtime p _

/-! ## Steps inside one frame -/

/-- `n` frame steps of `p` that stay in the frame (no caller saved). -/
inductive FSeg (runtime : Runtime World) (p : FullSsa.Program) :
    Frame → Process World → Nat → Trace → Frame → Process World → Prop
  | nil (frame : Frame) (process : Process World) : FSeg runtime p frame process 0 [] frame process
  | cons {frame frame' frame'' : Frame} {process process' process'' : Process World}
      {head tail : Trace} {n : Nat} :
      frameStep runtime p frame process = .next head frame' [] process' →
      FSeg runtime p frame' process' n tail frame'' process'' →
      FSeg runtime p frame process (n + 1) (head ++ tail) frame'' process''

/-- Frame steps are steps under any callers. -/
theorem FSeg.lift {runtime : Runtime World} {p : FullSsa.Program} {frame frame' : Frame}
    {process process' : Process World} {n : Nat} {trace : Trace}
    (seg : FSeg runtime p frame process n trace frame' process') (stack : List Continuation) :
    Segment (FullSsa.step runtime p) ⟨frame, stack, process⟩ n trace ⟨frame', stack, process'⟩ := by
  induction seg with
  | nil => exact .nil _
  | cons first _ ih =>
    refine .cons ?_ ih
    rw [step_mk, first]
    rfl

/-- Frame steps are steps of the resumed semantics too. -/
theorem FSeg.liftResume {runtime : Runtime World} {p : FullSsa.Program} {frame frame' : Frame}
    {process process' : Process World} {n : Nat} {trace : Trace}
    (seg : FSeg runtime p frame process n trace frame' process') (stack : List Continuation) :
    Segment (resumeStep (FullSsa.step runtime p)) ⟨frame, stack, process⟩ n trace
      ⟨frame', stack, process'⟩ := by
  induction seg with
  | nil => exact .nil _
  | cons first _ ih =>
    refine .cons (resumeStep_next ?_) ih
    rw [step_mk, first]
    rfl

/-! ## Matching outcomes -/

/-- The trace of a frame outcome. -/
def outTrace : FrameOut World → Trace
  | .next tr .. | .blocked tr .. | .ret tr .. | .raise tr .. | .final tr _ => tr
  | .stuck => []

/-- Two frame outcomes of the same shape: related frames, saved callers and processes, equal
values, exceptions and final outcomes. Traces are compared by the caller. -/
def OutRel (rel : Frame → Frame → Prop) (proc : Process World → Process World → Prop)
    (cont : Continuation → Continuation → Prop) : FrameOut World → FrameOut World → Prop
  | .next _ fg pg πg, .next _ ff pf πf => rel fg ff ∧ List.Forall₂ cont pg pf ∧ proc πg πf
  | .blocked _ fg pg πg, .blocked _ ff pf πf => rel fg ff ∧ List.Forall₂ cont pg pf ∧ proc πg πf
  | .ret _ vg πg, .ret _ vf πf => vg = vf ∧ proc πg πf
  | .raise _ eg πg, .raise _ ef πf => eg = ef ∧ proc πg πf
  | .final _ fg, .final _ ff => fg = ff
  | .stuck, .stuck => True
  | _, _ => False

/-- Where an exception lands in a saved caller: its protected call's handler, else its own
innermost handler; `none` when it passes through. -/
def catchIn (exc : Exception) (saved : Continuation) : Option Frame :=
  match saved.callHandler with
  | some handler =>
    some { saved.frame with point := { saved.frame.point with pc := handler.target },
                            caught := some (handler, exc) }
  | none =>
    match saved.frame.handlers with
    | handler :: handlers =>
      some { saved.frame with point := { saved.frame.point with pc := handler.target }, handlers,
                              caught := some (handler, exc) }
    | [] => none

theorem unwindCallers_cons (process : Process World) (exc : Exception) (saved : Continuation)
    (rest : List Continuation) :
    unwindCallers process exc (saved :: rest) =
      match catchIn exc saved with
      | some frame => .next [] ⟨frame, rest, process⟩
      | none => unwindCallers process exc rest := by
  rcases saved with ⟨⟨point, regs, handlers, caught⟩, dst, workerDsts, callHandler⟩
  cases callHandler with
  | some handler => rfl
  | none =>
    simp only [unwindCallers, catchIn]
    rw [unwind.eq_def]
    cases handlers with
    | cons handler handlers => rfl
    | nil => cases rest <;> rfl

/-! ## Frame simulations -/

/-- **A frame simulation** of `target` by `source`. -/
structure FrameSim (runtime : Runtime World) (target source : FullSsa.Program) where
  /-- Related active (or resumed) frames: target first. -/
  rel : Frame → Frame → Prop
  /-- Related processes. -/
  proc : Process World → Process World → Prop
  /-- Related saved callers. -/
  cont : Continuation → Continuation → Prop
  rank : Frame → Frame → Nat
  /-- One target frame step is matched by source frame steps that stay in the frame, then either
  nothing more (the target step stays in the frame too, and the rank drops when the source took no
  step) or one source frame step of the same outcome. -/
  step : ∀ {fg ff : Frame} {πg πf : Process World}, rel fg ff → proc πg πf →
    ∃ n trF ff' πf', FSeg runtime source ff πf n trF ff' πf' ∧
      ((∃ tr fg' πg', frameStep runtime target fg πg = .next tr fg' [] πg' ∧
          rel fg' ff' ∧ proc πg' πf' ∧ eraseRuntimeEvents trF = eraseRuntimeEvents tr ∧
          (n = 0 → rank fg' ff' < rank fg ff)) ∨
        (OutRel rel proc cont (frameStep runtime target fg πg) (frameStep runtime source ff' πf') ∧
          eraseRuntimeEvents (outTrace (frameStep runtime target fg πg)) =
            eraseRuntimeEvents (trF ++ outTrace (frameStep runtime source ff' πf'))))
  /-- A return of the same values resumes related callers, or neither. -/
  returns : ∀ {cg cf : Continuation} (values : List FullVal), cont cg cf →
    Option.Rel (fun rg rf => rel { cg.frame with regs := rg } { cf.frame with regs := rf })
      (cg.frame.regs.writeMany (cg.workerDsts.getD [cg.dst]) values)
      (cf.frame.regs.writeMany (cf.workerDsts.getD [cf.dst]) values)
  /-- An exception lands in related frames of related callers, or passes both. -/
  unwinds : ∀ {cg cf : Continuation} (exc : Exception), cont cg cf →
    Option.Rel rel (catchIn exc cg) (catchIn exc cf)

/-- One source frame step after frame steps that stay in the frame. -/
theorem FSeg.then {runtime : Runtime World} {p : FullSsa.Program} {frame frame' : Frame} {process process' : Process World}
    {n : Nat} {trace last : Trace} {stack : List Continuation} {s' : State World}
    (seg : FSeg runtime p frame process n trace frame' process')
    (stepped : FullSsa.step runtime p ⟨frame', stack, process'⟩ = .next last s') :
    Segment (FullSsa.step runtime p) ⟨frame, stack, process⟩ (n + 1) (trace ++ last) s' := by
  have := (seg.lift stack).append (Segment.cons stepped (Segment.nil s'))
  simpa only [List.append_nil] using this

namespace FrameSim

variable {runtime : Runtime World} {target source : FullSsa.Program}

/-- Related states: active frames, processes and saved callers. -/
def related (sim : FrameSim runtime target source) (t s : State World) : Prop :=
  sim.rel t.frame s.frame ∧ sim.proc t.process s.process ∧ List.Forall₂ sim.cont t.stack s.stack

/-- Matching whole steps, the source's trace after `pre`. -/
def StepRel (sim : FrameSim runtime target source) (pre : Trace) :
    TracedStep (State World) → TracedStep (State World) → Prop
  | .next trg t, .next trf s => eraseRuntimeEvents trg = eraseRuntimeEvents (pre ++ trf) ∧
      sim.related t s
  | .blocked trg t, .blocked trf s => eraseRuntimeEvents trg = eraseRuntimeEvents (pre ++ trf) ∧
      sim.related t s
  | .done trg fg, .done trf ff => eraseRuntimeEvents trg = eraseRuntimeEvents (pre ++ trf) ∧ fg = ff
  | .stuck, .stuck => True
  | _, _ => False

theorem StepRel.prepend (sim : FrameSim runtime target source) {pre trg trf : Trace}
    {x y : TracedStep (State World)}
    (traces : eraseRuntimeEvents trg = eraseRuntimeEvents (pre ++ trf))
    (h : sim.StepRel [] x y) : sim.StepRel pre (x.prepend trg) (y.prepend trf) := by
  cases x <;> cases y <;> simp only [StepRel, TracedStep.prepend] at h ⊢
  all_goals first
    | trivial
    | (obtain ⟨tr, rest⟩ := h
       refine ⟨?_, rest⟩
       simp only [eraseRuntimeEvents_append, List.nil_append] at tr traces ⊢
       rw [tr, traces, List.append_assoc])

theorem forall₂_append {α β : Type} {r : α → β → Prop} {a c : List α} {b d : List β}
    (first : List.Forall₂ r a b) (second : List.Forall₂ r c d) : List.Forall₂ r (a ++ c) (b ++ d) := by
  induction first with
  | nil => exact second
  | cons head _ ih => exact .cons head ih

theorem returnInto_rel (sim : FrameSim runtime target source) {πg πf : Process World}
    {sg sf : List Continuation} (values : List FullVal) (procs : sim.proc πg πf)
    (callers : List.Forall₂ sim.cont sg sf) :
    sim.StepRel [] (returnInto πg values sg) (returnInto πf values sf) := by
  cases callers with
  | nil =>
    rcases values with _ | ⟨value, _ | ⟨other, rest⟩⟩ <;> simp [returnInto, StepRel]
  | @cons cg cf _ _ head rest =>
    have resumed := sim.returns values head
    simp only [returnInto]
    revert resumed
    cases cg.frame.regs.writeMany (cg.workerDsts.getD [cg.dst]) values <;>
      cases cf.frame.regs.writeMany (cf.workerDsts.getD [cf.dst]) values <;>
      intro resumed <;> cases resumed
    · trivial
    · exact ⟨rfl, by assumption, procs, rest⟩

theorem unwindCallers_rel (sim : FrameSim runtime target source) {πg πf : Process World}
    {sg sf : List Continuation} (exc : Exception) (procs : sim.proc πg πf)
    (callers : List.Forall₂ sim.cont sg sf) :
    sim.StepRel [] (unwindCallers πg exc sg) (unwindCallers πf exc sf) := by
  induction callers with
  | nil => simp [unwindCallers, StepRel]
  | @cons cg cf _ _ head rest ih =>
    have landed := sim.unwinds exc head
    rw [unwindCallers_cons, unwindCallers_cons]
    revert landed
    cases catchIn exc cg <;> cases catchIn exc cf <;> intro landed <;> cases landed
    · exact ih
    · exact ⟨rfl, by assumption, procs, rest⟩

/-- Matching frame outcomes resume matching steps under related callers. -/
theorem resume_rel (sim : FrameSim runtime target source) {og of : FrameOut World}
    {sg sf : List Continuation} {pre : Trace} (outs : OutRel sim.rel sim.proc sim.cont og of)
    (traces : eraseRuntimeEvents (outTrace og) = eraseRuntimeEvents (pre ++ outTrace of))
    (callers : List.Forall₂ sim.cont sg sf) :
    sim.StepRel pre (og.resume sg) (of.resume sf) := by
  cases og <;> cases of <;> simp only [OutRel] at outs
  case next.next =>
    obtain ⟨frames, pushed, procs⟩ := outs
    exact ⟨traces, frames, procs, forall₂_append pushed callers⟩
  case blocked.blocked =>
    obtain ⟨frames, pushed, procs⟩ := outs
    exact ⟨traces, frames, procs, forall₂_append pushed callers⟩
  case ret.ret =>
    obtain ⟨rfl, procs⟩ := outs
    simp only [FrameOut.resume, pre_eq]
    exact StepRel.prepend sim traces (returnInto_rel sim _ procs callers)
  case raise.raise =>
    obtain ⟨rfl, procs⟩ := outs
    simp only [FrameOut.resume, pre_eq]
    exact StepRel.prepend sim traces (unwindCallers_rel sim _ procs callers)
  case final.final =>
    subst outs
    exact ⟨traces, rfl⟩
  case stuck.stuck => trivial

/-- **The lifting**: a frame simulation is a stuttering simulation of the programs. -/
def stuttering (sim : FrameSim runtime target source) :
    StutteringSimulation (FullSsa.step runtime target) (FullSsa.step runtime source) where
  related := sim.related
  rank t s := sim.rank t.frame s.frame
  continuing := by
    rintro ⟨fg, sg, πg⟩ ⟨ff, sf, πf⟩ ⟨frames, procs, callers⟩ output t' executed
    obtain ⟨n, trF, ff', πf', seg, stays | ⟨outs, traces⟩⟩ := sim.step frames procs
    · obtain ⟨tr, fg', πg', stepped, frames', procs', erased, ranked⟩ := stays
      rw [step_mk, stepped] at executed
      cases executed
      exact ⟨n, trF, ⟨ff', sf, πf'⟩, seg.lift sf, ⟨frames', procs', callers⟩, erased, ranked⟩
    · have matched := resume_rel sim outs traces callers
      rw [← step_mk, executed] at matched
      revert matched
      cases hsrc : (frameStep runtime source ff' πf').resume sf <;> intro matched <;>
        simp only [StepRel] at matched
      obtain ⟨erased, related'⟩ := matched
      rw [← step_mk] at hsrc
      exact ⟨n + 1, _, _, seg.then hsrc, related', erased.symm, fun h => absurd h (by omega)⟩
  finished := by
    rintro ⟨fg, sg, πg⟩ ⟨ff, sf, πf⟩ ⟨frames, procs, callers⟩ output final executed
    obtain ⟨n, trF, ff', πf', seg, stays | ⟨outs, traces⟩⟩ := sim.step frames procs
    · obtain ⟨tr, fg', πg', stepped, -⟩ := stays
      rw [step_mk, stepped] at executed
      cases executed
    · have matched := resume_rel sim outs traces callers
      rw [← step_mk, executed] at matched
      revert matched
      cases hsrc : (frameStep runtime source ff' πf').resume sf <;> intro matched <;>
        simp only [StepRel] at matched
      obtain ⟨erased, rfl⟩ := matched
      rw [← step_mk] at hsrc
      exact ⟨n, trF, _, ⟨ff', sf, πf'⟩, seg.lift sf, hsrc, erased.symm⟩
  suspended := by
    rintro ⟨fg, sg, πg⟩ ⟨ff, sf, πf⟩ ⟨frames, procs, callers⟩ output t' executed
    obtain ⟨n, trF, ff', πf', seg, stays | ⟨outs, traces⟩⟩ := sim.step frames procs
    · obtain ⟨tr, fg', πg', stepped, -⟩ := stays
      rw [step_mk, stepped] at executed
      cases executed
    · have matched := resume_rel sim outs traces callers
      rw [← step_mk, executed] at matched
      revert matched
      cases hsrc : (frameStep runtime source ff' πf').resume sf <;> intro matched <;>
        simp only [StepRel] at matched
      obtain ⟨erased, related'⟩ := matched
      rw [← step_mk] at hsrc
      exact ⟨n, trF, _, ⟨ff', sf, πf'⟩, _, seg.lift sf, hsrc, related', erased.symm⟩

/-- The target gets stuck only where the source does. -/
theorem stuckMatches (sim : FrameSim runtime target source) {t s : State World}
    (related : sim.related t s) (stuck : FullSsa.step runtime target t = .stuck) :
    ∃ n trace s', Segment (resumeStep (FullSsa.step runtime source)) s n trace s' ∧
      FullSsa.step runtime source s' = .stuck := by
  rcases t with ⟨fg, sg, πg⟩
  rcases s with ⟨ff, sf, πf⟩
  obtain ⟨frames, procs, callers⟩ := related
  obtain ⟨n, trF, ff', πf', seg, stays | ⟨outs, traces⟩⟩ := sim.step frames procs
  · obtain ⟨tr, fg', πg', stepped, -⟩ := stays
    rw [step_mk, stepped] at stuck
    cases stuck
  · have matched := resume_rel sim outs traces callers
    rw [← step_mk, stuck] at matched
    revert matched
    cases hsrc : (frameStep runtime source ff' πf').resume sf <;> intro matched <;>
      simp only [StepRel] at matched
    rw [← step_mk] at hsrc
    exact ⟨n, trF, ⟨ff', sf, πf'⟩, seg.liftResume sf, hsrc⟩

/-- **The hop of a frame simulation** from related states. -/
def hop (sim : FrameSim runtime target source) {t s : State World} (initial : sim.related t s) :
    ResumableHop (FullSsa.step runtime target) (FullSsa.step runtime source) t s :=
  ResumableHop.ofStuttering sim.stuttering initial sim.stuckMatches

end FrameSim

end BeamcProofs.Refine.FrameLift
