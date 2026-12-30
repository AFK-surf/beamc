import BeamcProofs.Refine.FrameLift
import BeamcProofs.Opt.Extracted.RelocatedCodeRows

/-!
# Relocating one frame step

`exec_relocated` says that a row moved by a `PcLayout` executes as the original with every program
point relocated, on whole states. `frameStep_relocated` is the same on frames: the frame outcome
of the moved row is the original outcome with its frames and saved callers relocated
(`relocOut`). It is derived from the state-level theorem, not reproved: a frame outcome is
determined by how it resumes the relocated stacks (`resume_ext`), and relocation commutes with
resuming (`resume_relocated`).
-/

namespace BeamcProofs.Refine.FrameLift

open BeamcProofs.Spec FullMachine
open BeamcProofs.Spec.FullSsa.Frame
open BeamcProofs.Opt.FullPassSound (PcLayout rewriteBlock)
open BeamcProofs.Opt.Extracted.RelocatedCodeRegion (RowLayout exec_relocated)

variable {World : Type}

/-- A frame outcome with its frames and saved callers relocated. -/
def relocOut (layout : PcLayout) : FrameOut World → FrameOut World
  | .next tr frame pushed process =>
    .next tr (layout.frame frame) (pushed.map layout.continuation) process
  | .blocked tr frame pushed process =>
    .blocked tr (layout.frame frame) (pushed.map layout.continuation) process
  | .ret tr values process => .ret tr values process
  | .raise tr exc process => .raise tr exc process
  | .final tr fin => .final tr fin
  | .stuck => .stuck

/-! ## Relocation commutes with resuming -/

theorem returnInto_relocated (layout : PcLayout) (process : Process World) (values : List FullVal)
    (stack : List Continuation) :
    returnInto process values (stack.map layout.continuation) =
      layout.result (returnInto process values stack) := by
  cases stack with
  | nil => rcases values with _ | ⟨v, _ | ⟨w, rest⟩⟩ <;> rfl
  | cons saved rest =>
    cases hw : saved.frame.regs.writeMany (saved.workerDsts.getD [saved.dst]) values with
    | none =>
      simp [returnInto, PcLayout.continuation, PcLayout.frame, hw, PcLayout.result]
    | some regs =>
      simp [returnInto, PcLayout.continuation, PcLayout.frame, hw, PcLayout.result, PcLayout.state]

theorem unwindCallers_relocated (layout : PcLayout) (process : Process World) (exc : Exception)
    (stack : List Continuation) :
    unwindCallers process exc (stack.map layout.continuation) =
      layout.result (unwindCallers process exc stack) := by
  cases stack with
  | nil => rfl
  | cons saved rest =>
    cases hc : saved.callHandler with
    | none =>
      simp only [List.map_cons, unwindCallers, PcLayout.continuation, hc, Option.map_none]
      exact layout.unwind process exc saved.frame rest
    | some handler =>
      simp [unwindCallers, PcLayout.continuation, hc, PcLayout.result, PcLayout.state,
        PcLayout.frame, PcLayout.point, PcLayout.handler]

theorem resume_relocated (layout : PcLayout) (out : FrameOut World) (stack : List Continuation) :
    (relocOut layout out).resume (stack.map layout.continuation) =
      layout.result (out.resume stack) := by
  cases out with
  | next tr frame pushed process =>
    simp [relocOut, FrameOut.resume, PcLayout.result, PcLayout.state, List.map_append]
  | blocked tr frame pushed process =>
    simp [relocOut, FrameOut.resume, PcLayout.result, PcLayout.state, List.map_append]
  | ret tr values process =>
    simp only [relocOut, FrameOut.resume, pre_eq, PcLayout.prepend, returnInto_relocated]
  | raise tr exc process =>
    simp only [relocOut, FrameOut.resume, pre_eq, PcLayout.prepend, unwindCallers_relocated]
  | final tr fin => rfl
  | stuck => rfl

/-! ## A frame outcome is determined by its resumptions -/

theorem writeMany_length : ∀ {regs out : RegFile} {slots : List Nat} {values : List FullVal},
    regs.writeMany slots values = some out → slots.length = values.length
  | _, _, [], [], _ => rfl
  | _, _, _ :: _, _ :: _, h => by
    simp only [RegFile.writeMany] at h
    simp only [List.length_cons, writeMany_length h]
  | _, _, [], _ :: _, h => by simp [RegFile.writeMany] at h
  | _, _, _ :: _, [], h => by simp [RegFile.writeMany] at h

theorem writeMany_range' : ∀ (values : List FullVal) (start : Nat) (regs : RegFile),
    ∃ out, regs.writeMany (List.range' start values.length) values = some out ∧
      ∀ k, k < values.length → out (start + k) = values[k]?
  | [], start, regs => ⟨regs, rfl, fun k h => absurd h (Nat.not_lt_zero k)⟩
  | value :: values, start, regs => by
    obtain ⟨out, written, reads⟩ := writeMany_range' values (start + 1) (regs.write start value)
    refine ⟨out, ?_, ?_⟩
    · simpa only [List.length_cons, List.range'_succ, RegFile.writeMany] using written
    · intro k hk
      cases k with
      | zero =>
        -- later writes are above `start`
        have keep : ∀ (vs : List FullVal) (s : Nat) (r o : RegFile), start < s →
            r.writeMany (List.range' s vs.length) vs = some o → o start = r start := by
          intro vs
          induction vs with
          | nil =>
            intro s r o _ h
            simp only [List.length_nil, List.range'_zero, RegFile.writeMany, Option.some.injEq] at h
            rw [h]
          | cons w ws ih =>
            intro s r o lt h
            simp only [List.length_cons, List.range'_succ, RegFile.writeMany] at h
            rw [ih (s + 1) _ o (by omega) h]
            simp only [RegFile.write]
            rw [if_neg (by omega)]
        rw [Nat.add_zero, keep values (start + 1) _ out (by omega) written]
        simp [RegFile.write]
      | succ k =>
        have := reads k (by simpa using hk)
        rw [show start + (k + 1) = start + 1 + k by omega, this]
        simp

/-- The probe caller: a protected call (`callHandler`) waiting for `n` results in registers
`0 … n-1` of an empty frame. -/
def probeFrame : Frame := { point := ⟨0, 0⟩, regs := fun _ => none }

def probe (n : Nat) : Continuation :=
  { frame := probeFrame, dst := 0, workerDsts := some (List.range' 0 n),
    callHandler := some ⟨0, 0, .tryHandler⟩ }

theorem writeMany_range'_reads {regs out : RegFile} {values : List FullVal} {start : Nat}
    (written : regs.writeMany (List.range' start values.length) values = some out) :
    ∀ k, k < values.length → out (start + k) = values[k]? := by
  obtain ⟨out', written', reads⟩ := writeMany_range' values start regs
  rw [written'] at written
  cases written
  exact reads

section observations

theorem next_resume (tr : Trace) (f : Frame) (pu : List Continuation) (p : Process World)
    (stack : List Continuation) :
    (FrameOut.next tr f pu p).resume stack = .next tr ⟨f, pu ++ stack, p⟩ := rfl

theorem blocked_resume (tr : Trace) (f : Frame) (pu : List Continuation) (p : Process World)
    (stack : List Continuation) :
    (FrameOut.blocked tr f pu p).resume stack = .blocked tr ⟨f, pu ++ stack, p⟩ := rfl

theorem final_resume (tr : Trace) (fin : Final) (stack : List Continuation) :
    (FrameOut.final tr fin : FrameOut World).resume stack = .done tr fin := rfl

theorem stuck_resume (stack : List Continuation) :
    (FrameOut.stuck : FrameOut World).resume stack = .stuck := rfl

theorem raise_nil (tr : Trace) (e : Exception) (p : Process World) :
    (FrameOut.raise tr e p).resume [] = .done (tr ++ [.evExit e]) (.exited e) := by
  simp only [FrameOut.resume, pre_eq, unwindCallers, TracedStep.prepend]

theorem ret_nil (tr : Trace) (vs : List FullVal) (p : Process World) :
    (FrameOut.ret tr vs p).resume [] = .stuck ∨
      ∃ v, (FrameOut.ret tr vs p).resume [] = .done (tr ++ [.evReturn v]) (.returned v) := by
  rcases vs with _ | ⟨v, _ | ⟨w, rest⟩⟩
  · left; simp only [FrameOut.resume, pre_eq, returnInto, TracedStep.prepend]
  · right; exact ⟨v, by simp only [FrameOut.resume, pre_eq, returnInto, TracedStep.prepend]⟩
  · left; simp only [FrameOut.resume, pre_eq, returnInto, TracedStep.prepend]

theorem raise_probe (layout : PcLayout) (tr : Trace) (e : Exception) (p : Process World)
    (n : Nat) :
    ∃ s : State World, (FrameOut.raise tr e p).resume [layout.continuation (probe n)] = .next tr s ∧
      s.stack = [] ∧ s.process = p ∧ s.frame.caught.isSome = true := by
  simp only [FrameOut.resume, pre_eq, unwindCallers, PcLayout.continuation, probe,
    Option.map_some, TracedStep.prepend, List.append_nil]
  exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem ret_probe (layout : PcLayout) (tr : Trace) (vs : List FullVal) (p : Process World) :
    ∃ s : State World,
      (FrameOut.ret tr vs p).resume [layout.continuation (probe vs.length)] = .next tr s := by
  obtain ⟨out, written, -⟩ := writeMany_range' vs 0 (layout.frame probeFrame).regs
  simp only [FrameOut.resume, pre_eq, returnInto, PcLayout.continuation, probe,
    Option.getD_some]
  rw [written]
  simp only [TracedStep.prepend, List.append_nil]
  exact ⟨_, rfl⟩

theorem ret_probe_inv (layout : PcLayout) {tr t : Trace} {vs : List FullVal} {p : Process World}
    {n : Nat} {s : State World}
    (h : (FrameOut.ret tr vs p).resume [layout.continuation (probe n)] = .next t s) :
    vs.length = n ∧ t = tr ∧ s.stack = [] ∧ s.process = p ∧ s.frame.caught = none ∧
      ∀ k, k < n → s.frame.regs k = vs[k]? := by
  simp only [FrameOut.resume, pre_eq, returnInto, PcLayout.continuation, probe,
    Option.getD_some] at h
  split at h
  · rename_i regs written
    simp only [TracedStep.prepend, List.append_nil, TracedStep.next.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have len := writeMany_length written
    simp only [List.length_range'] at len
    subst len
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · simp [PcLayout.frame, probeFrame]
    · intro k hk
      simpa using writeMany_range'_reads written k hk
  · simp [TracedStep.prepend] at h

end observations

/-- Two frame outcomes that resume every relocated stack alike are equal. The empty stack and
the probes `[probe n]` already tell them apart. -/
theorem resume_ext (layout : PcLayout) {x y : FrameOut World}
    (same : ∀ stack : List Continuation,
      x.resume (stack.map layout.continuation) = y.resume (stack.map layout.continuation)) :
    x = y := by
  have nil : x.resume [] = y.resume [] := same []
  have one : ∀ n, x.resume [layout.continuation (probe n)] =
      y.resume [layout.continuation (probe n)] := fun n => same [probe n]
  -- `ret` on a probe of its arity continues in a frame with no caught exception
  have retVs : ∀ {tr vs p} {z : FrameOut World},
      (FrameOut.ret tr vs p).resume [layout.continuation (probe vs.length)] =
        z.resume [layout.continuation (probe vs.length)] →
      ∃ s, z.resume [layout.continuation (probe vs.length)] = .next tr s ∧ s.stack = [] ∧
        s.process = p ∧ s.frame.caught = none ∧
          ∀ k, k < vs.length → s.frame.regs k = vs[k]? := by
    intro tr vs p z h
    obtain ⟨s, hs⟩ := ret_probe layout tr vs p
    obtain ⟨-, -, st, sp, sc, sr⟩ := ret_probe_inv layout hs
    exact ⟨s, h ▸ hs, st, sp, sc, sr⟩
  cases x with
  | next tr f pu p =>
    cases y with
    | next tr' f' pu' p' =>
      simp only [next_resume, List.append_nil, TracedStep.next.injEq, State.mk.injEq] at nil
      obtain ⟨rfl, rfl, rfl, rfl⟩ := nil; rfl
    | blocked => simp [next_resume, blocked_resume] at nil
    | ret tr' vs p' =>
      rcases ret_nil tr' vs p' with h | ⟨v, h⟩ <;> rw [h, next_resume] at nil <;> simp at nil
    | raise tr' e p' => rw [next_resume, raise_nil] at nil; simp at nil
    | final => simp [next_resume, final_resume] at nil
    | stuck => simp [next_resume, stuck_resume] at nil
  | blocked tr f pu p =>
    cases y with
    | next => simp [next_resume, blocked_resume] at nil
    | blocked tr' f' pu' p' =>
      simp only [blocked_resume, List.append_nil, TracedStep.blocked.injEq, State.mk.injEq] at nil
      obtain ⟨rfl, rfl, rfl, rfl⟩ := nil; rfl
    | ret tr' vs p' =>
      rcases ret_nil tr' vs p' with h | ⟨v, h⟩ <;> rw [h, blocked_resume] at nil <;> simp at nil
    | raise tr' e p' => rw [blocked_resume, raise_nil] at nil; simp at nil
    | final => simp [blocked_resume, final_resume] at nil
    | stuck => simp [blocked_resume, stuck_resume] at nil
  | ret tr vs p =>
    cases y with
    | next tr' f' pu' p' =>
      rcases ret_nil tr vs p with h | ⟨v, h⟩ <;> rw [h, next_resume] at nil <;> simp at nil
    | blocked tr' f' pu' p' =>
      rcases ret_nil tr vs p with h | ⟨v, h⟩ <;> rw [h, blocked_resume] at nil <;> simp at nil
    | ret tr' vs' p' =>
      obtain ⟨s, hs, -, sp, -, sr⟩ := retVs (one vs.length)
      obtain ⟨len, rfl, -, sp', -, sr'⟩ := ret_probe_inv layout hs
      subst sp'
      have : vs = vs' := by
        apply List.ext_getElem?
        intro k
        by_cases hk : k < vs.length
        · rw [← sr k hk, sr' k hk]
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      subst this; subst sp; rfl
    | raise tr' e p' =>
      obtain ⟨s, hs, -, -, sc, -⟩ := retVs (one vs.length)
      obtain ⟨s', hs', -, -, sc'⟩ := raise_probe layout tr' e p' vs.length
      rw [hs'] at hs
      simp only [TracedStep.next.injEq] at hs
      obtain ⟨-, rfl⟩ := hs
      simp [sc] at sc'
    | final tr' fin =>
      obtain ⟨s, hs, -⟩ := retVs (one vs.length)
      simp [final_resume] at hs
    | stuck =>
      obtain ⟨s, hs, -⟩ := retVs (one vs.length)
      simp [stuck_resume] at hs
  | raise tr e p =>
    obtain ⟨s, hs, -, sp, sc⟩ := raise_probe layout tr e p 0
    cases y with
    | next => rw [next_resume, raise_nil] at nil; simp at nil
    | blocked => rw [blocked_resume, raise_nil] at nil; simp at nil
    | ret tr' vs p' =>
      obtain ⟨s', hs', -, -, sc', -⟩ := retVs (one vs.length).symm
      obtain ⟨s'', hs'', -, -, sc''⟩ := raise_probe layout tr e p vs.length
      rw [hs''] at hs'
      simp only [TracedStep.next.injEq] at hs'
      obtain ⟨-, rfl⟩ := hs'
      simp [sc'] at sc''
    | raise tr' e' p' =>
      obtain ⟨s', hs', -, sp', -⟩ := raise_probe layout tr' e' p' 0
      have o := one 0
      rw [hs, hs'] at o
      simp only [TracedStep.next.injEq] at o
      obtain ⟨rfl, rfl⟩ := o
      rw [raise_nil, raise_nil] at nil
      simp only [TracedStep.done.injEq, Final.exited.injEq] at nil
      obtain ⟨-, rfl⟩ := nil
      rw [← sp, sp']
    | final =>
      have o := one 0
      rw [hs, final_resume] at o; simp at o
    | stuck => rw [raise_nil, stuck_resume] at nil; simp at nil
  | final tr fin =>
    cases y with
    | next => simp [next_resume, final_resume] at nil
    | blocked => simp [blocked_resume, final_resume] at nil
    | ret tr' vs p' =>
      obtain ⟨s, hs, -⟩ := retVs (one vs.length).symm
      simp [final_resume] at hs
    | raise tr' e p' =>
      obtain ⟨s, hs, -⟩ := raise_probe layout tr' e p' 0
      have o := one 0
      rw [hs, final_resume] at o; simp at o
    | final tr' fin' =>
      simp only [final_resume, TracedStep.done.injEq] at nil
      obtain ⟨rfl, rfl⟩ := nil; rfl
    | stuck => simp [final_resume, stuck_resume] at nil
  | stuck =>
    cases y with
    | next => simp [next_resume, stuck_resume] at nil
    | blocked => simp [blocked_resume, stuck_resume] at nil
    | ret tr' vs p' =>
      obtain ⟨s, hs, -⟩ := retVs (one vs.length).symm
      simp [stuck_resume] at hs
    | raise tr' e p' => rw [raise_nil, stuck_resume] at nil; simp at nil
    | final => simp [final_resume, stuck_resume] at nil
    | stuck => rfl

/-! ## Relocating a frame step -/

theorem fExec_relocated (layout : PcLayout) (runtime : Runtime World) (source target : FullSsa.Program)
    (frame : Frame) (process : Process World) (row : FullSsa.Block)
    (exports : target.exports = layout.exports source.exports)
    (funs : target.funs = layout.closures source.funs)
    (checked : RowLayout layout frame.point row) :
    fExec runtime target (bare (layout.frame frame) process)
        (rewriteBlock (layout frame.point.modAtom) id row) =
      relocOut layout (fExec runtime source (bare frame process) row) := by
  apply resume_ext layout
  intro stack
  have moved := exec_relocated layout runtime source target ⟨frame, stack, process⟩ row exports funs
    checked
  rw [exec_eq, exec_eq] at moved
  change (fExec runtime target ⟨layout.frame frame, stack.map layout.continuation, process⟩
      (rewriteBlock (layout frame.point.modAtom) id row)).resume (stack.map layout.continuation) =
    layout.result ((fExec runtime source ⟨frame, stack, process⟩ row).resume stack) at moved
  rw [fExec_stack runtime target, fExec_stack runtime source frame stack] at moved
  rw [moved, resume_relocated]

/-- **A relocated frame step**: where the target holds the source's row moved by `layout`, the
frame step of the relocated frame is the relocated frame step. -/
theorem frameStep_relocated (layout : PcLayout) (runtime : Runtime World)
    (source target : FullSsa.Program) (frame : Frame) (process : Process World)
    (exports : target.exports = layout.exports source.exports)
    (funs : target.funs = layout.closures source.funs)
    (rows : (target.blocks frame.point.modAtom)[layout frame.point.modAtom frame.point.pc]? =
      ((source.blocks frame.point.modAtom)[frame.point.pc]?).map
        (rewriteBlock (layout frame.point.modAtom) id))
    (checked : ∀ row, (source.blocks frame.point.modAtom)[frame.point.pc]? = some row →
      RowLayout layout frame.point row) :
    frameStep runtime target (layout.frame frame) process =
      relocOut layout (frameStep runtime source frame process) := by
  change (match (target.blocks frame.point.modAtom)[layout frame.point.modAtom frame.point.pc]? with
      | none => .stuck
      | some block => fExec runtime target (bare (layout.frame frame) process) block) =
    relocOut layout (match (source.blocks frame.point.modAtom)[frame.point.pc]? with
      | none => .stuck
      | some block => fExec runtime source (bare frame process) block)
  rw [rows]
  cases fetched : (source.blocks frame.point.modAtom)[frame.point.pc]? with
  | none => rfl
  | some row =>
    exact fExec_relocated layout runtime source target frame process row exports funs
      (checked row fetched)

end BeamcProofs.Refine.FrameLift
