/-
`LIFT-HOP` (F0 closure table row 8) on the F0 run: the field `liftHop` of `OpenObligations` for
`st := stF0`, `model.link := f0Link`, `lifted := f0Lifted` (`LiftWitness`), at the linked entry
`f0LinkedStart`.

The target is `FullSsa.step runtime (LiftVertical.project f0Lifted)`, which is `f0Input`
(`f0_liftProject`). Its module 31 has twelve rows (`f0Input`, evaluated):

```
 0 checkReductions 1        4 checkReductions 1            8 checkReductions 1
 1 jump 2                   5 jump 6                       9 jump 10, x2 := x0
 2 x1 := 42                 6 x1 := f0                    10 x4 := f0
 3 return x1                7 tail call erlang:get_module_info(x1)
                                                          11 tail call erlang:get_module_info(x4, x2)
```

for `f/0` (entry 0), `module_info/0` (entry 4) and `module_info/1` (entry 8). Each function runs
a few quiet steps (the reduction check may yield, an erased runtime event) and ends. The source is
any program with the shape of `f0.beam`'s projection (`F0Safe.F0Shape`, as for row 25), whose
exports name the three functions (`exportsAgree`) and resolve `erlang:get_module_info` to a
builtin, as `linkExternal f0Link` does (`builtin`). Each source run takes quiet steps (labels and
moves) and ends at the same outcome: the return of 42, or the builtin's return or exception. The
builtin sees the same world and request on both sides (the target's extra reduction check
changes only the reduction budget), so the two runs have the same visible events.
`ResumableHop.ofQuietRun` turns each pair of runs into a hop.

What stays a hypothesis: that the source of the top theorem
(`LiftSourceNames.canonicalModules names raw` for the run's plan) has this shape, exports and
builtins (`F0SourceFacts`), stated in the field's quantifiers as `F0RunSource`. This is F0 row 4
(the projection of the run's module, E1). `f0Source_facts` proves the facts for the reference
projection `f0Source`, so row 4 is left with `raw = f0Source`. `f0_liftHop_field` is the field.
-/
import BeamcProofs.Top.F0.LiftWitness
import BeamcProofs.Top.F0.SourceFacts
import BeamcProofs.Top.F0SafeWitness
import BeamcProofs.Sim.BeamToSsa.LiftResumable

namespace BeamcProofs.Top.F0.LiftHop

open BeamcProofs.Spec BeamcProofs.Spec.FullMachine
open BeamcProofs.Opt.FullPassSound (Segment eraseInternalEvents eraseInternalEvents_append ExportedCall)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftGuard (SourceProgram sourceStep)
open BeamcProofs.Top.F0.RunData BeamcProofs.Top.F0.LinksWitness BeamcProofs.Top.F0.LiftWitness
open BeamcProofs.Top.F0Safe (F0Shape step_reference)
open BeamcProofs.Top.F0.SourceFacts (F0SourceFacts F0RunSource)

variable {World : Type}

/-! ## Helpers -/

/-- The state after a continuing step (`d` otherwise). -/
def nextOf {σ : Type} (t : TracedStep σ) (d : σ) : σ :=
  match t with
  | .next _ s => s
  | _ => d

/-- The events of a continuing step (none otherwise). -/
def traceOf {σ : Type} (t : TracedStep σ) : Trace :=
  match t with
  | .next tr _ => tr
  | _ => []

theorem step_eq_next {σ : Type} {t : TracedStep σ} (d : σ) (h : ∃ tr s, t = .next tr s) :
    t = .next (traceOf t) (nextOf t d) := by
  obtain ⟨tr, s, rfl⟩ := h
  rfl

theorem erase_charge (slice budget cost : Nat) :
    eraseInternalEvents (Spec.charge slice budget cost).1 = [] := by
  unfold Spec.charge
  split <;> simp [yieldTrace, eraseInternalEvents]

theorem erase_state_charge (runtime : Runtime World) (s : State World) (cost : Nat) :
    eraseInternalEvents (s.charge runtime cost).1 = [] :=
  erase_charge _ _ _

/-- The visible end of a builtin tail call from a top-level frame: the builtin's event, then the
return of its value or the exit with its exception. -/
def bifEnd (runtime : Runtime World) (process : Process World) (caller E G : Nat) (args : List FullVal) :
    Trace × Final :=
  let result := runtime.bifCall process caller E G args
  match result.1 with
  | .returned v => (result.2.2 ++ [.evReturn v], .returned v)
  | .raised exc => (result.2.2 ++ [.evExit exc], .exited exc)

/-- `bifEnd` reads the process's world and heap. -/
theorem bifEnd_congr {runtime : Runtime World} {process other : Process World}
    (worlds : process.world = other.world) (heaps : process.heap = other.heap)
    (caller E G : Nat) (args : List FullVal) :
    bifEnd runtime process caller E G args = bifEnd runtime other caller E G args := by
  unfold bifEnd
  rw [Runtime.bifCall_congr worlds heaps]

/-- A builtin tail call from a top-level frame without handlers ends at `bifEnd`, after the
call's reduction charge. -/
theorem callExt_builtin_tail (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) {E G : Nat} {args : List FullVal} (builtin : exports E G args.length = .builtin)
    (notApply : runtime.isApply E G args.length = false)
    (hstack : s.stack = []) (hhandlers : s.frame.handlers = []) :
    callExt runtime exports funs s E G args .tail =
      .done ((s.charge runtime 1).1 ++ (bifEnd runtime s.process s.currentModule E G args).1)
        (bifEnd runtime s.process s.currentModule E G args).2 := by
  rcases h : runtime.bifCall s.process s.frame.point.modAtom E G args with ⟨outcome, world, trace⟩
  cases outcome <;>
    simp [callExt, invokeExport_of_not_apply _ _ _ _ _ notApply, invokeResolved, builtin,
      Runtime.callBif_bifStep, Runtime.bifCall_with_reds, State.charge, State.currentModule, h,
      bifEnd, TracedStep.prepend, returnCall, returnValue, returnValues, State.raise, unwind,
      hstack, hhandlers]

/-! ## The target rows

`f0ModelOf P` is `P` with module 31's rows written out, so that the steps below reduce without
re-evaluating the translation; `f0Input_rows` evaluates the translation once. -/

/-- Module 31 of `f0Input`, evaluated. -/
def f0Rows : Array FullSsa.Block := #[
  .control (.checkReductions 1),
  .control (.condBr (.constant (.bool true)) ⟨2, []⟩ ⟨2, []⟩),
  .prim ⟨.move, [.constant (.int 42)], [1], none⟩,
  .control (.retMany [.param 2]),
  .control (.checkReductions 1),
  .control (.condBr (.constant (.bool true)) ⟨6, []⟩ ⟨6, []⟩),
  .prim ⟨.move, [.constant (.atom 31)], [1], none⟩,
  .control (.callImport 25 34 [.param 2] .tail),
  .control (.checkReductions 1),
  .control (.condBr (.constant (.bool true)) ⟨10, [(2, .param 1)]⟩ ⟨10, [(2, .param 1)]⟩),
  .prim ⟨.move, [.constant (.atom 31)], [4], none⟩,
  .control (.callImport 25 34 [.param 5, .param 3] .tail)]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem f0Input_rows : f0Input.blocks 31 = f0Rows := by
  rfl

/-- Any program whose module 31 has the rows `f0Rows`, with those rows written out (so that its
steps reduce whatever the rest of the program is). -/
def f0ModelOf (P : FullSsa.Program) : FullSsa.Program :=
  { P with blocks := fun m => if m = 31 then f0Rows else P.blocks m }

theorem f0ModelOf_eq (P : FullSsa.Program) (rows : P.blocks 31 = f0Rows) : f0ModelOf P = P := by
  have blocks : (fun m => if m = 31 then f0Rows else P.blocks m) = P.blocks := by
    funext m
    by_cases hm : m = 31
    · subst hm
      simp [rows]
    · simp [hm]
  unfold f0ModelOf
  rw [blocks]

/-! ## The hop -/

set_option maxHeartbeats 1000000 in
/-- **`LIFT-HOP` on the F0 run, for any target program with the F0 rows.** The target `P` is
used only through module 31's rows (`rows`) and the two imports it calls (`builtin1`, `builtin2`),
so the hop holds for every linkage's translation of the run (`LiftHopParam`). From every booted
export with term arguments, `P` refines every source with the shape of `f0.beam`'s projection, as
a `ResumableHop` from the linked entry `f0LinkedStart` to the source entry. -/
theorem f0_liftHop_on (P : FullSsa.Program) (rows : P.blocks 31 = f0Rows)
    (tbuiltin1 : P.exports 25 34 1 = .builtin) (tbuiltin2 : P.exports 25 34 2 = .builtin)
    {src : SourceProgram} (facts : F0SourceFacts src)
    (runtime : Runtime World)
    (notApply1 : runtime.isApply 25 34 1 = false) (notApply2 : runtime.isApply 25 34 2 = false) (call : ExportedCall) (process : Process World) (start : State World)
    (terms : call.args.all (CallRep.accepts .term) = true)
    (boot : SourceBoot src call process start) :
    Nonempty (BeamcProofs.Top.ResumableHop (FullSsa.step runtime P)
      (sourceStep runtime src) (f0LinkedStart call process) start) := by
  obtain ⟨shape, exportsAgree, builtin1, builtin2⟩ := facts
  rw [← f0ModelOf_eq P rows]
  replace tbuiltin1 : (f0ModelOf P).exports 25 34 1 = .builtin := tbuiltin1
  replace tbuiltin2 : (f0ModelOf P).exports 25 34 2 = .builtin := tbuiltin2
  obtain ⟨modAtom, funAtom, args⟩ := call
  obtain ⟨pc, hexp, rfl⟩ := boot
  dsimp only at hexp terms ⊢
  obtain ⟨rfl, hcase⟩ := shape.entry _ _ _ _ hexp
  have named := exportsAgree _ _ _ hexp
  rcases hcase with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · -- `f/0`
    obtain rfl : funAtom = 32 := by omega
    rcases args with _ | ⟨_, _⟩ <;> simp at ha
    have linked : f0LinkedStart ⟨31, 32, []⟩ process = State.initial ⟨31, 0⟩ process [] := by
      simp only [f0LinkedStart, ExportedCall.entry, terms, ↓reduceIte, List.length_nil,
        f0Input_export_f]
    rw [linked]
    let tstep := FullSsa.step runtime (f0ModelOf P)
    let t0 : State World := State.initial ⟨31, 0⟩ process []
    let t1 := nextOf (tstep t0) t0
    let t2 := nextOf (tstep t1) t1
    let t3 := nextOf (tstep t2) t2
    have e0 := step_eq_next (t := tstep t0) t0 ⟨_, _, rfl⟩
    have e1 := step_eq_next (t := tstep t1) t1 ⟨_, _, rfl⟩
    have e2 := step_eq_next (t := tstep t2) t2 ⟨_, _, rfl⟩
    have fin : tstep t3 = .done [.evReturn (.int 42)] (.returned (.int 42)) := rfl
    have quiet : eraseInternalEvents (traceOf (tstep t0) ++ (traceOf (tstep t1) ++
        (traceOf (tstep t2) ++ []))) = [] := by
      have q0 : eraseInternalEvents (traceOf (tstep t0)) = [] := erase_state_charge runtime t0 1
      have q1 : traceOf (tstep t1) = [] := rfl
      have q2 : traceOf (tstep t2) = [] := rfl
      rw [q1, q2]
      simpa using q0
    let s0 : State World := State.initial ⟨31, 3⟩ process []
    let s1 := s0.atPc 4
    let s2 : State World :=
      { s1.advance.withRegs (s1.frame.regs.write 0 (.int 42)) with process := s1.process }
    have d0 : sourceStep runtime src s0 = .next [] s1 :=
      (step_reference runtime (s := s0) shape.r3).trans rfl
    have d1 : sourceStep runtime src s1 = .next [] s2 :=
      (step_reference runtime (s := s1) shape.r4).trans rfl
    have d2 : sourceStep runtime src s2 = .done [.evReturn (.int 42)] (.returned (.int 42)) :=
      (step_reference runtime (s := s2) shape.r5).trans rfl
    exact ⟨LiftResumable.ResumableHop.ofQuietRun
      (.cons e0 (.cons e1 (.cons e2 (.nil t3)))) quiet fin
      (.cons d0 (.cons d1 (.nil s2))) d2 (by simp)⟩
  · -- `module_info/0`
    obtain rfl : funAtom = 33 := by omega
    rcases args with _ | ⟨_, _⟩ <;> simp at ha
    have linked : f0LinkedStart ⟨31, 33, []⟩ process = State.initial ⟨31, 4⟩ process [] := by
      simp only [f0LinkedStart, ExportedCall.entry, terms, ↓reduceIte, List.length_nil,
        f0Input_export_module_info0]
    rw [linked]
    let tstep := FullSsa.step runtime (f0ModelOf P)
    let t0 : State World := State.initial ⟨31, 4⟩ process []
    let t1 := nextOf (tstep t0) t0
    let t2 := nextOf (tstep t1) t1
    let t3 := nextOf (tstep t2) t2
    have e0 := step_eq_next (t := tstep t0) t0 ⟨_, _, rfl⟩
    have e1 := step_eq_next (t := tstep t1) t1 ⟨_, _, rfl⟩
    have e2 := step_eq_next (t := tstep t2) t2 ⟨_, _, rfl⟩
    have call : tstep t3 = callExt runtime (f0ModelOf P).exports (f0ModelOf P).funs t3 25 34 [.atom 31] .tail := rfl
    have fin := call.trans (callExt_builtin_tail runtime (f0ModelOf P).exports (f0ModelOf P).funs t3 tbuiltin1 notApply1 rfl rfl)
    have quiet : eraseInternalEvents (traceOf (tstep t0) ++ (traceOf (tstep t1) ++
        (traceOf (tstep t2) ++ []))) = [] := by
      have q0 : eraseInternalEvents (traceOf (tstep t0)) = [] := erase_state_charge runtime t0 1
      have q1 : traceOf (tstep t1) = [] := rfl
      have q2 : traceOf (tstep t2) = [] := rfl
      rw [q1, q2]
      simpa using q0
    let s0 : State World := State.initial ⟨31, 9⟩ process []
    let s1 := s0.atPc 10
    let s2 : State World :=
      { s1.advance.withRegs (s1.frame.regs.write 0 (.atom 31)) with process := s1.process }
    have d0 : sourceStep runtime src s0 = .next [] s1 :=
      (step_reference runtime (s := s0) shape.r9).trans rfl
    have d1 : sourceStep runtime src s1 = .next [] s2 :=
      (step_reference runtime (s := s1) shape.r10).trans rfl
    have sameWorld : s2.process.world = t3.process.world := rfl
    have sameHeap : s2.process.heap = t3.process.heap := rfl
    have sameModule : s2.currentModule = t3.currentModule := rfl
    have d2 : sourceStep runtime src s2 = .done ((s2.charge runtime 1).1 ++
        (bifEnd runtime t3.process t3.currentModule 25 34 [.atom 31]).1)
        (bifEnd runtime t3.process t3.currentModule 25 34 [.atom 31]).2 := by
      rw [← bifEnd_congr sameWorld sameHeap, ← sameModule]
      exact (step_reference runtime (s := s2) shape.r11).trans
        (callExt_builtin_tail runtime src.tables.exports src.tables.funs s2 builtin1 notApply1 rfl rfl)
    exact ⟨LiftResumable.ResumableHop.ofQuietRun
      (.cons e0 (.cons e1 (.cons e2 (.nil t3)))) quiet fin
      (.cons d0 (.cons d1 (.nil s2))) d2
      (by simp [eraseInternalEvents_append, erase_state_charge])⟩
  · -- `module_info/1`
    obtain rfl : funAtom = 33 := by omega
    rcases args with _ | ⟨arg, _ | ⟨_, _⟩⟩ <;> simp at ha
    have linked : f0LinkedStart ⟨31, 33, [arg]⟩ process = State.initial ⟨31, 8⟩ process [arg] := by
      simp only [f0LinkedStart, ExportedCall.entry, terms, ↓reduceIte, List.length_singleton,
        f0Input_export_module_info1]
    rw [linked]
    let tstep := FullSsa.step runtime (f0ModelOf P)
    let t0 : State World := State.initial ⟨31, 8⟩ process [arg]
    let t1 := nextOf (tstep t0) t0
    let t2 := nextOf (tstep t1) t1
    let t3 := nextOf (tstep t2) t2
    have e0 := step_eq_next (t := tstep t0) t0 ⟨_, _, rfl⟩
    have e1 := step_eq_next (t := tstep t1) t1 ⟨_, _, rfl⟩
    have e2 := step_eq_next (t := tstep t2) t2 ⟨_, _, rfl⟩
    have call : tstep t3 = callExt runtime (f0ModelOf P).exports (f0ModelOf P).funs t3 25 34 [.atom 31, arg] .tail := rfl
    have fin := call.trans (callExt_builtin_tail runtime (f0ModelOf P).exports (f0ModelOf P).funs t3 tbuiltin2 notApply2 rfl rfl)
    have quiet : eraseInternalEvents (traceOf (tstep t0) ++ (traceOf (tstep t1) ++
        (traceOf (tstep t2) ++ []))) = [] := by
      have q0 : eraseInternalEvents (traceOf (tstep t0)) = [] := erase_state_charge runtime t0 1
      have q1 : traceOf (tstep t1) = [] := rfl
      have q2 : traceOf (tstep t2) = [] := rfl
      rw [q1, q2]
      simpa using q0
    let s0 : State World := State.initial ⟨31, 15⟩ process [arg]
    let s1 := s0.atPc 16
    let s2 : State World :=
      { s1.advance.withRegs (s1.frame.regs.write 1 arg) with process := s1.process }
    let s3 : State World :=
      { s2.advance.withRegs (s2.frame.regs.write 0 (.atom 31)) with process := s2.process }
    have d0 : sourceStep runtime src s0 = .next [] s1 :=
      (step_reference runtime (s := s0) shape.r15).trans rfl
    have d1 : sourceStep runtime src s1 = .next [] s2 :=
      (step_reference runtime (s := s1) shape.r16).trans rfl
    have d2 : sourceStep runtime src s2 = .next [] s3 :=
      (step_reference runtime (s := s2) shape.r17).trans rfl
    have sameWorld : s3.process.world = t3.process.world := rfl
    have sameHeap : s3.process.heap = t3.process.heap := rfl
    have sameModule : s3.currentModule = t3.currentModule := rfl
    have d3 : sourceStep runtime src s3 = .done ((s3.charge runtime 1).1 ++
        (bifEnd runtime t3.process t3.currentModule 25 34 [.atom 31, arg]).1)
        (bifEnd runtime t3.process t3.currentModule 25 34 [.atom 31, arg]).2 := by
      rw [← bifEnd_congr sameWorld sameHeap, ← sameModule]
      exact (step_reference runtime (s := s3) shape.r18).trans
        (callExt_builtin_tail runtime src.tables.exports src.tables.funs s3 builtin2 notApply2 rfl rfl)
    exact ⟨LiftResumable.ResumableHop.ofQuietRun
      (.cons e0 (.cons e1 (.cons e2 (.nil t3)))) quiet fin
      (.cons d0 (.cons d1 (.cons d2 (.nil s3)))) d3
      (by simp [eraseInternalEvents_append, erase_state_charge])⟩

/-- **`LIFT-HOP` on the F0 run.** `f0_liftHop_on` at the run's lifted program `f0Lifted`. -/
theorem f0_liftHop {src : SourceProgram} (facts : F0SourceFacts src)
    (runtime : Runtime World)
    (notApply1 : runtime.isApply 25 34 1 = false) (notApply2 : runtime.isApply 25 34 2 = false) (call : ExportedCall) (process : Process World) (start : State World)
    (terms : call.args.all (CallRep.accepts .term) = true)
    (boot : SourceBoot src call process start) :
    Nonempty (BeamcProofs.Top.ResumableHop (FullSsa.step runtime (LiftVertical.project f0Lifted))
      (sourceStep runtime src) (f0LinkedStart call process) start) := by
  rw [f0_liftProject]
  exact f0_liftHop_on f0Input f0Input_rows rfl rfl facts runtime notApply1 notApply2 call process start terms boot

/-- A call with an entry has term arguments (`ExportedCall.entry` checks them). The `entries`
field of `OpenObligations` gives an entry for every booted call, so the hypothesis `terms` of
`f0_liftHop` follows from it, with no premise of its own. -/
theorem terms_of_entry {call : ExportedCall} {program : FullSsa.Program} {point : Point}
    (entry : call.entry program = some point) :
    call.args.all (CallRep.accepts .term) = true := by
  unfold ExportedCall.entry at entry
  split at entry
  · assumption
  · cases entry

/-- **The `liftHop` field on the F0 run** (`SafeHop` form): owed only from a safe source; the hop
above holds without it. -/
theorem f0_liftHop_safe {src : SourceProgram} (facts : F0SourceFacts src)
    (runtime : Runtime World)
    (notApply1 : runtime.isApply 25 34 1 = false) (notApply2 : runtime.isApply 25 34 2 = false) (call : ExportedCall) (process : Process World) (start : State World)
    (terms : call.args.all (CallRep.accepts .term) = true)
    (boot : SourceBoot src call process start) :
    BeamcProofs.Top.SafeHop (FullSsa.step runtime (LiftVertical.project f0Lifted))
      (sourceStep runtime src) (f0LinkedStart call process) start :=
  fun _ => f0_liftHop facts runtime notApply1 notApply2 call process start terms boot

/-- **The `liftHop` field on the F0 run, in its quantifiers**, with `lifted := f0Lifted` and
`linkedStart := f0LinkedStart`, from the instance premise `F0RunSource` (row 4). `terms` is what
the open field `entries` gives through `terms_of_entry`. -/
theorem f0_liftHop_field {link : Frontend.Linkage} (run : F0RunSource link) (runtime : Runtime World)
    (notApply1 : runtime.isApply 25 34 1 = false) (notApply2 : runtime.isApply 25 34 2 = false) :
    ∀ plan raw names,
      BeamcCore.Lift.ssa.program.lift_prepare stF0.beam = Aeneas.Std.Result.ok (.Ok plan) →
      LiftSourceNames.projectModules link plan (moduleLiterals link stF0.beam.modules.val) =
        some (raw, names) →
      ∀ (call : ExportedCall) (process : Process World) (start : State World),
        call.args.all (CallRep.accepts .term) = true →
        SourceBoot (LiftSourceNames.canonicalModules names raw) call process start →
        BeamcProofs.Top.SafeHop (FullSsa.step runtime (LiftVertical.project f0Lifted))
          (sourceStep runtime (LiftSourceNames.canonicalModules names raw))
          (f0LinkedStart call process) start :=
  fun plan raw names prepared projected call process start terms boot =>
    f0_liftHop_safe (run plan raw names prepared projected) runtime notApply1 notApply2 call process start terms boot

end BeamcProofs.Top.F0.LiftHop
