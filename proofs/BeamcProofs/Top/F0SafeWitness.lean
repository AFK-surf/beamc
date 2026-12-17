/-
R10 witness for the top premise `SafeFrom` (F0 closure table, row 25) on the F0 sample `f0.beam`
(`-module(f0). -export([f/0]). f() -> 42.`, `erlc +deterministic` of OTP 29.1.2,
`tests/fixtures/f0/f0.beam`).

`beam::decode_module` gives 20 instructions; the reference front end
(`Frontend.lowerInstruction`) lowers each to one row, so the source pc of an instruction is its
index:

```
 0 label 1          jump 1          10 move f0, x0                  move [atom f0] [x0]
 1 line 1           jump 2          11 call_ext_only 1, erlang:get_module_info/1   tail call
 2 func_info f0 f 0 raise           12 label 5                      jump 13
 3 label 2          jump 4          13 line 0                       jump 14
 4 move 42, x0      move [42] [x0]  14 func_info f0 module_info 1   raise
 5 return           ret x0          15 label 6                      jump 16
 6 label 3          jump 7          16 move x0, x1                  move [x0] [x1]
 7 line 0           jump 8          17 move f0, x0                  move [atom f0] [x0]
 8 func_info f0 module_info 0 raise 18 call_ext_only 2, erlang:get_module_info/2   tail call
 9 label 4          jump 10         19 int_code_end                 jump 20
```

and the exports are `f/0` at 3, `module_info/0` at 9 and `module_info/1` at 15.

`F0Shape` states exactly the rows a run from an export reaches, the export table and that
`erlang:get_module_info` is not a function of the program (it is a builtin or undefined).
`f0_safeFrom` proves `SafeFrom` from every `SourceBoot` of a source with that shape, for every
runtime: each run takes at most four steps and ends (`done`) by a return, by the builtin's
return or raise (`invokeBif` has no other outcome), or by `undef`. No step blocks, so the
scheduler's resumption (`resumeStep`) never applies.

The rows a run does not reach (the `func_info` raises, `int_code_end`) are not constrained, and
neither are the atom numbers: `A` is the module's atom, `E` / `G` those of `erlang` /
`get_module_info` under the linkage.
-/
import BeamcProofs.Top.Pipeline
import BeamcProofs.Top.F0.RunData
import BeamcProofs.Refine.Resumable

namespace BeamcProofs.Top.F0Safe

open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.FullPassSound (StepFn)
open BeamcProofs.Sim.BeamToSsa
open BeamcProofs.Sim.BeamToSsa.LiftGuard (SourceProgram SourceInstruction sourceStep projectSource)
open Aeneas.Std
open beamc_core.beam (BeamArg BeamInstr BeamModule)

/-- A source program has the shape of `f0.beam`'s projection on every row a run from an export
reaches. -/
structure F0Shape (src : SourceProgram) (A E G : Nat) : Prop where
  entry : ∀ m n a pc, src.tables.exports m n a = .function pc →
    m = A ∧ ((a = 0 ∧ pc = 3) ∨ (a = 0 ∧ pc = 9) ∨ (a = 1 ∧ pc = 15))
  builtin : ∀ k pc, src.tables.exports E G k ≠ .function pc
  r3 : src.fetch ⟨A, 3⟩ = some (.reference (.jump 4))
  r4 : src.fetch ⟨A, 4⟩ = some (.reference (.exec .move [.lit (.int 42)] [0]))
  r5 : src.fetch ⟨A, 5⟩ = some (.reference (.ret (.reg 0)))
  r9 : src.fetch ⟨A, 9⟩ = some (.reference (.jump 10))
  r10 : src.fetch ⟨A, 10⟩ = some (.reference (.exec .move [.lit (.atom A)] [0]))
  r11 : src.fetch ⟨A, 11⟩ = some (.reference (.callExt E G [.reg 0] .tail))
  r15 : src.fetch ⟨A, 15⟩ = some (.reference (.jump 16))
  r16 : src.fetch ⟨A, 16⟩ = some (.reference (.exec .move [.reg 0] [1]))
  r17 : src.fetch ⟨A, 17⟩ = some (.reference (.exec .move [.lit (.atom A)] [0]))
  r18 : src.fetch ⟨A, 18⟩ = some (.reference (.callExt E G [.reg 0, .reg 1] .tail))

variable {World : Type}

/-! ## Safety of a run that steps and then ends -/

theorem safe_of_done {S : Type} {step : StepFn S} {s : S} {trace : Trace} {final : Final}
    (h : step s = .done trace final) : SafeFrom step s := by
  intro n tr u seg
  cases seg with
  | nil => rw [h]; simp
  | cons first _ =>
    rw [resumeStep_done h] at first
    simp at first

theorem safe_of_ends {S : Type} {step : StepFn S} {s : S}
    (h : ∃ trace final, step s = .done trace final) : SafeFrom step s := by
  obtain ⟨_, _, h⟩ := h
  exact safe_of_done h

theorem safe_of_next {S : Type} {step : StepFn S} {s s' : S} {trace : Trace}
    (h : step s = .next trace s') (rest : SafeFrom step s') : SafeFrom step s := by
  intro n tr u seg
  cases seg with
  | nil => rw [h]; simp
  | cons first tail =>
    rw [resumeStep_next h] at first
    simp only [TracedStep.next.injEq] at first
    obtain ⟨rfl, rfl⟩ := first
    exact rest _ _ _ tail

/-! ## Steps of the reference rows -/

theorem step_reference (runtime : Runtime World) {src : SourceProgram} {s : State World}
    {ins : FullBeam.Instr} (h : src.fetch s.frame.point = some (.reference ins)) :
    sourceStep runtime src s = FullBeam.exec runtime src.tables s ins := by
  cases src with
  | reference p =>
    simp only [LiftGuard.SourceProgram.fetch, Option.map_eq_some_iff,
      SourceInstruction.reference.injEq, exists_eq_right] at h
    simp only [sourceStep, FullBeam.step, LiftGuard.SourceProgram.tables, State.currentModule, h]
  | extended tables code =>
    change (code s.currentModule)[s.frame.point.pc]? = some (.reference ins) at h
    simp only [sourceStep, LiftGuard.SourceProgram.tables, h]

/-- A tail call of `erlang:get_module_info` from a top-level frame without handlers ends: the
builtin returns or raises, or the function is undefined. -/
theorem callExt_tail_ends (runtime : Runtime World) (exports : Exports) (funs : FunEntries) (s : State World)
    (E G : Nat) (args : List FullVal) (hstack : s.stack = []) (hhandlers : s.frame.handlers = [])
    (hfun : ∀ pc, exports E G args.length ≠ .function pc)
    (notApply : runtime.isApply E G args.length = false) :
    ∃ trace final, FullMachine.callExt runtime exports funs s E G args .tail = .done trace final := by
  unfold FullMachine.callExt
  simp only [invokeExport_of_not_apply _ _ _ _ _ notApply]
  unfold FullMachine.invokeResolved State.charge
  cases he : exports E G args.length with
  | function pc => exact absurd he (hfun pc)
  | builtin =>
    simp only
    generalize runtime.callBif _ _ E G args = r
    obtain ⟨outcome, process, ev⟩ := r
    cases outcome <;>
      simp [TracedStep.prepend, FullMachine.returnCall, FullMachine.returnValue,
        FullMachine.returnValues, State.raise, FullMachine.unwind, hstack, hhandlers]
  | undefined =>
    simp [TracedStep.prepend, State.raise, FullMachine.unwind, hstack, hhandlers]

private theorem unwrap_atom2 (runtime : Runtime World) (E G a : Nat) (arg : FullVal)
    (hap : runtime.isApply E G 2 = true) :
    ∃ exc, unwrapApply runtime E G [.atom a, arg] = .raise exc [] 1 ∨
      unwrapApply runtime E G [.atom a, arg] = .raise exc [] 0 := by
  rw [unwrapApply]
  have hap' : runtime.isApply E G [FullVal.atom a, arg].length = true := hap
  simp only [hap', ↓reduceIte]
  split
  · split
    · exact ⟨_, .inl rfl⟩
    · exact ⟨_, .inr rfl⟩
  · exact ⟨_, .inr rfl⟩

/-- `module_info/1`'s tail call ends on every runtime: if the runtime's atom names make it
`erlang:apply/2`, the unwrapped call raises (its fun argument is an atom). -/
theorem callExt_tail_ends_atom2 (runtime : Runtime World) (exports : Exports) (funs : FunEntries)
    (s : State World) (E G a : Nat) (arg : FullVal) (hstack : s.stack = [])
    (hhandlers : s.frame.handlers = []) (hfun : ∀ pc, exports E G 2 ≠ .function pc) :
    ∃ trace final, FullMachine.callExt runtime exports funs s E G [.atom a, arg] .tail = .done trace final := by
  cases hap : runtime.isApply E G 2
  · exact callExt_tail_ends runtime exports funs s E G [.atom a, arg] hstack hhandlers hfun hap
  · obtain ⟨exc, hu⟩ := unwrap_atom2 runtime E G a arg hap
    have hap' : runtime.isApply E G [FullVal.atom a, arg].length = true := hap
    unfold FullMachine.callExt FullMachine.invokeExport
    simp only [hap', ↓reduceIte]
    rcases hu with hu | hu <;> rw [hu] <;>
      simp [State.charge, TracedStep.prepend, State.raise, FullMachine.unwind, hstack, hhandlers]

/-! ## The witness -/

/-- **`SafeFrom` on `f0.beam`**: from every source entry of a program with the shape of the
projection of `f0.beam`, no run gets stuck, under every runtime. -/
theorem f0_safeFrom {src : SourceProgram} {A E G : Nat} (shape : F0Shape src A E G)
    (runtime : Runtime World) (call : BeamcProofs.Opt.FullPassSound.ExportedCall)
    (process : Process World) (start : State World) (boot : SourceBoot src call process start) :
    SafeFrom (sourceStep runtime src) start := by
  obtain ⟨modAtom, funAtom, args⟩ := call
  obtain ⟨pc, hexp, rfl⟩ := boot
  dsimp only at hexp ⊢
  obtain ⟨rfl, hcase⟩ := shape.entry _ _ _ _ hexp
  rcases hcase with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · -- `f/0`: label, `move 42, x0`, `return`
    let s0 : State World := State.initial ⟨modAtom, 3⟩ process args
    let s1 := s0.atPc 4
    let s2 : State World :=
      { s1.advance.withRegs (s1.frame.regs.write 0 (.int 42)) with process := s1.process }
    have e0 : sourceStep runtime src s0 = .next [] s1 :=
      (step_reference runtime (s := s0) shape.r3).trans rfl
    have e1 : sourceStep runtime src s1 = .next [] s2 :=
      (step_reference runtime (s := s1) shape.r4).trans rfl
    have e2 : sourceStep runtime src s2 = .done [.evReturn (.int 42)] (.returned (.int 42)) :=
      (step_reference runtime (s := s2) shape.r5).trans rfl
    exact safe_of_next e0 (safe_of_next e1 (safe_of_done e2))
  · -- `module_info/0`: label, `move f0, x0`, `call_ext_only erlang:get_module_info/1`
    let s0 : State World := State.initial ⟨modAtom, 9⟩ process args
    let s1 := s0.atPc 10
    let s2 : State World :=
      { s1.advance.withRegs (s1.frame.regs.write 0 (.atom modAtom)) with process := s1.process }
    have e0 : sourceStep runtime src s0 = .next [] s1 :=
      (step_reference runtime (s := s0) shape.r9).trans rfl
    have e1 : sourceStep runtime src s1 = .next [] s2 :=
      (step_reference runtime (s := s1) shape.r10).trans rfl
    obtain ⟨t, f, hd⟩ := callExt_tail_ends runtime src.tables.exports src.tables.funs s2 E G [.atom modAtom]
      rfl rfl (fun pc => shape.builtin 1 pc) (by simp [Runtime.isApply])
    have e2 : sourceStep runtime src s2 = .done t f :=
      (step_reference runtime (s := s2) shape.r11).trans hd
    exact safe_of_next e0 (safe_of_next e1 (safe_of_done e2))
  · -- `module_info/1`: label, `move x0, x1`, `move f0, x0`,
    -- `call_ext_only erlang:get_module_info/2`
    rcases args with _ | ⟨arg, _ | ⟨_, _⟩⟩ <;> simp at ha
    let s0 : State World := State.initial ⟨modAtom, 15⟩ process [arg]
    let s1 := s0.atPc 16
    let s2 : State World :=
      { s1.advance.withRegs (s1.frame.regs.write 1 arg) with process := s1.process }
    let s3 : State World :=
      { s2.advance.withRegs (s2.frame.regs.write 0 (.atom modAtom)) with process := s2.process }
    have e0 : sourceStep runtime src s0 = .next [] s1 :=
      (step_reference runtime (s := s0) shape.r15).trans rfl
    have e1 : sourceStep runtime src s1 = .next [] s2 :=
      (step_reference runtime (s := s1) shape.r16).trans rfl
    have e2 : sourceStep runtime src s2 = .next [] s3 :=
      (step_reference runtime (s := s2) shape.r17).trans rfl
    obtain ⟨t, f, hd⟩ := callExt_tail_ends_atom2 runtime src.tables.exports src.tables.funs s3 E G
      modAtom arg rfl rfl (fun pc => shape.builtin 2 pc)
    have e3 : sourceStep runtime src s3 = .done t f :=
      (step_reference runtime (s := s3) shape.r18).trans hd
    exact safe_of_next e0 (safe_of_next e1 (safe_of_next e2 (safe_of_done e3)))


/-! ## The shape survives `canonicalModules`

The top theorem's source is `LiftSourceNames.canonicalModules names raw` (`SourceProgramOf`), which
renames only `MAKE_FUN` identities and the local function table. -/

theorem F0Shape.canonical {src : SourceProgram} {A E G : Nat} (shape : F0Shape src A E G)
    (names : LiftSourceNames.ModuleNames) :
    F0Shape (LiftSourceNames.canonicalModules names src) A E G := by
  have fetch := LiftSourceNames.canonical_fetch names src
  have ex := LiftSourceNames.canonical_exports names src
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ex]; exact shape.entry
  · rw [ex]; exact shape.builtin
  all_goals
    first
    | rw [fetch, shape.r3]; rfl
    | rw [fetch, shape.r4]; rfl
    | rw [fetch, shape.r5]; rfl
    | rw [fetch, shape.r9]; rfl
    | rw [fetch, shape.r10]; rfl
    | rw [fetch, shape.r11]; rfl
    | rw [fetch, shape.r15]; rfl
    | rw [fetch, shape.r16]; rfl
    | rw [fetch, shape.r17]; rfl
    | rw [fetch, shape.r18]; rfl

/-! ## `f0.beam` has the shape

`f0Module` is the decoded module of the run (`RunData.stF0.modules`, `F0-RUN-TRACE`: P3's export
of `beam::decode_module` + `take_reflection_chunks` on `tests/fixtures/f0/f0.beam`, checked by
`f0-rundata.sh --check`), and `f0Link` the run's linkage (`RunData.f0Link`: the lifted atom table
`stF0.core.atom_table`, with `erlang:get_module_info/1,2` as builtins). Under it the atoms are
`f0` = 31, `erlang` = 25, `get_module_info` = 34. The reference front end's projection
(`projectSource`) is evaluated in the kernel.

What stays open is the identification of `f0Source` with the `source` of `SourceOfModules` for
these bytes (F0 row 4, `projectModules` over the lift plan), not the module itself.

**Assembly constraint.** The instance holds for `model.link := RunData.f0Link` only: the atoms
`31 25 34` and `F0Shape.builtin` come from its `names` and its `builtin`, and `RunTrace.sound`'s
`linkTable` constrains `names` but not `builtin`. The top-level instantiation must therefore take
the model's link to be `f0Link` itself. -/

/-- The decoded module of the run. -/
def f0Module : BeamModule := F0.RunData.stF0.modules[0]'(by decide)

/-- The run's linkage. -/
abbrev f0Link : Frontend.Linkage := F0.RunData.f0Link

/-- The reference front end's projection of `f0.beam`, evaluated. -/
def f0Source : SourceProgram :=
  match projectSource f0Link f0Module [] with
  | some src => src
  | none => .extended {code := fun _ => #[], exports := fun _ _ _ => .undefined} (fun _ => #[])

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem f0_projectSource : projectSource f0Link f0Module [] = some f0Source := rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem f0Source_exports (m n a : Nat) :
    f0Source.tables.exports m n a =
      if m = 31 then
        match (#[((33, 1), 15), ((33, 0), 9), ((32, 0), 3)] : Array ((Nat × Nat) × Nat)).findSome?
            (fun (key, pc) => if key = (n, a) then some pc else none) with
        | some pc => .function pc
        | none => if f0Link.builtin m n a then .builtin else .undefined
      else if f0Link.builtin m n a then .builtin else .undefined := by
  -- The reference front end resolves a builtin first (`projectModule`); F0's builtins are names of
  -- module 25 (`erlang`), not of `f0` (31), so the order does not matter here.
  have key : f0Source.tables.exports m n a =
      if f0Link.builtin m n a then .builtin
      else if m = 31 then
        match (#[((33, 1), 15), ((33, 0), 9), ((32, 0), 3)] : Array ((Nat × Nat) × Nat)).findSome?
            (fun (key, pc) => if key = (n, a) then some pc else none) with
        | some pc => .function pc
        | none => .undefined
      else .undefined := rfl
  rw [key]
  by_cases hb : f0Link.builtin m n a = true
  · have hm : m ≠ 31 := by
      intro e; subst e
      simp [F0.RunData.f0Link, F0.RunData.f0Imports] at hb
    simp [hb, hm]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    all_goals
      by_cases hm : m = 31
      · simp only [hm, ↓reduceIte]
        try (split <;> rfl)
      · simp [hm]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem f0Source_shape : F0Shape f0Source 31 25 34 where
  entry := by
    intro m n a pc h
    rw [f0Source_exports] at h
    by_cases hm : m = 31
    · subst hm
      refine ⟨rfl, ?_⟩
      simp only [↓reduceIte] at h
      by_cases e1 : (33, 1) = (n, a)
      · simp [e1] at h; cases e1; simp_all
      by_cases e2 : (33, 0) = (n, a)
      · simp [e1, e2] at h; cases e2; simp_all
      by_cases e3 : (32, 0) = (n, a)
      · simp [e1, e2, e3] at h; cases e3; simp_all
      simp [e1, e2, e3] at h
      split at h <;> cases h
    · simp only [hm, ↓reduceIte] at h
      split at h <;> cases h
  builtin := by
    intro k pc h
    rw [f0Source_exports] at h
    simp only [show (25 : Nat) ≠ 31 by decide, ↓reduceIte] at h
    split at h <;> cases h
  r3 := rfl
  r4 := rfl
  r5 := rfl
  r9 := rfl
  r10 := rfl
  r11 := rfl
  r15 := rfl
  r16 := rfl
  r17 := rfl
  r18 := rfl

/-- **The R10 witness**: no run of `f0.beam` from any export gets stuck, under every runtime
and for every closure renaming, on the reference front end's projection of its decoded bytes. -/
theorem f0Module_safeFrom (names : LiftSourceNames.ModuleNames) (runtime : Runtime World)
    (call : BeamcProofs.Opt.FullPassSound.ExportedCall) (process : Process World)
    (start : State World)
    (boot : SourceBoot (LiftSourceNames.canonicalModules names f0Source) call process start) :
    SafeFrom (sourceStep runtime (LiftSourceNames.canonicalModules names f0Source)) start :=
  f0_safeFrom (f0Source_shape.canonical names) runtime call process start boot

end BeamcProofs.Top.F0Safe
