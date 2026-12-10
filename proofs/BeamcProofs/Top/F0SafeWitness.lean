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
theorem callExt_tail_ends (runtime : Runtime World) (exports : Exports) (s : State World)
    (E G : Nat) (args : List FullVal) (hstack : s.stack = []) (hhandlers : s.frame.handlers = [])
    (hfun : ∀ pc, exports E G args.length ≠ .function pc) :
    ∃ trace final, FullMachine.callExt runtime exports s E G args .tail = .done trace final := by
  unfold FullMachine.callExt FullMachine.invokeExport State.charge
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
    obtain ⟨t, f, hd⟩ := callExt_tail_ends runtime src.tables.exports s2 E G [.atom modAtom]
      rfl rfl (fun pc => shape.builtin 1 pc)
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
    obtain ⟨t, f, hd⟩ := callExt_tail_ends runtime src.tables.exports s3 E G
      [.atom modAtom, arg] rfl rfl (fun pc => shape.builtin 2 pc)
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

`f0Module` is `beam::decode_module` of `tests/fixtures/f0/f0.beam` (sha256 `c1948a44…f4af4ba`),
**transcribed by hand** field by field (after `stripReflection`); `f0Link` is its linkage when it
is the whole program, also chosen by hand (atom ids in table order, `erlang:get_module_info/1,2`
builtins). The reference front end's projection (`projectSource`) is evaluated in the kernel.

**Pending identification (F0 rows 0 / 4).** The witness is about the run of `f0.beam` only once
`f0Module` is shown equal (`rfl`) to the module of `RunTrace`'s `st.beam` (`Top/F0/RunData.lean`,
F0-RUN-TRACE, P3) and `f0Source` to the `source` of `SourceOfModules` for those bytes. That step must
also give the atoms `A E G` under the top theorem's `model.link` (constrained by `LinkAgrees`, not
necessarily `0 3 4`) and show that `erlang` is not a module of the program (`F0Shape.builtin`). -/

private def vec (xs : List α) (fits : xs.length ≤ Usize.max := by scalar_tac) : alloc.vec.Vec α :=
  alloc.vec.Vec.from xs fits

/-- The `Code` chunk of `f0.beam` as `beam::decode_module` returns it. -/
def f0Code : List BeamInstr := [
    ⟨1#u16, vec [.Unsigned 1#u64]⟩,
    ⟨153#u16, vec [.Unsigned 1#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 1#u32, .Unsigned 0#u64]⟩,
    ⟨1#u16, vec [.Unsigned 2#u64]⟩,
    ⟨64#u16, vec [.LiteralInt 42#i64, .XReg 0#u32]⟩,
    ⟨19#u16, vec []⟩,
    ⟨1#u16, vec [.Unsigned 3#u64]⟩,
    ⟨153#u16, vec [.Unsigned 0#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 2#u32, .Unsigned 0#u64]⟩,
    ⟨1#u16, vec [.Unsigned 4#u64]⟩,
    ⟨64#u16, vec [.Atom 0#u32, .XReg 0#u32]⟩,
    ⟨78#u16, vec [.Unsigned 1#u64, .Unsigned 0#u64]⟩,
    ⟨1#u16, vec [.Unsigned 5#u64]⟩,
    ⟨153#u16, vec [.Unsigned 0#u64]⟩,
    ⟨2#u16, vec [.Atom 0#u32, .Atom 2#u32, .Unsigned 1#u64]⟩,
    ⟨1#u16, vec [.Unsigned 6#u64]⟩,
    ⟨64#u16, vec [.XReg 0#u32, .XReg 1#u32]⟩,
    ⟨64#u16, vec [.Atom 0#u32, .XReg 0#u32]⟩,
    ⟨78#u16, vec [.Unsigned 2#u64, .Unsigned 1#u64]⟩,
    ⟨3#u16, vec []⟩]

/-- `beam::decode_module` of `f0.beam`, with the reflection chunks removed (`stripReflection`,
as `compile_program` does): every field as decoded. -/
def f0Module : BeamModule where
  «name» := "f0"
  atoms := vec ["f0", "f", "module_info", "erlang", "get_module_info"]
  exports := vec [⟨2#u32, 1#u32, 6#u32⟩, ⟨2#u32, 0#u32, 4#u32⟩, ⟨1#u32, 0#u32, 2#u32⟩]
  imports := vec [⟨3#u32, 4#u32, 1#u32⟩, ⟨3#u32, 4#u32, 2#u32⟩]
  funs := vec []
  literals := vec []
  records := vec []
  lines := vec [⟨0#u32, 0#u32⟩, ⟨0#u32, 3#u32⟩]
  type_chunk := vec [0#u8, 0#u8, 0#u8, 4#u8, 0#u8, 0#u8, 0#u8, 1#u8, 31#u8, 255#u8]
  code := vec f0Code (by rw [show f0Code.length = 20 from rfl]; scalar_tac)
  max_opcode := 181#u32
  label_count := 7#u32
  function_count := 3#u32
  locals := vec []
  strings := vec []
  line_files := vec ["f0.erl"]
  meta_chunk := vec [131#u8, 108#u8, 0#u8, 0#u8, 0#u8, 1#u8, 104#u8, 2#u8, 119#u8, 16#u8, 101#u8,
    110#u8, 97#u8, 98#u8, 108#u8, 101#u8, 100#u8, 95#u8, 102#u8, 101#u8, 97#u8, 116#u8, 117#u8,
    114#u8, 101#u8, 115#u8, 108#u8, 0#u8, 0#u8, 0#u8, 1#u8, 119#u8, 10#u8, 109#u8, 97#u8, 121#u8,
    98#u8, 101#u8, 95#u8, 101#u8, 120#u8, 112#u8, 114#u8, 106#u8, 106#u8]
  attr_chunk := vec []
  cinf_chunk := vec []
  on_load := none
  nifs := vec []
  code_format := 0#u32

/-- The linkage of a program made of `f0` alone: its atoms in table order, with
`erlang:get_module_info/1,2` builtins. -/
def f0Link : Frontend.Linkage :=
  ⟨f0Module.atoms.val, fun m f a => m == 3 && f == 4 && (a == 1 || a == 2)⟩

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
      if m = 0 then
        match (#[((2, 1), 15), ((2, 0), 9), ((1, 0), 3)] : Array ((Nat × Nat) × Nat)).findSome?
            (fun (key, pc) => if key = (n, a) then some pc else none) with
        | some pc => .function pc
        | none => if f0Link.builtin m n a then .builtin else .undefined
      else if f0Link.builtin m n a then .builtin else .undefined := rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem f0Source_shape : F0Shape f0Source 0 3 4 where
  entry := by
    intro m n a pc h
    rw [f0Source_exports] at h
    by_cases hm : m = 0
    · subst hm
      refine ⟨rfl, ?_⟩
      simp only [↓reduceIte] at h
      by_cases e1 : (2, 1) = (n, a)
      · simp [e1] at h; cases e1; simp_all
      by_cases e2 : (2, 0) = (n, a)
      · simp [e1, e2] at h; cases e2; simp_all
      by_cases e3 : (1, 0) = (n, a)
      · simp [e1, e2, e3] at h; cases e3; simp_all
      simp [e1, e2, e3, f0Link] at h
    · simp only [hm, ↓reduceIte] at h
      split at h <;> cases h
  builtin := by
    intro k pc h
    rw [f0Source_exports] at h
    simp only [show (3 : Nat) ≠ 0 by decide, ↓reduceIte] at h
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
