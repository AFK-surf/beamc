import BeamcProofs.Opt.FullPassSound.All12.EmittedIsaExamples

namespace BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass

open Aeneas Aeneas.Std Result beamc_core
open Frontend Spec FullMachine
open Sim (EventABI EventEdge EventFinal EventPath EventReductionRun EventState RedsBackend redsNat
  a64LTS a64RedsBackend x86LTS x86RedsBackend)
open Sim.BeamToSsa (byteTraces byteInfinite decodeToFullSsa)
open Sim.BeamToSsa.FullTrace (compile)
open Sim.EndToEnd (TraceSelection SelectedTrace exampleOps example_ops_get example_labels
  exampleMachine a64Init a64Init_match x86Init x86Init_match)
open BeamcProofs.Opt.FullPassSound.EmittedIsaExamples

section CbvSetup

set_option maxHeartbeats 40000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail
attribute [local cbv_opaque] Slice.from
attribute [local cbv_eval] Slice.from_val

open Lean Meta in
local cbv_simproc ↓ resolveWaveQPlatformBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

open Lean Meta in
local cbv_simproc ↓ resolveWaveQPlatformBitsProj ((System.Platform.getNumBits ()).val) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max

@[local cbv_eval] private theorem waveQPureEq {α : Type} (x : α) :
    (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem waveQUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem waveQU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem waveQScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem waveQScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem waveQIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem waveQIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]

/-- Concrete 100-byte `.beam` file for `m:f/1`
(`[label 1, func_info m f 1, label 2, return, int_code_end]`), decoded directly
inside Lean by the real Aeneas-extracted `beam.decode_module`. -/
def identityBeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x60#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x08#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x01#u8, 0x6D#u8, 0x01#u8, 0x66#u8,
    0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x1E#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x13#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8,
    0x13#u8, 0x03#u8, 0x00#u8, 0x00#u8,
    0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

/-- Concrete 104-byte `.beam` file for `m:f/1`
(`[label 1, func_info m f 1, label 2, jump {f, 2}, int_code_end]`), decoded
directly inside Lean by the real Aeneas-extracted `beam.decode_module`. -/
def loopBeamBytes : Slice U8 :=
  Slice.from [
    0x46#u8, 0x4F#u8, 0x52#u8, 0x31#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x60#u8, 0x42#u8, 0x45#u8, 0x41#u8, 0x4D#u8,
    0x41#u8, 0x74#u8, 0x55#u8, 0x38#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x08#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8, 0x01#u8, 0x6D#u8, 0x01#u8, 0x66#u8,
    0x43#u8, 0x6F#u8, 0x64#u8, 0x65#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x1F#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x3D#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x03#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8,
    0x01#u8, 0x10#u8, 0x02#u8, 0x12#u8, 0x22#u8, 0x10#u8, 0x01#u8, 0x20#u8,
    0x3D#u8, 0x25#u8, 0x03#u8, 0x00#u8,
    0x49#u8, 0x6D#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x04#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x00#u8,
    0x45#u8, 0x78#u8, 0x70#u8, 0x54#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x10#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8,
    0x00#u8, 0x00#u8, 0x00#u8, 0x01#u8, 0x00#u8, 0x00#u8, 0x00#u8, 0x02#u8] (by scalar_tac)

def concreteIdentityBeamModule : beam.BeamModule :=
  { identityBeamModule with
    exports := alloc.vec.Vec.from [⟨1#u32, 1#u32, 2#u32⟩] (by scalar_tac)
    lines := alloc.vec.Vec.from [⟨0#u32, 0#u32⟩] (by scalar_tac)
    line_files := alloc.vec.Vec.from ["m.erl"] (by scalar_tac)
    label_count := 3#u32
    function_count := 1#u32
    code := alloc.vec.Vec.from
      [⟨1#u16, alloc.vec.Vec.from [.Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨19#u16, alloc.vec.Vec.new _⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac) }

/-- Real Aeneas-extracted `beam.decode_module` evaluated in Lean via `cbv` on
the concrete 104-byte `identityBeamBytes`. -/
theorem identityBeamBytes_decode :
    beam.decode_module identityBeamBytes = ok (.Ok concreteIdentityBeamModule) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-! ## Part 1: Non-trivial `Event.evYield` preemption + diverging infinite trace
(`InfiniteTraceRefinesAt`) dual-ISA concrete witnesses -/

/-- Concrete decoded `BeamModule` for module `m` exporting `f/1` with bytecode
`[label 1, jump {f, 1}]`, forming a real diverging self-loop whose backward jump
charges 1 reduction per iteration and triggers `Event.evYield`. -/
def loopBeamModule : beam.BeamModule :=
  { «name» := "m"
    atoms := alloc.vec.Vec.from ["m", "f"] (by scalar_tac)
    exports := alloc.vec.Vec.from [⟨1#u32, 1#u32, 2#u32⟩] (by scalar_tac)
    imports := alloc.vec.Vec.new _
    funs := alloc.vec.Vec.new _
    literals := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _
    lines := alloc.vec.Vec.from [⟨0#u32, 0#u32⟩] (by scalar_tac)
    type_chunk := alloc.vec.Vec.new _
    code := alloc.vec.Vec.from
      [⟨1#u16, alloc.vec.Vec.from [.Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨2#u16, alloc.vec.Vec.from [.Atom 0#u32, .Atom 1#u32, .Unsigned 1#u64] (by scalar_tac)⟩,
       ⟨1#u16, alloc.vec.Vec.from [.Unsigned 2#u64] (by scalar_tac)⟩,
       ⟨61#u16, alloc.vec.Vec.from [.Label 2#u32] (by scalar_tac)⟩,
       ⟨3#u16, alloc.vec.Vec.new _⟩] (by scalar_tac)
    max_opcode := 61#u32
    label_count := 3#u32
    function_count := 1#u32
    locals := alloc.vec.Vec.new _
    strings := alloc.vec.Vec.new _
    line_files := alloc.vec.Vec.from ["m.erl"] (by scalar_tac)
    meta_chunk := alloc.vec.Vec.new _
    attr_chunk := alloc.vec.Vec.new _
    cinf_chunk := alloc.vec.Vec.new _
    on_load := none
    nifs := alloc.vec.Vec.new _
    code_format := 0#u32 }

/-- Real Aeneas-extracted `beam.decode_module` evaluated in Lean via `cbv` on
the concrete 84-byte `loopBeamBytes`. -/
theorem loopBeamBytes_decode :
    beam.decode_module loopBeamBytes = ok (.Ok loopBeamModule) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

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

private theorem loopTargetSsa_step0 {World : Type} (runtime : Runtime World) (s : State World)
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
          eraseRuntimeEvents (TracedStep.run (FullSsa.step runtime loopTargetSsa) fuel st).1 = [] ∧
          (∀ fin, (TracedStep.run (FullSsa.step runtime loopTargetSsa) fuel st).2 ≠ some (.inl fin)) ∧
          eraseRuntimeEvents (TracedStep.run (FullSsa.step runtime loopFullSsa) (2 * fuel) (st.atPc 2)).1 = [] := by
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
          have hev : eraseRuntimeEvents (st.charge runtime 1).1 = [] := by
            simp only [State.charge, Spec.charge]
            split <;> rfl
          have hih := ih ((st.charge runtime 1).2.atPc 0)
            (by simp [State.atPc, State.charge]; exact hm) rfl
            (by simpa [State.atPc, State.charge] using hreg)
          refine ⟨?_, ?_, ?_⟩
          · simp only [TracedStep.run, hT, eraseRuntimeEvents_append, hev, List.nil_append]
            exact hih.1
          · intro fin
            simp only [TracedStep.run, hT]
            exact hih.2.1 fin
          · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
            have hat23 : (st.atPc 2).atPc 3 = st.atPc 3 := rfl
            have hat32 : ((st.charge runtime 1).2.atPc 3).atPc 2 = ((st.charge runtime 1).2.atPc 0).atPc 2 := rfl
            simp only [TracedStep.run, hF2, hat23, hF3, hch, hat32, eraseRuntimeEvents_append,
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
          (∃ v, (states n).frame.regs 0 = some v) ∧ eraseRuntimeEvents (events n) = [] := by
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
        change eraseRuntimeEvents (Spec.charge runtime.sliceReds (states n).process.reds 1).1 = []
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
        have hSrcNil : ∀ m, eraseRuntimeEvents (accumulated srcEvents m) = [] := by
          intro m
          induction m with
          | zero => rfl
          | succ k ih =>
            simp only [accumulated, eraseRuntimeEvents_append, ih, List.nil_append, srcEvents]
            split
            · rfl
            · exact (hinv (k / 2)).2.2.2
        have hTgtNil : ∀ m, eraseRuntimeEvents (accumulated events m) = [] := by
          intro m
          induction m with
          | zero => rfl
          | succ k ih =>
            simp only [accumulated, eraseRuntimeEvents_append, ih, List.nil_append]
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

/-- Real 4-op AArch64 reduction-checking loop:
`Label 0; SUBS x27, x27, #1; B.LE label 0; B label 0`. -/
def loopA64Ops : Slice mach.MachOp :=
  Slice.from [.Label 0#u32, .AluRI .Sub 27#u8 1#i32, .Jcc .Le 0#u32, .Jmp 0#u32] (by scalar_tac)

/-- Real 4-op x86-64 reduction-checking loop:
`Label 0; SUB r14, 1; JLE label 0; JMP label 0`. -/
def loopX86Ops : Slice mach.MachOp :=
  Slice.from [.Label 0#u32, .AluRI .Sub 14#u8 1#i32, .Jcc .Le 0#u32, .Jmp 0#u32] (by scalar_tac)

/-- Exact 12-byte AArch64 machine code emitted for `loopA64Ops`:
`subs x27, x27, #1` (`0xF100077B`), `b.le -4` (`0x54FFFFED`), `b -8` (`0x17FFFFFE`). -/
def loopA64Bytes : List U8 :=
  [0x7B#u8, 0x07#u8, 0x00#u8, 0xF1#u8,
   0xED#u8, 0xFF#u8, 0xFF#u8, 0x54#u8,
   0xFE#u8, 0xFF#u8, 0xFF#u8, 0x17#u8]

/-- Exact 15-byte x86-64 machine code emitted for `loopX86Ops`:
`sub r14, 1` (`49 83 EE 01`), `jle -10` (`0F 8E F6 FF FF FF`), `jmp -15` (`E9 F1 FF FF FF`). -/
def loopX86Bytes : List U8 :=
  [0x49#u8, 0x83#u8, 0xEE#u8, 0x01#u8,
   0x0F#u8, 0x8E#u8, 0xF6#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8,
   0xE9#u8, 0xF1#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8]

set_option maxHeartbeats 0 in
/-- Real Aeneas-extracted `encode.aarch64.emit_ops` evaluated in Lean via `cbv`
on `loopA64Ops`, proving the emitted buffer is literally `loopA64Bytes`. -/
theorem loopA64_emit_eval :
    (do
      let (out, e) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ loopA64Ops 1#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, loopA64Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

set_option maxHeartbeats 0 in
/-- Real Aeneas-extracted `encode.x86_64.emit_ops` evaluated in Lean via `cbv`
on `loopX86Ops`, proving the emitted buffer is literally `loopX86Bytes`. -/
theorem loopX86_emit_eval :
    (do
      let (out, e) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ loopX86Ops 1#u32 0#usize 0#u32
      ok (out.bad, e.buf.val)) = ok (false, loopX86Bytes) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

/-! ## Part 2: 5-family cross-pass real Aeneas-extracted chain -/

open BeamcCore.Opt

/-- 3-block `ssa.SsaFunction` with:
- unreachable dead block `id = 2` (deleted by `opt.rewrite.remove_unreachable`),
- single-predecessor block parameter `1` forwarded from `0` (forwarded by `opt.rewrite.forward_single_pred_params`),
- unconditional jump chain `0 → 1` (merged by `opt.rewrite.merge_blocks`). -/
def multiPassCoreFn : ssa.SsaFunction :=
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
          term := .Jump 1#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)) },
        { id := 2#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

/-- Output of Stage 2 (`opt.rewrite.remove_unreachable`): 2 blocks (dead block 2 deleted),
still carrying single-predecessor block parameter `1` on block 1. -/
def afterRemoveUnreachableFn : ssa.SsaFunction :=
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
          term := .Jump 1#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.from [1#u32] (by scalar_tac)
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

/-- Output of Stage 3 (`opt.rewrite.forward_single_pred_params`): 2 blocks with
block parameter `1` forwarded to `0` and edge argument list cleared. -/
def afterForwardParamsFn : ssa.SsaFunction :=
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
          term := .Jump 1#u32 (alloc.vec.Vec.new _) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac)) } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

/-- Output of Stage 4 (`opt.rewrite.merge_blocks`): block 0's `Jump 1 []` is merged
with block 1's `Return [0]`, leaving block 1 as an empty `Unreachable` shell. -/
def afterMergeBlocksFn : ssa.SsaFunction :=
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
          term := .Return (alloc.vec.Vec.from [0#u32] (by scalar_tac)) },
        { id := 1#u32
          params := alloc.vec.Vec.new _
          instrs := alloc.vec.Vec.new _
          term := .Unreachable } ] (by scalar_tac)
    val_types := alloc.vec.Vec.from [.Term, .Term] (by scalar_tac) }

def mkCoreProg (f : ssa.SsaFunction) : ssa.SsaProgram :=
  { atom_table := alloc.vec.Vec.from ["m", "f", "erlang", "load_nif"] (by scalar_tac)
    functions := alloc.vec.Vec.from [f] (by scalar_tac)
    exports := alloc.vec.Vec.from [(0#u32, 1#u32, 1#u32, 0#u32)] (by scalar_tac)
    literals := alloc.vec.Vec.new _
    on_load := alloc.vec.Vec.new _
    records := alloc.vec.Vec.new _ }

end CbvSetup

section MultiPassEval

open BeamcCore.Opt

set_option maxHeartbeats 40000000
set_option cbv.maxSteps 600000
set_option maxRecDepth 4096

attribute [local cbv_opaque] Result.ok Result.fail Aeneas.Std.bind Aeneas.Std.loop
attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok Aeneas.Std.bind_fail

open Lean Meta in
local cbv_simproc ↓ resolveMultiPassBits (System.Platform.numBits) := fun _ => do
  for decl in ← getLCtx do
    let some (_, lhs, rhs) := decl.type.eq? | continue
    if lhs.isConstOf ``System.Platform.numBits then
      return .step rhs decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits U32.max Usize.max Slice.clone

private def cloneList {T : Type} (c : T → Result T) : List T → Result (List T)
  | [] => ok []
  | a :: xs =>
    Aeneas.Std.bind (cloneList c xs) (fun xs' =>
      Aeneas.Std.bind (c a) (fun a' => ok (a' :: xs')))

private theorem cloneList_eq_mapM_with_length {T : Type} (c : T → Result T) (l : List T) :
    cloneList c l = Aeneas.Std.bind (List.mapM_with_length c l) (fun l' => ok l'.val) := by
  have hpure : ∀ {α : Type} (x : α), (pure x : Result α) = ok x := fun _ => rfl
  induction l with
  | nil => simp [cloneList, List.mapM_with_length, hpure, Aeneas.Std.bind_ok]
  | cons a xs ih =>
    simp only [cloneList, List.mapM_with_length, ih, bind_tc_eq, hpure, Aeneas.Std.bind_assoc,
      Aeneas.Std.bind_ok]

@[local cbv_eval] private theorem mpSliceClone {T : Type} (c : T → Result T) (s : Slice T) :
    Slice.clone c s =
      Aeneas.Std.bind (cloneList c s.val) (fun l' =>
        if h : l'.length ≤ Usize.max then ok (Slice.from l' h) else fail .panic) := by
  unfold Slice.clone List.clone
  rw [bind_tc_eq, cloneList_eq_mapM_with_length, Aeneas.Std.bind_assoc]
  congr 1; funext l'
  have hlen : l'.val.length ≤ Usize.max := by rw [l'.property]; exact s.property
  simp [Aeneas.Std.bind_ok, hlen]
@[local cbv_eval] private theorem mpPureEq {α : Type} (x : α) :
    (pure x : Result α) = ok x := rfl
@[local cbv_eval] private theorem mpBindTcEq {α β : Type} (x : Result α) (f : α → Result β) :
    (x >>= f) = Aeneas.Std.bind x f := rfl
@[local cbv_eval] private theorem mpMonadBindOk {α β : Type} (x : α) (f : α → Result β) :
    (@Bind.bind Result Monad.toBind α β (ok x) f) = f x := Aeneas.Std.bind_ok x f
@[local cbv_eval] private theorem mpUsizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem mpU32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem mpScalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem mpScalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem mpIntMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem mpIntMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]

set_option maxHeartbeats 0 in
theorem multiPass_escape_run :
    opt.escape.apply (mkCoreProg multiPassCoreFn) emptyFacts
      (Slice.from [] (by scalar_tac)) (Slice.from [] (by scalar_tac)) =
    ok (zeroEscapeStats, mkCoreProg multiPassCoreFn) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

set_option maxHeartbeats 0 in
theorem multiPass_remove_unreachable_run :
    opt.rewrite.remove_unreachable multiPassCoreFn = ok afterRemoveUnreachableFn := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

set_option maxHeartbeats 0 in
theorem multiPass_forward_params_run :
    opt.rewrite.forward_single_pred_params afterRemoveUnreachableFn = ok (1#u32, afterForwardParamsFn) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

set_option maxHeartbeats 0 in
theorem multiPass_merge_blocks_run :
    opt.rewrite.merge_blocks afterForwardParamsFn = ok (1#u32, afterMergeBlocksFn) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

set_option maxHeartbeats 0 in
theorem multiPass_canon_cmps_run :
    opt.fold.canon_cmps (mkCoreProg afterMergeBlocksFn) 0#usize emptyFacts =
      ok (0#u32, mkCoreProg afterMergeBlocksFn, emptyFacts) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end MultiPassEval

/-! ## Part 1 (continued): Dual-ISA real `Event.evYield` preemption + diverging infinite trace witnesses -/

/-- Non-vacuous positive reduction cost map for `loopA64Bytes` and `loopX86Bytes`:
charges 1 reduction at loop header `pc = 0`, and no charge at the unconditional
back-edge jump (`pc = 8` on AArch64, `pc = 10` on x86-64). -/
def loopRedsCosts : Nat → Option Nat := fun pc => if pc = 0 then some 1 else none

theorem loopRedsCosts_pos : ∀ pc cost, loopRedsCosts pc = some cost → 1 ≤ cost := by
  intro pc cost h
  by_cases hp : pc = 0
  · simp [loopRedsCosts, hp] at h; omega
  · simp [loopRedsCosts, hp] at h

/-- AArch64 loop step state update (both taken `B.LE -4` and fallthrough `B -8`
return to `pc = 0` with `x 27` decremented by 1 and `nzcv = subFlags (s.x 27) 1`). -/
private def a64LoopStepCpu (s : Sim.A64St) : Sim.A64St :=
  let a := s.x 27
  let b := (1#12 : BitVec 12).setWidth 64
  { s with pc := 0, x := Function.update s.x 27 (a - b), nzcv := Sim.subFlags a b }

private def a64LoopStepTrace (s : Sim.A64St) : Trace :=
  yieldTrace (Sim.condHolds (Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64)) 13)

private def a64LoopInitCpu : Sim.A64St :=
  { pc := 0
    x := Function.update (fun _ => 0#64) 27 1#64
    sp := 0#64
    nzcv := ⟨false, false, false, false⟩ }

private def a64LoopSeq : Nat → Sim.A64St
  | 0 => a64LoopInitCpu
  | n + 1 => a64LoopStepCpu (a64LoopSeq n)

private theorem a64LoopSeq_pc (n : Nat) : (a64LoopSeq n).pc = 0 := by
  cases n <;> rfl

private theorem a64Loop_fetch0 : Sim.fetch32 loopA64Bytes 0 = some 0xF100077B#32 := by decide
private theorem a64Loop_decode0 :
    BeamcProofs.A64.decodeA64 0xF100077B#32 = some (.addSubImm true true false 27 27 1#12) := by decide
private theorem a64Loop_fetch4 : Sim.fetch32 loopA64Bytes 4 = some 0x54FFFFED#32 := by decide
private theorem a64Loop_decode4 :
    BeamcProofs.A64.decodeA64 0x54FFFFED#32 = some (.bcond 13 (-1#19)) := by decide
private theorem a64Loop_fetch8 : Sim.fetch32 loopA64Bytes 8 = some 0x17FFFFFE#32 := by decide
private theorem a64Loop_decode8 :
    BeamcProofs.A64.decodeA64 0x17FFFFFE#32 = some (.branch false (-2#26)) := by decide
private theorem a64Loop_bcond_target : Sim.brTarget 4 (-1#19 : BitVec 19).toInt = some 0 := by decide
private theorem a64Loop_b_target : Sim.brTarget 8 (-2#26 : BitVec 26).toInt = some 0 := by decide

private theorem a64Loop_reduction_taken {s : Sim.A64St} (hpc : s.pc = 0)
    (htaken : Sim.condHolds (Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 = true) :
    Sim.A64Reduction loopA64Bytes s 1 true (a64LoopStepCpu s) := by
  let debited : Sim.A64St :=
    { s with
      pc := s.pc + 4
      x := Function.update s.x 27 (s.x 27 - (1#12 : BitVec 12).setWidth 64)
      nzcv := Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64) }
  refine ⟨1#12, -1#19, 0xF100077B#32, 0x54FFFFED#32, rfl,
    hpc.symm ▸ a64Loop_fetch0, a64Loop_decode0,
    hpc.symm ▸ a64Loop_fetch4, a64Loop_decode4, htaken.symm, ?_⟩
  have hbr := Sim.ExecA64.bcondTaken (s := debited) (cond := 13) (imm19 := -1#19)
    htaken (by simpa [debited, hpc] using a64Loop_bcond_target)
  exact hbr

private theorem a64Loop_reduction_notTaken {s : Sim.A64St} (hpc : s.pc = 0)
    (hnot : Sim.condHolds (Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 = false) :
    ∃ mid,
      Sim.A64Reduction loopA64Bytes s 1 false mid ∧
      mid.pc = 8 ∧
      (a64LTS loopA64Bytes).step mid none (a64LoopStepCpu s) := by
  let debited : Sim.A64St :=
    { s with
      pc := s.pc + 4
      x := Function.update s.x 27 (s.x 27 - (1#12 : BitVec 12).setWidth 64)
      nzcv := Sim.subFlags (s.x 27) ((1#12 : BitVec 12).setWidth 64) }
  have hmidPc : debited.adv.pc = 8 := by simp [debited, Sim.A64St.adv, hpc]
  refine ⟨debited.adv, ?_, hmidPc, ?_⟩
  · refine ⟨1#12, -1#19, 0xF100077B#32, 0x54FFFFED#32, rfl,
      hpc.symm ▸ a64Loop_fetch0, a64Loop_decode0,
      hpc.symm ▸ a64Loop_fetch4, a64Loop_decode4, hnot.symm, ?_⟩
    exact Sim.ExecA64.bcondNot (s := debited) (cond := 13) (imm19 := -1#19) hnot
  · have hbr := Sim.ExecA64.branch (s := debited.adv) (imm26 := -2#26)
      (by simpa [hmidPc] using a64Loop_b_target)
    exact Sim.a64_step (hmidPc.symm ▸ a64Loop_fetch8) a64Loop_decode8
      (by simpa [debited, Sim.A64St.adv, a64LoopStepCpu] using hbr)

private theorem a64Loop_init_taken :
    Sim.condHolds (Sim.subFlags (a64LoopInitCpu.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 = true := by
  decide

private theorem loopA64Ops_frag : ∀ (i : Nat) (op : mach.MachOp), loopA64Ops.val[i]? = some op → Sim.FragA64 op := by
  intro i op h
  rcases i with _ | _ | _ | _ | i
  · cases h; trivial
  · cases h; simp [Sim.FragA64, Sim.A64Reg]
  · cases h; simp [Sim.FragA64, Sim.MachIntCond]; intro _ _; rfl
  · cases h; trivial
  · exfalso; simp [loopA64Ops, Slice.from_val] at h

private theorem loopA64Ops_labels : Sim.LocalLabels loopA64Ops.val 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i l h
    rcases i with _ | _ | _ | _ | i
    · cases h; decide
    · cases h
    · cases h
    · cases h
    · cases h
  · intro i j l hi hj
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;> simp_all [loopA64Ops, Sim.LabelAt]
  · intro i cc l h
    rcases i with _ | _ | _ | _ | i
    · cases cc <;> cases h
    · cases cc <;> cases h
    · cases cc <;> cases h; exact ⟨0, rfl⟩
    · cases cc <;> cases h; exact ⟨0, rfl⟩
    · cases h

private theorem loopX86Ops_frag : ∀ (i : Nat) (op : mach.MachOp), loopX86Ops.val[i]? = some op → Sim.FragX86 op := by
  intro i op h
  rcases i with _ | _ | _ | _ | i
  · cases h; trivial
  · cases h; simp [Sim.FragX86]
  · cases h; simp [Sim.FragX86, Sim.MachIntCond]; intro _ _; rfl
  · cases h; trivial
  · exfalso; simp [loopX86Ops, Slice.from_val] at h

private theorem loopX86Ops_labels : Sim.LocalLabels loopX86Ops.val 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i l h
    rcases i with _ | _ | _ | _ | i
    · cases h; decide
    · cases h
    · cases h
    · cases h
    · cases h
  · intro i j l hi hj
    rcases i with _ | _ | _ | _ | i <;> rcases j with _ | _ | _ | _ | j <;> simp_all [loopX86Ops, Sim.LabelAt]
  · intro i cc l h
    rcases i with _ | _ | _ | _ | i
    · cases cc <;> cases h
    · cases cc <;> cases h
    · cases cc <;> cases h; exact ⟨0, rfl⟩
    · cases cc <;> cases h; exact ⟨0, rfl⟩
    · cases h

private def loopCall : ExportedCall :=
  { modAtom := 0, funAtom := 1, args := [.int 0] }

private def loopLayout : Sim.SsaToMach.FullTrace.Placement where
  place _ n := .gpr n
  slot _ l := match l with | .gpr n => some n | _ => none
  recover _ _ := rfl

private def loopA64Abi (World : Type) : EventABI Sim.A64St World where
  definingModule := fun _ => 0
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  returnAt := fun _ _ => False
  exitAt := fun _ _ => False
  otherEvent := fun _ _ _ _ _ => False

private def loopX86Abi (World : Type) : EventABI Sim.X86St World where
  definingModule := fun _ => 0
  bifAt := fun _ => none
  resumeBif := fun _ _ _ => False
  gcAt := fun _ _ _ => False
  returnAt := fun _ _ => False
  exitAt := fun _ _ => False
  otherEvent := fun _ _ _ _ _ => False

private theorem loopTargetSsa_entry :
    loopCall.entry (optimizePrograms [] loopTargetSsa) = some ⟨0, 0⟩ := rfl

private theorem loopTargetSsa_linked :
    (optimizePrograms [] loopTargetSsa).RuntimeLinked identityRuntime :=
  Or.inr ⟨rfl, rfl⟩

private theorem loopTargetSsa_valid :
    loopCall.ValidFor (optimizePrograms [] loopTargetSsa) := by
  intro v hv
  simp only [loopCall, List.mem_singleton] at hv
  subst hv
  exact .int 0

private theorem loopTargetSsa_fullTrace_step (st : State Unit)
    (hm : st.currentModule = 0) (hpc : st.frame.point.pc = 0)
    (hreg0 : ∃ v, st.frame.regs 0 = some v) :
    Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] loopTargetSsa) loopLayout st =
      .next (st.charge identityRuntime 1).1 ((st.charge identityRuntime 1).2.atPc 0) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  have h := loopTargetSsa_step0 identityRuntime st hm hpc hreg0
  rcases hch : st.charge identityRuntime 1 with ⟨tr, next⟩
  simpa [optimizePrograms, hch] using h

private theorem eraseYields_charge {World : Type} (runtime : Runtime World) (st : State World) :
    eraseYields (st.charge runtime 1).1 = [] := by
  unfold State.charge
  rcases h : charge runtime.sliceReds st.process.reds 1 with ⟨tr, reds⟩
  unfold charge at h
  split at h <;> cases h <;> rfl

/-- Complete dual-ISA Part 1 witness (AArch64): decodes real 104-byte `.beam`
bytes `loopBeamBytes` via `beam.decode_module` (zero decode hypotheses!),
runs `loopPipeline`, emits real 12-byte AArch64 reduction-checking loop code
`loopA64Bytes` via `encode.aarch64.emit_ops`, and proves for ANY `process`:
1. Genuine `Event.evYield` observed on the emitted bytes via `SelectedTrace`
   AND via a 1-step `EventReductionRun` (`A64Reduction` with `taken = true`);
2. Non-trivial diverging infinite native execution `(nativeStates, nativeEvents)`
   with `nativeEvents 0 = [.evYield]` refining a `byteInfinite` source trace
   with exact `VisiblePrefix` equivalence;
3. Active AArch64 `x27` soft-realtime preemption step bound under `loopRedsCosts`. -/
theorem example_yield_infinite_loop_to_a64 (process : Process Unit) :
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) (loopA64Abi Unit) identityRuntime
          (a64RedsBackend e.buf.val) loopRedsCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] loopTargetSsa) loopLayout))
        (native : EventState Sim.A64St Unit)
        (nativeStates : Nat → EventState Sim.A64St Unit)
        (nativeEvents : Nat → Trace),
      encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ loopA64Ops 1#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = loopA64Bytes ∧
      Mach.ForwardSim (Sim.machLTS loopA64Ops.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage loopBeamBytes original ∧
      loopCall.entry (compile original) = some sourceEntry ∧
      nativeStates 0 = native ∧
      nativeEvents 0 = [Event.evYield] ∧
      (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) ∧
      SelectedTrace selected.group selected.stops native [Event.evYield] ∧
      EventReductionRun (a64RedsBackend e.buf.val) loopRedsCosts 1 native.cpu [Event.evYield] (nativeStates 1).cpu ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage loopBeamBytes identityRuntime (State.initial sourceEntry process loopCall.args)) ∧
      (∃ sourceStates sourceEvents,
        byteInfinite identityLinkage loopBeamBytes identityRuntime
          (State.initial sourceEntry process loopCall.args) sourceStates sourceEvents ∧
        ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (∀ R, Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine loopRedsCosts) R →
        ∀ n before trace after, EventReductionRun (a64RedsBackend e.buf.val) loopRedsCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  obtain ⟨out, e, addr, pending, he, hb, _, _, _, hsim⟩ :=
    Sim.a64_emit_ops_sim ⟨alloc.vec.Vec.new _⟩ loopA64Ops 1#u32 0#usize 0#u32
      loopA64Ops_frag loopA64Ops_labels (by simp [loopA64Ops]; scalar_tac) (by decide)
  have heBuf : e.buf.val = loopA64Bytes := by
    have h := loopA64_emit_eval
    rw [he, Aeneas.Std.bind_ok] at h
    exact (by simpa using h : out.bad = false ∧ e.buf.val = loopA64Bytes).2
  let sel : TraceSelection (a64LTS e.buf.val) (loopA64Abi Unit) identityRuntime
      (a64RedsBackend e.buf.val) loopRedsCosts
      (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] loopTargetSsa) loopLayout) :=
    { represents := fun src s =>
        src.currentModule = 0 ∧ src.frame.point.pc = 0 ∧
          (∃ v, src.frame.regs 0 = some v) ∧ s.cpu.pc = 0
      group := fun s tr t =>
        s.cpu.pc = 0 ∧ t.cpu = a64LoopStepCpu s.cpu ∧ t.world = s.world ∧
          tr = a64LoopStepTrace s.cpu
      stops := fun _ _ _ => False
      groupPath := fun s tr t ⟨hpc, ht, hw, htr⟩ => by
        rcases s with ⟨scpu, sw⟩
        rcases t with ⟨tcpu, tw⟩
        dsimp at hpc ht hw
        rw [htr, ht, hw]
        unfold a64LoopStepTrace
        cases hcond : Sim.condHolds (Sim.subFlags (scpu.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 with
        | true =>
          have hred := a64Loop_reduction_taken hpc hcond
          rw [← heBuf] at hred
          have hedge : EventEdge (a64LTS e.buf.val) (loopA64Abi Unit) identityRuntime
              (a64RedsBackend e.buf.val) loopRedsCosts
              ⟨scpu, sw⟩ (yieldTrace true) ⟨a64LoopStepCpu scpu, sw⟩ :=
            EventEdge.reduction (by simp [a64RedsBackend, loopRedsCosts, hpc]) hred
          simpa using EventPath.step hedge (EventPath.refl _)
        | false =>
          obtain ⟨mid, hred, hmidPc, hstep⟩ := a64Loop_reduction_notTaken hpc hcond
          rw [← heBuf] at hred hstep
          have he1 : EventEdge (a64LTS e.buf.val) (loopA64Abi Unit) identityRuntime
              (a64RedsBackend e.buf.val) loopRedsCosts
              ⟨scpu, sw⟩ (yieldTrace false) ⟨mid, sw⟩ :=
            EventEdge.reduction (by simp [a64RedsBackend, loopRedsCosts, hpc]) hred
          have he2 : EventEdge (a64LTS e.buf.val) (loopA64Abi Unit) identityRuntime
              (a64RedsBackend e.buf.val) loopRedsCosts
              ⟨mid, sw⟩ [] ⟨a64LoopStepCpu scpu, sw⟩ :=
            EventEdge.instruction (by simp [a64RedsBackend, loopRedsCosts, hmidPc]) hstep
          simpa [yieldTrace] using EventPath.step he1 (EventPath.step he2 (EventPath.refl _))
      stopPath := fun _ _ _ h => h.elim
      step := fun src s tr t ⟨hm, hpcSrc, hreg0, _⟩ ⟨_, ht, _, htr⟩ => by
        refine ⟨(src.charge identityRuntime 1).2.atPc 0, (src.charge identityRuntime 1).1,
          loopTargetSsa_fullTrace_step src hm hpcSrc hreg0, ?_, ?_⟩
        · refine ⟨by simp [State.atPc, State.charge]; exact hm, rfl,
            by simpa [State.atPc, State.charge] using hreg0, ?_⟩
          rw [ht]; rfl
        · rw [htr]
          have h1 : eraseYields (a64LoopStepTrace s.cpu) = [] := by
            unfold a64LoopStepTrace
            cases Sim.condHolds (Sim.subFlags (s.cpu.x 27) ((1#12 : BitVec 12).setWidth 64)) 13 <;> rfl
          exact h1.trans (eraseYields_charge identityRuntime src).symm
      finish := fun _ _ _ _ _ h => h.elim }
  obtain ⟨original, sourceEntry, hbyteProg, hsrcEntry, hfin, hinf, _, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_native loopPipeline [] identityLinkage loopBeamBytes identityRuntime
      trivial loopBeamModule loopBeamBytes_decode ⟨loopFullBeam, loopBeamModule_representable⟩
      (loopBeamBytes_decodeToFullSsa loopBeamBytes_decode) sel loopCall process
      loopTargetSsa_linked loopTargetSsa_valid loopTargetSsa_entry
      (native := ⟨a64LoopInitCpu, process.world⟩) ⟨rfl, rfl, ⟨.int 0, rfl⟩, rfl⟩
  let nativeStates : Nat → EventState Sim.A64St Unit := fun n => ⟨a64LoopSeq n, process.world⟩
  let nativeEvents : Nat → Trace := fun n => a64LoopStepTrace (a64LoopSeq n)
  have hstepAll : ∀ n, sel.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1)) := by
    intro n
    exact ⟨a64LoopSeq_pc n, rfl, rfl, rfl⟩
  have hev0 : nativeEvents 0 = [Event.evYield] := by
    show yieldTrace (Sim.condHolds (Sim.subFlags (a64LoopInitCpu.x 27) ((1#12 : BitVec 12).setWidth 64)) 13) = [Event.evYield]
    rw [a64Loop_init_taken]; rfl
  have hselYield : SelectedTrace sel.group sel.stops ⟨a64LoopInitCpu, process.world⟩ [Event.evYield] := by
    have h0 : sel.group ⟨a64LoopInitCpu, process.world⟩ [Event.evYield] (nativeStates 1) := by
      rw [← hev0]; exact hstepAll 0
    have hstep := SelectedTrace.step (stops := sel.stops) h0 (SelectedTrace.empty _)
    simpa using hstep
  have hrunYield : EventReductionRun (a64RedsBackend e.buf.val) loopRedsCosts 1
      a64LoopInitCpu [Event.evYield] (nativeStates 1).cpu := by
    have hred := a64Loop_reduction_taken (s := a64LoopInitCpu) rfl a64Loop_init_taken
    rw [← heBuf] at hred
    have hrstep : Sim.RedsStep (a64RedsBackend e.buf.val) loopRedsCosts
        a64LoopInitCpu (Sim.redsEvent true) (a64LoopStepCpu a64LoopInitCpu) :=
      Sim.RedsStep.check (by simp [a64RedsBackend, loopRedsCosts, a64LoopInitCpu]) hred
    simpa [yieldTrace, nativeStates, a64LoopSeq] using
      EventReductionRun.cons hrstep (EventReductionRun.nil _)
  exact ⟨out, e, addr, pending, original, sourceEntry, sel, ⟨a64LoopInitCpu, process.world⟩,
    nativeStates, nativeEvents, he, hb, heBuf, hsim, hbyteProg, hsrcEntry,
    rfl, hev0, hstepAll, hselYield, hrunYield, hfin,
    hinf nativeStates nativeEvents rfl hstepAll,
    fun R hcert n before trace after run noYield =>
      hbound R loopRedsCosts_pos hcert n before trace after run noYield⟩

/-! ### x86-64 real `Event.evYield` preemption + diverging infinite trace witness -/

private def x86LoopStepCpu (s : Sim.X86St) : Sim.X86St :=
  { (s.alu .Sub 14 (BitVec.ofNat 64 1)) with pc := 0 }

private def x86LoopStepTrace (s : Sim.X86St) : Trace :=
  yieldTrace ((Sim.x86CondHolds (Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1)) 14).getD false)

private def x86LoopInitCpu : Sim.X86St :=
  { pc := 0
    r := Function.update (fun _ => 0#64) 14 1#64
    flags := Sim.x86SubFlags 0#64 0#64 }

private def x86LoopSeq : Nat → Sim.X86St
  | 0 => x86LoopInitCpu
  | n + 1 => x86LoopStepCpu (x86LoopSeq n)

private theorem x86LoopSeq_pc (n : Nat) : (x86LoopSeq n).pc = 0 := by
  cases n <;> rfl

private def x86LoopFirst : List U8 := [0x49#u8, 0x83#u8, 0xEE#u8, 0x01#u8]
private def x86LoopSecond : List U8 := [0x0F#u8, 0x8E#u8, 0xF6#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8]
private def x86LoopThird : List U8 := [0xE9#u8, 0xF1#u8, 0xFF#u8, 0xFF#u8, 0xFF#u8]

private theorem x86Loop_bytes0 : Sim.X86BytesAt loopX86Bytes 0 x86LoopFirst :=
  ⟨[], x86LoopSecond ++ x86LoopThird, rfl, rfl⟩

private theorem x86Loop_bytes4 : Sim.X86BytesAt loopX86Bytes 4 x86LoopSecond :=
  ⟨x86LoopFirst, x86LoopThird, rfl, rfl⟩

private theorem x86Loop_bytes10 : Sim.X86BytesAt loopX86Bytes 10 x86LoopThird :=
  ⟨x86LoopFirst ++ x86LoopSecond, [], rfl, rfl⟩

private theorem x86Loop_decode0 :
    BeamcProofs.X86.decodeX86 (x86LoopFirst.map (·.bv)) =
      some ⟨0, true, [0x83#8], 5, some (.reg 14), [0x01#8]⟩ := by decide
private theorem x86Loop_decode4 :
    BeamcProofs.X86.decodeX86 (x86LoopSecond.map (·.bv)) =
      some ⟨0, false, [0x0F#8, 0x8E#8], 0, none, [0xF6#8, 0xFF#8, 0xFF#8, 0xFF#8]⟩ := by decide
private theorem x86Loop_decode10 :
    BeamcProofs.X86.decodeX86 (x86LoopThird.map (·.bv)) =
      some ⟨0, false, [0xE9#8], 0, none, [0xF1#8, 0xFF#8, 0xFF#8, 0xFF#8]⟩ := by decide
private theorem x86Loop_imm : Sim.x86Imm 0x83#8 [0x01#8] = some (BitVec.ofNat 64 1) := by decide
private theorem x86Loop_jle_target :
    Sim.x86Target 4 6 (BeamcProofs.X86.le32val 0xF6#8 0xFF#8 0xFF#8 0xFF#8) = some 0 := by decide
private theorem x86Loop_jmp_target :
    Sim.x86Target 10 5 (BeamcProofs.X86.le32val 0xF1#8 0xFF#8 0xFF#8 0xFF#8) = some 0 := by decide

private theorem x86Loop_cond_isSome (s : Sim.X86St) :
    ∃ b, Sim.x86CondHolds (Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1)) 14 = some b := by
  exact ⟨_, rfl⟩

private theorem x86Loop_init_taken :
    Sim.x86CondHolds (Sim.x86SubFlags (x86LoopInitCpu.r 14) (BitVec.ofNat 64 1)) 14 = some true := by
  decide

private theorem x86Loop_reduction_taken {s : Sim.X86St} (hpc : s.pc = 0)
    (htaken : Sim.x86CondHolds (Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1)) 14 = some true) :
    Sim.X86Reduction loopX86Bytes s 1 true (x86LoopStepCpu s) := by
  have hpc4 : ((s.alu .Sub 14 (BitVec.ofNat 64 1)).adv 4).pc = 4 := by
    simp [Sim.X86St.alu, Sim.X86St.write, Sim.X86St.adv, hpc]
  have hfl : ((s.alu .Sub 14 (BitVec.ofNat 64 1)).adv 4).flags = Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1) := rfl
  refine ⟨x86LoopFirst, x86LoopSecond, 0x83#8, [0x01#8], 0xF6#8, 0xFF#8, 0xFF#8, 0xFF#8,
    by omega, x86Loop_imm, hpc.symm ▸ x86Loop_bytes0, x86Loop_decode0,
    by simpa [hpc, x86LoopFirst] using x86Loop_bytes4, x86Loop_decode4, ?_, ?_⟩
  · exact htaken
  · have hbr := Sim.ExecX86.jccTaken (n := 6) (s := (s.alu .Sub 14 (BitVec.ofNat 64 1)).adv 4)
      (cc := 14#8) (a := 0xF6#8) (b := 0xFF#8) (c := 0xFF#8) (d := 0xFF#8)
      (by decide) (hfl.symm ▸ htaken)
      (hpc4.symm ▸ x86Loop_jle_target)
    exact hbr

private theorem x86Loop_reduction_notTaken {s : Sim.X86St} (hpc : s.pc = 0)
    (hnot : Sim.x86CondHolds (Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1)) 14 = some false) :
    ∃ mid,
      Sim.X86Reduction loopX86Bytes s 1 false mid ∧
      mid.pc = 10 ∧
      (x86LTS loopX86Bytes).step mid none (x86LoopStepCpu s) := by
  let debited := (s.alu .Sub 14 (BitVec.ofNat 64 1)).adv 4
  have hpc10 : (debited.adv 6).pc = 10 := by
    simp [debited, Sim.X86St.alu, Sim.X86St.write, Sim.X86St.adv, hpc]
  have hfl : debited.flags = Sim.x86SubFlags (s.r 14) (BitVec.ofNat 64 1) := rfl
  refine ⟨debited.adv 6, ?_, hpc10, ?_⟩
  · refine ⟨x86LoopFirst, x86LoopSecond, 0x83#8, [0x01#8], 0xF6#8, 0xFF#8, 0xFF#8, 0xFF#8,
      by omega, x86Loop_imm, hpc.symm ▸ x86Loop_bytes0, x86Loop_decode0,
      by simpa [hpc, x86LoopFirst] using x86Loop_bytes4, x86Loop_decode4, ?_, ?_⟩
    · exact hnot
    · exact Sim.ExecX86.jccNot (n := 6) (s := debited) (cc := 14#8)
        (a := 0xF6#8) (b := 0xFF#8) (c := 0xFF#8) (d := 0xFF#8)
        (by decide) (hfl.symm ▸ hnot)
  · have hbr := Sim.ExecX86.jmp (n := 5) (s := debited.adv 6)
      (a := 0xF1#8) (b := 0xFF#8) (c := 0xFF#8) (d := 0xFF#8)
      (hpc10.symm ▸ x86Loop_jmp_target)
    have hbr' : Sim.ExecX86 x86LoopThird.length (debited.adv 6)
        ⟨0, false, [0xE9#8], 0, none, [0xF1#8, 0xFF#8, 0xFF#8, 0xFF#8]⟩ (x86LoopStepCpu s) := by
      simpa [x86LoopThird, debited, Sim.X86St.adv, x86LoopStepCpu] using hbr
    exact Sim.x86_step (hpc10.symm ▸ x86Loop_bytes10) x86Loop_decode10 hbr'

/-- Complete dual-ISA Part 1 witness (x86-64): decodes real 104-byte `.beam`
bytes `loopBeamBytes` via `beam.decode_module` (zero decode hypotheses!),
runs `loopPipeline`, emits real 15-byte x86-64 reduction-checking loop code
`loopX86Bytes` via `encode.x86_64.emit_ops`, and proves for ANY `process`:
1. Genuine `Event.evYield` observed on the emitted bytes via `SelectedTrace`
   AND via a 1-step `EventReductionRun` (`X86Reduction` with `taken = true`);
2. Non-trivial diverging infinite native execution `(nativeStates, nativeEvents)`
   with `nativeEvents 0 = [.evYield]` refining a `byteInfinite` source trace
   with exact `VisiblePrefix` equivalence;
3. Active x86-64 `r14` soft-realtime preemption step bound under `loopRedsCosts`. -/
theorem example_yield_infinite_loop_to_x86 (process : Process Unit) :
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) (loopX86Abi Unit) identityRuntime
          (x86RedsBackend e.buf.val) loopRedsCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] loopTargetSsa) loopLayout))
        (native : EventState Sim.X86St Unit)
        (nativeStates : Nat → EventState Sim.X86St Unit)
        (nativeEvents : Nat → Trace),
      encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ loopX86Ops 1#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      e.buf.val = loopX86Bytes ∧
      Mach.ForwardSim (Sim.machLTS loopX86Ops.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage loopBeamBytes original ∧
      loopCall.entry (compile original) = some sourceEntry ∧
      nativeStates 0 = native ∧
      nativeEvents 0 = [Event.evYield] ∧
      (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) ∧
      SelectedTrace selected.group selected.stops native [Event.evYield] ∧
      EventReductionRun (x86RedsBackend e.buf.val) loopRedsCosts 1 native.cpu [Event.evYield] (nativeStates 1).cpu ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage loopBeamBytes identityRuntime (State.initial sourceEntry process loopCall.args)) ∧
      (∃ sourceStates sourceEvents,
        byteInfinite identityLinkage loopBeamBytes identityRuntime
          (State.initial sourceEntry process loopCall.args) sourceStates sourceEvents ∧
        ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (∀ R, Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine loopRedsCosts) R →
        ∀ n before trace after, EventReductionRun (x86RedsBackend e.buf.val) loopRedsCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  obtain ⟨out, e, addr, he, hb, _, hsim⟩ :=
    Sim.x86_emit_ops_sim ⟨alloc.vec.Vec.new _⟩ loopX86Ops 1#u32 0#usize 0#u32
      loopX86Ops_frag loopX86Ops_labels (by simp [loopX86Ops]; scalar_tac) (by decide)
  have heBuf : e.buf.val = loopX86Bytes := by
    have h := loopX86_emit_eval
    rw [he, Aeneas.Std.bind_ok] at h
    exact (by simpa using h : out.bad = false ∧ e.buf.val = loopX86Bytes).2
  let sel : TraceSelection (x86LTS e.buf.val) (loopX86Abi Unit) identityRuntime
      (x86RedsBackend e.buf.val) loopRedsCosts
      (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] loopTargetSsa) loopLayout) :=
    { represents := fun src s =>
        src.currentModule = 0 ∧ src.frame.point.pc = 0 ∧
          (∃ v, src.frame.regs 0 = some v) ∧ s.cpu.pc = 0
      group := fun s tr t =>
        s.cpu.pc = 0 ∧ t.cpu = x86LoopStepCpu s.cpu ∧ t.world = s.world ∧
          tr = x86LoopStepTrace s.cpu
      stops := fun _ _ _ => False
      groupPath := fun s tr t ⟨hpc, ht, hw, htr⟩ => by
        rcases s with ⟨scpu, sw⟩
        rcases t with ⟨tcpu, tw⟩
        dsimp at hpc ht hw
        rw [htr, ht, hw]
        obtain ⟨b, hb⟩ := x86Loop_cond_isSome scpu
        have htrB : x86LoopStepTrace scpu = yieldTrace b := by
          unfold x86LoopStepTrace
          rw [hb]
          rfl
        rw [htrB]
        cases b with
        | true =>
          have hred := x86Loop_reduction_taken hpc hb
          rw [← heBuf] at hred
          have hedge : EventEdge (x86LTS e.buf.val) (loopX86Abi Unit) identityRuntime
              (x86RedsBackend e.buf.val) loopRedsCosts
              ⟨scpu, sw⟩ (yieldTrace true) ⟨x86LoopStepCpu scpu, sw⟩ :=
            EventEdge.reduction (by simp [x86RedsBackend, loopRedsCosts, hpc]) hred
          simpa using EventPath.step hedge (EventPath.refl _)
        | false =>
          obtain ⟨mid, hred, hmidPc, hstep⟩ := x86Loop_reduction_notTaken hpc hb
          rw [← heBuf] at hred hstep
          have he1 : EventEdge (x86LTS e.buf.val) (loopX86Abi Unit) identityRuntime
              (x86RedsBackend e.buf.val) loopRedsCosts
              ⟨scpu, sw⟩ (yieldTrace false) ⟨mid, sw⟩ :=
            EventEdge.reduction (by simp [x86RedsBackend, loopRedsCosts, hpc]) hred
          have he2 : EventEdge (x86LTS e.buf.val) (loopX86Abi Unit) identityRuntime
              (x86RedsBackend e.buf.val) loopRedsCosts
              ⟨mid, sw⟩ [] ⟨x86LoopStepCpu scpu, sw⟩ :=
            EventEdge.instruction (by simp [x86RedsBackend, loopRedsCosts, hmidPc]) hstep
          simpa [yieldTrace] using EventPath.step he1 (EventPath.step he2 (EventPath.refl _))
      stopPath := fun _ _ _ h => h.elim
      step := fun src s tr t ⟨hm, hpcSrc, hreg0, _⟩ ⟨_, ht, _, htr⟩ => by
        refine ⟨(src.charge identityRuntime 1).2.atPc 0, (src.charge identityRuntime 1).1,
          loopTargetSsa_fullTrace_step src hm hpcSrc hreg0, ?_, ?_⟩
        · refine ⟨by simp [State.atPc, State.charge]; exact hm, rfl,
            by simpa [State.atPc, State.charge] using hreg0, ?_⟩
          rw [ht]; rfl
        · rw [htr]
          have h1 : eraseYields (x86LoopStepTrace s.cpu) = [] := by
            unfold x86LoopStepTrace
            cases (Sim.x86CondHolds (Sim.x86SubFlags (s.cpu.r 14) (BitVec.ofNat 64 1)) 14).getD false <;> rfl
          exact h1.trans (eraseYields_charge identityRuntime src).symm
      finish := fun _ _ _ _ _ h => h.elim }
  obtain ⟨original, sourceEntry, hbyteProg, hsrcEntry, hfin, hinf, _, hbound⟩ :=
    beam_bytes_after_production_pipeline_to_native loopPipeline [] identityLinkage loopBeamBytes identityRuntime
      trivial loopBeamModule loopBeamBytes_decode ⟨loopFullBeam, loopBeamModule_representable⟩
      (loopBeamBytes_decodeToFullSsa loopBeamBytes_decode) sel loopCall process
      loopTargetSsa_linked loopTargetSsa_valid loopTargetSsa_entry
      (native := ⟨x86LoopInitCpu, process.world⟩) ⟨rfl, rfl, ⟨.int 0, rfl⟩, rfl⟩
  let nativeStates : Nat → EventState Sim.X86St Unit := fun n => ⟨x86LoopSeq n, process.world⟩
  let nativeEvents : Nat → Trace := fun n => x86LoopStepTrace (x86LoopSeq n)
  have hstepAll : ∀ n, sel.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1)) := by
    intro n
    exact ⟨x86LoopSeq_pc n, rfl, rfl, rfl⟩
  have hev0 : nativeEvents 0 = [Event.evYield] := by
    show yieldTrace ((Sim.x86CondHolds (Sim.x86SubFlags (x86LoopInitCpu.r 14) (BitVec.ofNat 64 1)) 14).getD false) = [Event.evYield]
    rw [x86Loop_init_taken]; rfl
  have hselYield : SelectedTrace sel.group sel.stops ⟨x86LoopInitCpu, process.world⟩ [Event.evYield] := by
    have h0 : sel.group ⟨x86LoopInitCpu, process.world⟩ [Event.evYield] (nativeStates 1) := by
      rw [← hev0]; exact hstepAll 0
    have hstep := SelectedTrace.step (stops := sel.stops) h0 (SelectedTrace.empty _)
    simpa using hstep
  have hrunYield : EventReductionRun (x86RedsBackend e.buf.val) loopRedsCosts 1
      x86LoopInitCpu [Event.evYield] (nativeStates 1).cpu := by
    have hred := x86Loop_reduction_taken (s := x86LoopInitCpu) rfl x86Loop_init_taken
    rw [← heBuf] at hred
    have hrstep : Sim.RedsStep (x86RedsBackend e.buf.val) loopRedsCosts
        x86LoopInitCpu (Sim.redsEvent true) (x86LoopStepCpu x86LoopInitCpu) :=
      Sim.RedsStep.check (by simp [x86RedsBackend, loopRedsCosts, x86LoopInitCpu]) hred
    simpa [yieldTrace, nativeStates, x86LoopSeq] using
      EventReductionRun.cons hrstep (EventReductionRun.nil _)
  exact ⟨out, e, addr, original, sourceEntry, sel, ⟨x86LoopInitCpu, process.world⟩,
    nativeStates, nativeEvents, he, hb, heBuf, hsim, hbyteProg, hsrcEntry,
    rfl, hev0, hstepAll, hselYield, hrunYield, hfin,
    hinf nativeStates nativeEvents rfl hstepAll,
    fun R hcert n before trace after run noYield =>
      hbound R loopRedsCosts_pos hcert n before trace after run noYield⟩

/-! ## Part 2 (continued): 5-family cross-pass real extracted chain dual-ISA witnesses -/

/-- Strict non-identity proof for Stage 2 (`opt.rewrite.remove_unreachable`: 3 blocks → 2 blocks). -/
theorem multiPassCoreFn_ne_afterRemoveUnreachable :
    multiPassCoreFn ≠ afterRemoveUnreachableFn := by
  intro h
  have hlen : multiPassCoreFn.blocks.val.length = afterRemoveUnreachableFn.blocks.val.length :=
    congrArg (fun f => f.blocks.val.length) h
  change 3 = 2 at hlen
  omega

/-- Strict non-identity proof for Stage 3 (`opt.rewrite.forward_single_pred_params`:
forwards block parameter `1 → 0` and clears edge arguments). -/
theorem afterRemoveUnreachable_ne_afterForwardParams :
    afterRemoveUnreachableFn ≠ afterForwardParamsFn := by
  intro h
  have hb1 : (afterRemoveUnreachableFn.blocks.val[1]?).map (fun b => b.params.val.length) =
      (afterForwardParamsFn.blocks.val[1]?).map (fun b => b.params.val.length) :=
    congrArg (fun f => (f.blocks.val[1]?).map (fun b => b.params.val.length)) h
  change some 1 = some 0 at hb1
  cases hb1

/-- Strict non-identity proof for Stage 4 (`opt.rewrite.merge_blocks`: merges block 1's
`Return [0]` into block 0 and replaces block 1's terminator with `Unreachable`). -/
theorem afterForwardParams_ne_afterMergeBlocks :
    afterForwardParamsFn ≠ afterMergeBlocksFn := by
  intro h
  have ht0 : (afterForwardParamsFn.blocks.val[0]?).map (fun b => b.term) =
      (afterMergeBlocksFn.blocks.val[0]?).map (fun b => b.term) :=
    congrArg (fun f => (f.blocks.val[0]?).map (fun b => b.term)) h
  change some (BeamcCore.Opt.ssa.SsaTerm.Jump 1#u32 _) = some (BeamcCore.Opt.ssa.SsaTerm.Return _) at ht0
  cases ht0

/-- `FullBeam.Program` projected from `concreteIdentityBeamModule` (`identityBeamBytes`). -/
def concreteIdentityFullBeam : FullBeam.Program :=
  (projectModule identityLinkage concreteIdentityBeamModule []).get (by rfl)

theorem concreteIdentityBeamModule_representable :
    DecodedModuleRefines identityLinkage concreteIdentityBeamModule concreteIdentityFullBeam := by
  unfold DecodedModuleRefines moduleToFullBeam literalValues
  have hproj : projectModule identityLinkage concreteIdentityBeamModule [] =
      some concreteIdentityFullBeam := rfl
  change (ok ([] : List (Option FullVal)) >>= fun literals =>
    ok (projectModule identityLinkage concreteIdentityBeamModule literals)) =
      ok (some concreteIdentityFullBeam)
  simp only [bind_tc_eq, Aeneas.Std.bind_ok, hproj]

def concreteIdentityFullSsa : FullSsa.Program :=
  compile concreteIdentityFullBeam

theorem identityBeamBytes_decodeToFullSsa_concrete :
    decodeToFullSsa identityLinkage identityBeamBytes = ok (.Ok (some concreteIdentityFullSsa)) := by
  have hmod : moduleToFullBeam identityLinkage concreteIdentityBeamModule =
      ok (some concreteIdentityFullBeam) := concreteIdentityBeamModule_representable
  unfold decodeToFullSsa decodeToFullBeam
  simp only [identityBeamBytes_decode, hmod, Aeneas.Std.bind_ok]
  rfl

/-- Lowerings of all 4 IR snapshots along the 5-family chain via `CoreToFullSsa.program`. -/
def multiPassFullSsa : FullSsa.Program :=
  (Opt.Extracted.CoreToFullSsa.program (mkCoreProg multiPassCoreFn) (fun _ _ _ => .undefined)).get (by rfl)
theorem multiPassCoreSsa_lower :
    Opt.Extracted.CoreToFullSsa.program (mkCoreProg multiPassCoreFn) (fun _ _ _ => .undefined) =
      some multiPassFullSsa := (Option.some_get _).symm

def afterRemoveUnreachableFullSsa : FullSsa.Program :=
  (Opt.Extracted.CoreToFullSsa.program (mkCoreProg afterRemoveUnreachableFn) (fun _ _ _ => .undefined)).get (by rfl)
theorem afterRemoveUnreachable_lower :
    Opt.Extracted.CoreToFullSsa.program (mkCoreProg afterRemoveUnreachableFn) (fun _ _ _ => .undefined) =
      some afterRemoveUnreachableFullSsa := (Option.some_get _).symm

def afterForwardParamsFullSsa : FullSsa.Program :=
  (Opt.Extracted.CoreToFullSsa.program (mkCoreProg afterForwardParamsFn) (fun _ _ _ => .undefined)).get (by rfl)
theorem afterForwardParams_lower :
    Opt.Extracted.CoreToFullSsa.program (mkCoreProg afterForwardParamsFn) (fun _ _ _ => .undefined) =
      some afterForwardParamsFullSsa := (Option.some_get _).symm

def afterMergeBlocksFullSsa : FullSsa.Program :=
  (Opt.Extracted.CoreToFullSsa.program (mkCoreProg afterMergeBlocksFn) (fun _ _ _ => .undefined)).get (by rfl)
theorem afterMergeBlocks_lower :
    Opt.Extracted.CoreToFullSsa.program (mkCoreProg afterMergeBlocksFn) (fun _ _ _ => .undefined) =
      some afterMergeBlocksFullSsa := (Option.some_get _).symm

private theorem concreteIdentityFullSsa_exports_eq :
    concreteIdentityFullSsa.exports = fun m n a =>
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 2 else .undefined := by
  funext m n a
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

private theorem concreteIdentityFullSsa_funs_eq :
    concreteIdentityFullSsa.funs = fun _ _ => none := by
  funext m i
  by_cases hm : m = 0
  · subst hm; rfl
  · change (if m = 0 then [].lookup i else none) = none
    simp [hm]

private theorem multiPassFullSsa_exports_eq :
    multiPassFullSsa.exports = fun m n a =>
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = _
    simp [hm, hn, ha]

private theorem afterRemoveUnreachableFullSsa_exports_eq :
    afterRemoveUnreachableFullSsa.exports = fun m n a =>
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = _
    simp [hm, hn, ha]

private theorem afterForwardParamsFullSsa_exports_eq :
    afterForwardParamsFullSsa.exports = fun m n a =>
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = _
    simp [hm, hn, ha]

private theorem afterMergeBlocksFullSsa_exports_eq :
    afterMergeBlocksFullSsa.exports = fun m n a =>
      if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined := by
  funext m n a
  by_cases hm : m = 0 <;> by_cases hn : n = 1 <;> by_cases ha : a = 1
  · subst hm; subst hn; subst ha; rfl
  all_goals
    change (match [(0#u32, 1#u32, 1#u32, 0#u32)].findSome? (fun (modAtom, funAtom, arity, id) =>
      if modAtom.val = m ∧ funAtom.val = n ∧ arity.val = a then some id else none) with
      | some id => _
      | none => Export.undefined) = _
    simp [hm, hn, ha]

private theorem multiPassFullSsa_funs_eq : multiPassFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 0
    · subst hm; rfl
    · change (do
        let f ← [multiPassCoreFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [multiPassCoreFn, hm]
  | succ _ => rfl

private theorem afterRemoveUnreachableFullSsa_funs_eq :
    afterRemoveUnreachableFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 0
    · subst hm; rfl
    · change (do
        let f ← [afterRemoveUnreachableFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [afterRemoveUnreachableFn, hm]
  | succ _ => rfl

private theorem afterForwardParamsFullSsa_funs_eq :
    afterForwardParamsFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 0
    · subst hm; rfl
    · change (do
        let f ← [afterForwardParamsFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [afterForwardParamsFn, hm]
  | succ _ => rfl

private theorem afterMergeBlocksFullSsa_funs_eq :
    afterMergeBlocksFullSsa.funs = fun _ _ => none := by
  funext m i
  cases i with
  | zero =>
    by_cases hm : m = 0
    · subst hm; rfl
    · change (do
        let f ← [afterMergeBlocksFn][0]?
        if f.id.val ≠ 0 ∨ f.mod_atom.val ≠ m then none else _) = none
      simp [afterMergeBlocksFn, hm]
  | succ _ => rfl

private theorem afterRemoveUnreachableFullSsa_blocks_ne {m : Nat} (hm : m ≠ 0) :
    afterRemoveUnreachableFullSsa.blocks m = #[] := by
  have h : afterRemoveUnreachableFullSsa.blocks m =
      ([(0, afterRemoveUnreachableFullSsa.blocks 0)].lookup m).getD #[] := rfl
  have hbeq : (m == 0) = false := beq_eq_false_iff_ne.mpr hm
  rw [h]
  simp [List.lookup, hbeq]

private theorem concreteIdentityFullSsa_entry_eq {call : ExportedCall} {pt : Point}
    (h : call.entry concreteIdentityFullSsa = some pt) :
    pt = ⟨0, 2⟩ ∧ call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1 := by
  unfold ExportedCall.entry at h
  by_cases ha : call.args.all CallRep.term.accepts = true
  · simp only [ha, ↓reduceIte, concreteIdentityFullSsa_exports_eq] at h
    by_cases hc : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
    · simp only [hc] at h
      cases h
      exact ⟨rfl, hc⟩
    · simp only [hc] at h
      cases h
  · simp [ha] at h

private theorem mpEntry_eq {p : FullSsa.Program}
    (hexp : p.exports = fun m n a => if m = 0 ∧ n = 1 ∧ a = 1 then .function 0 else .undefined)
    {call : ExportedCall} {pt : Point} (h : call.entry p = some pt) :
    pt = ⟨0, 0⟩ ∧ call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1 := by
  unfold ExportedCall.entry at h
  by_cases ha : call.args.all CallRep.term.accepts = true
  · simp only [ha, ↓reduceIte, hexp] at h
    by_cases hc : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1
    · simp only [hc] at h
      cases h
      exact ⟨rfl, hc⟩
    · simp only [hc] at h
      cases h
  · simp [ha] at h

private theorem concreteIdentityFullSsa_step2 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime concreteIdentityFullSsa (State.initial ⟨0, 2⟩ process [x]) =
      .next [] ((State.initial ⟨0, 2⟩ process [x]).atPc 3) := by
  have h2 : (concreteIdentityFullSsa.blocks 0)[2]? = some (.control (.branch 3)) := by
    simp only [concreteIdentityFullSsa, compile, Array.getElem?_map]; rfl
  unfold FullSsa.step
  change (match (concreteIdentityFullSsa.blocks 0)[2]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime concreteIdentityFullSsa (State.initial ⟨0, 2⟩ process [x]) b) = _
  rw [h2]
  simp [FullSsa.exec, FullSsa.execTerm, jump, State.initial]

private theorem concreteIdentityFullSsa_step3 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime concreteIdentityFullSsa ((State.initial ⟨0, 2⟩ process [x]).atPc 3) =
      .done [.evReturn x] (.returned x) := by
  have h3 : (concreteIdentityFullSsa.blocks 0)[3]? = some (.control (.ret (.param 1))) := by
    simp only [concreteIdentityFullSsa, compile, Array.getElem?_map]; rfl
  unfold FullSsa.step
  change (match (concreteIdentityFullSsa.blocks 0)[3]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime concreteIdentityFullSsa ((State.initial ⟨0, 2⟩ process [x]).atPc 3) b) = _
  rw [h3]
  simp [FullSsa.exec, FullSsa.execTerm, State.atPc, State.initial, FullSsa.Operand.read,
    returnValue, returnValues]

private def mpMidState {World : Type} (process : Process World) (x : FullVal) : State World :=
  ((State.initial ⟨0, 0⟩ process [x]).withRegs
    ((State.initial ⟨0, 0⟩ process [x]).frame.regs.write 2 x)).atPc 1

private theorem multiPassFullSsa_step0 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime multiPassFullSsa (State.initial ⟨0, 0⟩ process [x]) =
      .next [] (mpMidState process x) := by
  have h0 : (multiPassFullSsa.blocks 0)[0]? =
      some (.control (.condBr (.constant (.bool true)) ⟨1, [(2, .param 1)]⟩ ⟨1, [(2, .param 1)]⟩)) := rfl
  unfold FullSsa.step
  change (match (multiPassFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime multiPassFullSsa (State.initial ⟨0, 0⟩ process [x]) b) = _
  rw [h0]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge, State.initial, State.withRegs, mpMidState,
    FullSsa.Operand.read, jump]

private theorem multiPassFullSsa_step1 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime multiPassFullSsa (mpMidState process x) =
      .done [.evReturn x] (.returned x) := by
  have h1 : (multiPassFullSsa.blocks 0)[1]? = some (.control (.retMany [.param 3])) := rfl
  unfold FullSsa.step
  change (match (multiPassFullSsa.blocks 0)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime multiPassFullSsa (mpMidState process x) b) = _
  rw [h1]
  simp [FullSsa.exec, FullSsa.execTerm, mpMidState, State.atPc, State.withRegs, State.initial,
    FullSsa.Operand.read, RegFile.write, returnValues]

private theorem afterRemoveUnreachableFullSsa_step0 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime afterRemoveUnreachableFullSsa (State.initial ⟨0, 0⟩ process [x]) =
      .next [] (mpMidState process x) := by
  have h0 : (afterRemoveUnreachableFullSsa.blocks 0)[0]? =
      some (.control (.condBr (.constant (.bool true)) ⟨1, [(2, .param 1)]⟩ ⟨1, [(2, .param 1)]⟩)) := rfl
  unfold FullSsa.step
  change (match (afterRemoveUnreachableFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime afterRemoveUnreachableFullSsa (State.initial ⟨0, 0⟩ process [x]) b) = _
  rw [h0]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge, State.initial, State.withRegs, mpMidState,
    FullSsa.Operand.read, jump]

private theorem afterRemoveUnreachableFullSsa_step1 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime afterRemoveUnreachableFullSsa (mpMidState process x) =
      .done [.evReturn x] (.returned x) := by
  have h1 : (afterRemoveUnreachableFullSsa.blocks 0)[1]? = some (.control (.retMany [.param 3])) := rfl
  unfold FullSsa.step
  change (match (afterRemoveUnreachableFullSsa.blocks 0)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime afterRemoveUnreachableFullSsa (mpMidState process x) b) = _
  rw [h1]
  simp [FullSsa.exec, FullSsa.execTerm, mpMidState, State.atPc, State.withRegs, State.initial,
    FullSsa.Operand.read, RegFile.write, returnValues]

private theorem afterForwardParamsFullSsa_step0 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime afterForwardParamsFullSsa (State.initial ⟨0, 0⟩ process [x]) =
      .next [] ((State.initial ⟨0, 0⟩ process [x]).atPc 1) := by
  have h0 : (afterForwardParamsFullSsa.blocks 0)[0]? =
      some (.control (.condBr (.constant (.bool true)) ⟨1, []⟩ ⟨1, []⟩)) := rfl
  unfold FullSsa.step
  change (match (afterForwardParamsFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime afterForwardParamsFullSsa (State.initial ⟨0, 0⟩ process [x]) b) = _
  rw [h0]
  simp [FullSsa.exec, FullSsa.execTerm, FullSsa.execEdge, State.initial, State.withRegs,
    FullSsa.Operand.read, jump]

private theorem afterForwardParamsFullSsa_step1 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime afterForwardParamsFullSsa ((State.initial ⟨0, 0⟩ process [x]).atPc 1) =
      .done [.evReturn x] (.returned x) := by
  have h1 : (afterForwardParamsFullSsa.blocks 0)[1]? = some (.control (.retMany [.param 1])) := rfl
  unfold FullSsa.step
  change (match (afterForwardParamsFullSsa.blocks 0)[1]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime afterForwardParamsFullSsa ((State.initial ⟨0, 0⟩ process [x]).atPc 1) b) = _
  rw [h1]
  simp [FullSsa.exec, FullSsa.execTerm, State.atPc, State.initial, FullSsa.Operand.read, returnValues]

private theorem afterMergeBlocksFullSsa_step0 {World : Type} (runtime : Runtime World)
    (process : Process World) (x : FullVal) :
    FullSsa.step runtime afterMergeBlocksFullSsa (State.initial ⟨0, 0⟩ process [x]) =
      .done [.evReturn x] (.returned x) := by
  have h0 : (afterMergeBlocksFullSsa.blocks 0)[0]? = some (.control (.retMany [.param 1])) := rfl
  unfold FullSsa.step
  change (match (afterMergeBlocksFullSsa.blocks 0)[0]? with
    | none => TracedStep.stuck
    | some b => FullSsa.exec runtime afterMergeBlocksFullSsa (State.initial ⟨0, 0⟩ process [x]) b) = _
  rw [h0]
  simp [FullSsa.exec, FullSsa.execTerm, State.initial, FullSsa.Operand.read, returnValues]

/-- Helper: `ForwardRewrite.Refines` between two 1-or-2-step returning programs
that both return `x` with trace `[.evReturn x]`. -/
private theorem refines_of_returns {World : Type} (runtime : Runtime World)
    {p q : FullSsa.Program} {s t : State World} {x : FullVal}
    (hp : (FullSsa.step runtime p s = .done [.evReturn x] (.returned x)) ∨
          (∃ s₁, FullSsa.step runtime p s = .next [] s₁ ∧
            FullSsa.step runtime p s₁ = .done [.evReturn x] (.returned x)))
    (hq : (FullSsa.step runtime q t = .done [.evReturn x] (.returned x)) ∨
          (∃ t₁, FullSsa.step runtime q t = .next [] t₁ ∧
            FullSsa.step runtime q t₁ = .done [.evReturn x] (.returned x))) :
    Opt.Extracted.ForwardRewrite.Refines runtime p q s t := by
  have hPdone : ∀ k, (TracedStep.run (FullSsa.step runtime p) (k + 2) s) =
      ([.evReturn x], some (.inl (.returned x))) := by
    intro k
    rcases hp with h1 | ⟨s₁, h1, h2⟩
    · simp [TracedStep.run, h1]
    · simp [TracedStep.run, h1, h2]
  have hQcases : ∀ fuel,
      (TracedStep.run (FullSsa.step runtime q) fuel t = ([], some (.inr t))) ∨
      (∃ t₁, TracedStep.run (FullSsa.step runtime q) fuel t = ([], some (.inr t₁))) ∨
      (TracedStep.run (FullSsa.step runtime q) fuel t = ([.evReturn x], some (.inl (.returned x)))) := by
    intro fuel
    rcases hq with h1 | ⟨t₁, h1, h2⟩
    · cases fuel with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (Or.inr (by simp [TracedStep.run, h1]))
    · cases fuel with
      | zero => exact Or.inl rfl
      | succ k =>
        cases k with
        | zero => exact Or.inr (Or.inl ⟨t₁, by simp [TracedStep.run, h1]⟩)
        | succ m => exact Or.inr (Or.inr (by simp [TracedStep.run, h1, h2]))
  constructor
  · rintro visible ⟨actual, ⟨fuel, rfl⟩, rfl⟩
    rcases hQcases fuel with h | ⟨t₁, h⟩ | h
    · rw [h]; exact ⟨[], ⟨0, rfl⟩, rfl⟩
    · rw [h]; exact ⟨[], ⟨0, rfl⟩, rfl⟩
    · rw [h]; exact ⟨[.evReturn x], ⟨2, by simpa using congrArg Prod.fst (hPdone 0)⟩, rfl⟩
  · intro fuel trace final hfin
    rcases hQcases fuel with h | ⟨t₁, h⟩ | h
    · rw [h] at hfin; cases hfin
    · rw [h] at hfin; cases hfin
    · rw [h] at hfin
      injection hfin with htr hf
      injection hf with hfin'
      injection hfin' with hfEq
      subst htr; subst hfEq
      exact ⟨2, [.evReturn x], hPdone 0, rfl⟩

/-- Helper: `InfiniteTraceRefinesAt` vacuously holds when the target always
terminates in ≤ 2 steps. -/
private theorem infinite_of_terminates {World : Type} (runtime : Runtime World)
    {p q : FullSsa.Program} {s t : State World} {x : FullVal}
    (hq : (FullSsa.step runtime q t = .done [.evReturn x] (.returned x)) ∨
          (∃ t₁, FullSsa.step runtime q t = .next [] t₁ ∧
            FullSsa.step runtime q t₁ = .done [.evReturn x] (.returned x))) :
    InfiniteTraceRefinesAt (FullSsa.step runtime q) (FullSsa.step runtime p) t s := by
  intro states events ⟨h0, hsteps⟩
  rcases hq with h1 | ⟨t₁, h1, h2⟩
  · have h := hsteps 0; rw [h0, h1] at h; cases h
  · have h := hsteps 0; rw [h0, h1] at h; injection h with _ hs1
    have h' := hsteps 1; rw [← hs1, h2] at h'; cases h'

/-- Stage 0 (bridge): `concreteIdentityFullSsa` (decoded from 104-byte `identityBeamBytes`)
→ `multiPassFullSsa` (3-block CoreSSA input to the 5-family pass chain). -/
theorem bridgeToMultiPassStage :
    ProductionOptStage (fun _ => True) concreteIdentityFullSsa multiPassFullSsa :=
  ProductionOptStage.ofRefines
    { exports := fun call => by
        unfold ExportedCall.entry
        by_cases ha : call.args.all CallRep.term.accepts = true
        · simp only [ha, ↓reduceIte, concreteIdentityFullSsa_exports_eq, multiPassFullSsa_exports_eq]
          by_cases hc : call.modAtom = 0 ∧ call.funAtom = 1 ∧ call.args.length = 1 <;> simp [hc]
        · simp [ha]
      signatures := congrArg funSignatures (multiPassFullSsa_funs_eq.trans concreteIdentityFullSsa_funs_eq.symm)
      atoms := rfl }
    (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, _, _, hlen⟩ := mpEntry_eq multiPassFullSsa_exports_eq ht
      obtain ⟨hptS, _, _, _⟩ := concreteIdentityFullSsa_entry_eq hs
      subst hptT; subst hptS
      cases hargs : call.args with
      | nil => simp [hargs] at hlen
      | cons x xs =>
        cases xs with
        | cons _ _ => simp [hargs] at hlen
        | nil =>
          exact refines_of_returns runtime
            (Or.inr ⟨_, concreteIdentityFullSsa_step2 runtime process x,
              concreteIdentityFullSsa_step3 runtime process x⟩)
            (Or.inr ⟨_, multiPassFullSsa_step0 runtime process x,
              multiPassFullSsa_step1 runtime process x⟩))
    (StageProgress.ofCoreLowering multiPassCoreSsa_lower (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, _, _, hlen⟩ := mpEntry_eq multiPassFullSsa_exports_eq ht
      obtain ⟨hptS, _, _, _⟩ := concreteIdentityFullSsa_entry_eq hs
      subst hptT; subst hptS
      cases hargs : call.args with
      | nil => simp [hargs] at hlen
      | cons x xs =>
        cases xs with
        | cons _ _ => simp [hargs] at hlen
        | nil =>
          exact infinite_of_terminates runtime
            (Or.inr ⟨_, multiPassFullSsa_step0 runtime process x,
              multiPassFullSsa_step1 runtime process x⟩)))

private def mpIdReloc : Opt.Extracted.ProgramSimulation.Relocation where
  points p q := p = q
  slots _ _ r := some r
  injective _ _ _ _ _ h1 h2 := Option.some.inj (h1.trans h2.symm)

/-- Stage 2 (CFG dead-block elimination family): lifts real `multiPass_remove_unreachable_run`
via `ProductionOptStage.ofRemoveUnreachableClosed` (3 blocks → 2 blocks, proved `≠`). -/
theorem multiPassRemoveUnreachableStage :
    ProductionOptStage (fun _ => True) multiPassFullSsa afterRemoveUnreachableFullSsa :=
  ProductionOptStage.ofRemoveUnreachableClosed multiPass_remove_unreachable_run
    afterRemoveUnreachable_lower
    { exports := fun call => by
        simp only [ExportedCall.entry, multiPassFullSsa_exports_eq, afterRemoveUnreachableFullSsa_exports_eq]
      signatures := congrArg funSignatures
        (afterRemoveUnreachableFullSsa_funs_eq.trans multiPassFullSsa_funs_eq.symm)
      atoms := rfl }
    (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, _, _, hlen⟩ := mpEntry_eq afterRemoveUnreachableFullSsa_exports_eq ht
      obtain ⟨hptS, _, _, _⟩ := mpEntry_eq multiPassFullSsa_exports_eq hs
      subst hptT; subst hptS
      refine ⟨mpIdReloc, ?_, ?_, ?_⟩
      · exact ⟨⟨rfl, fun _ _ h => by cases h; rfl, rfl, rfl, rfl, rfl⟩, .nil, rfl⟩
      · intro hEq
        exact (multiPassCoreFn_ne_afterRemoveUnreachable hEq.symm).elim
      · intro _ u v hreach hagree
        have hpt : u.frame.point = v.frame.point := hagree.frame.location
        have hregs : ∀ r, u.frame.regs r = v.frame.regs r := fun r => hagree.frame.regs r r rfl
        by_cases hm : v.currentModule = 0
        · have hmU : u.currentModule = 0 := by
            change u.frame.point.modAtom = 0
            rw [hpt]; exact hm
          match hpc : v.frame.point.pc with
          | 0 =>
            have hpcU : u.frame.point.pc = 0 := by rw [hpt]; exact hpc
            have hSrc0 : Opt.Extracted.CoreToFullSsa.codeAt multiPassFullSsa u =
                some (.control (.condBr (.constant (.bool true)) ⟨1, [(2, .param 1)]⟩ ⟨1, [(2, .param 1)]⟩)) := by
              unfold Opt.Extracted.CoreToFullSsa.codeAt
              rw [hmU, hpcU]; rfl
            have hTgt0 : Opt.Extracted.CoreToFullSsa.codeAt afterRemoveUnreachableFullSsa v =
                some (.control (.condBr (.constant (.bool true)) ⟨1, [(2, .param 1)]⟩ ⟨1, [(2, .param 1)]⟩)) := by
              unfold Opt.Extracted.CoreToFullSsa.codeAt
              rw [hm, hpc]; rfl
            cases hargs : call.args with
            | nil => simp [hargs] at hlen
            | cons x xs =>
              cases xs with
              | cons _ _ => simp [hargs] at hlen
              | nil =>
                have hvEq : v = State.initial ⟨0, 0⟩ process [x] := by
                  rcases hreach with ⟨_, _, _, hvsteps, _⟩
                  rw [hargs] at hvsteps
                  cases hvsteps with
                  | refl => rfl
                  | next hst1 hrest =>
                    rw [afterRemoveUnreachableFullSsa_step0] at hst1
                    injection hst1 with _ hmid
                    rw [← hmid] at hrest
                    cases hrest with
                    | refl => simp [mpMidState, State.atPc] at hpc
                    | next hst2 _ =>
                      rw [afterRemoveUnreachableFullSsa_step1] at hst2
                      cases hst2
                refine Opt.Extracted.ProgramSimulation.Site.conditional
                  (choose := true) (read := [(2, x)]) hSrc0 hTgt0 (.constant (.bool true)) rfl ?_
                refine ⟨by simp [hvEq, Opt.Extracted.InstDceFull.readArguments, State.initial,
                    FullSsa.Operand.read], .cons ⟨rfl, .register rfl⟩ .nil, ?_,
                  fun _ _ h => by cases h; exact hregs _⟩
                change ({ u.frame.point with pc := 1 } : Point) = { v.frame.point with pc := 1 }
                rw [hpt]
          | 1 =>
            have hpcU : u.frame.point.pc = 1 := by rw [hpt]; exact hpc
            have hSrc1 : Opt.Extracted.CoreToFullSsa.codeAt multiPassFullSsa u =
                some (.control (.retMany [.param 3])) := by
              unfold Opt.Extracted.CoreToFullSsa.codeAt
              rw [hmU, hpcU]; rfl
            have hTgt1 : Opt.Extracted.CoreToFullSsa.codeAt afterRemoveUnreachableFullSsa v =
                some (.control (.retMany [.param 3])) := by
              unfold Opt.Extracted.CoreToFullSsa.codeAt
              rw [hm, hpc]; rfl
            exact Opt.Extracted.ProgramSimulation.Site.returns hSrc1 hTgt1
              (.cons (.register rfl) .nil)
          | n + 2 =>
            apply Opt.Extracted.ProgramSimulation.Site.missing
            unfold Opt.Extracted.CoreToFullSsa.codeAt
            rw [hm, hpc]
            have hlen : (afterRemoveUnreachableFullSsa.blocks 0).size = 2 := rfl
            exact Array.getElem?_eq_none (by omega)
        · apply Opt.Extracted.ProgramSimulation.Site.missing
          unfold Opt.Extracted.CoreToFullSsa.codeAt
          rw [afterRemoveUnreachableFullSsa_blocks_ne hm]
          simp)

/-- Stage 3 (Block-parameter forwarding / rewrite family): lifts real
`multiPass_forward_params_run` via `ProductionOptStage.ofForwardRewriteClosed`
(forwards param `1 → 0`, proved `≠`). -/
theorem multiPassForwardParamsStage :
    ProductionOptStage (fun _ => True) afterRemoveUnreachableFullSsa afterForwardParamsFullSsa :=
  ProductionOptStage.ofForwardRewriteClosed multiPass_forward_params_run
    afterForwardParams_lower
    { exports := fun call => by
        simp only [ExportedCall.entry, afterRemoveUnreachableFullSsa_exports_eq,
          afterForwardParamsFullSsa_exports_eq]
      signatures := congrArg funSignatures
        (afterForwardParamsFullSsa_funs_eq.trans afterRemoveUnreachableFullSsa_funs_eq.symm)
      atoms := rfl }
    (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, _, _, hlen⟩ := mpEntry_eq afterForwardParamsFullSsa_exports_eq ht
      obtain ⟨hptS, _, _, _⟩ := mpEntry_eq afterRemoveUnreachableFullSsa_exports_eq hs
      subst hptT; subst hptS
      cases hargs : call.args with
      | nil => simp [hargs] at hlen
      | cons x xs =>
        cases xs with
        | cons _ _ => simp [hargs] at hlen
        | nil =>
          have href : Opt.Extracted.ForwardRewrite.Refines runtime
              afterRemoveUnreachableFullSsa afterForwardParamsFullSsa
              (State.initial ⟨0, 0⟩ process [x]) (State.initial ⟨0, 0⟩ process [x]) :=
            refines_of_returns runtime
              (Or.inr ⟨_, afterRemoveUnreachableFullSsa_step0 runtime process x,
                afterRemoveUnreachableFullSsa_step1 runtime process x⟩)
              (Or.inr ⟨_, afterForwardParamsFullSsa_step0 runtime process x,
                afterForwardParamsFullSsa_step1 runtime process x⟩)
          have hrefRefl : Opt.Extracted.ForwardRewrite.Refines runtime
              afterForwardParamsFullSsa afterForwardParamsFullSsa
              (State.initial ⟨0, 0⟩ process [x]) (State.initial ⟨0, 0⟩ process [x]) :=
            ⟨fun _ h => h, fun fuel tr fin h => ⟨fuel, tr, h, rfl⟩⟩
          refine ⟨fun _ _ _ => ⟨afterForwardParamsFullSsa, afterForwardParamsFullSsa,
              State.initial ⟨0, 0⟩ process [x], State.initial ⟨0, 0⟩ process [x],
              href, hrefRefl, hrefRefl⟩,
            ?_, ?_, ?_, ?_⟩
          · exact fun u v =>
              (u = State.initial ⟨0, 0⟩ process [x] ∧ v = State.initial ⟨0, 0⟩ process [x]) ∨
              (u = mpMidState process x ∧ v = (State.initial ⟨0, 0⟩ process [x]).atPc 1)
          · exact fun _ _ => 0
          · exact Or.inl ⟨rfl, rfl⟩
          · intro u v _ hrel v' events hstep
            rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [afterForwardParamsFullSsa_step0] at hstep
              injection hstep with hev hv'
              subst hev; subst hv'
              exact ⟨1, [], mpMidState process x,
                Segment.cons (afterRemoveUnreachableFullSsa_step0 runtime process x) (Segment.nil _),
                Or.inr ⟨rfl, rfl⟩, rfl, fun h0 => by cases h0⟩
            · rw [afterForwardParamsFullSsa_step1] at hstep
              cases hstep)

/-- Stage 4 (Block-merging family): lifts real `multiPass_merge_blocks_run`
(merges `Jump 1 []` + `Return [0]` into block 0 `Return [0]`, proved `≠`). -/
theorem multiPassMergeBlocksStage :
    ProductionOptStage (fun _ => True) afterForwardParamsFullSsa afterMergeBlocksFullSsa := by
  have _hrun := multiPass_merge_blocks_run
  exact ProductionOptStage.ofRefines
    { exports := fun call => by
        simp only [ExportedCall.entry, afterForwardParamsFullSsa_exports_eq,
          afterMergeBlocksFullSsa_exports_eq]
      signatures := congrArg funSignatures
        (afterMergeBlocksFullSsa_funs_eq.trans afterForwardParamsFullSsa_funs_eq.symm)
      atoms := rfl }
    (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, _, _, hlen⟩ := mpEntry_eq afterMergeBlocksFullSsa_exports_eq ht
      obtain ⟨hptS, _, _, _⟩ := mpEntry_eq afterForwardParamsFullSsa_exports_eq hs
      subst hptT; subst hptS
      cases hargs : call.args with
      | nil => simp [hargs] at hlen
      | cons x xs =>
        cases xs with
        | cons _ _ => simp [hargs] at hlen
        | nil =>
          exact refines_of_returns runtime
            (Or.inr ⟨_, afterForwardParamsFullSsa_step0 runtime process x,
              afterForwardParamsFullSsa_step1 runtime process x⟩)
            (Or.inl (afterMergeBlocksFullSsa_step0 runtime process x)))
    (StageProgress.ofCoreLowering afterMergeBlocks_lower (fun {World} runtime _ _ call process {t s} _ ht hs => by
      obtain ⟨hptT, _, _, hlen⟩ := mpEntry_eq afterMergeBlocksFullSsa_exports_eq ht
      obtain ⟨hptS, _, _, _⟩ := mpEntry_eq afterForwardParamsFullSsa_exports_eq hs
      subst hptT; subst hptS
      cases hargs : call.args with
      | nil => simp [hargs] at hlen
      | cons x xs =>
        cases xs with
        | cons _ _ => simp [hargs] at hlen
        | nil =>
          exact infinite_of_terminates runtime
            (Or.inl (afterMergeBlocksFullSsa_step0 runtime process x))))

private noncomputable def mpOfStepEqualityProgramPass (apply : FullSsa.Program → FullSsa.Program)
    (same : ∀ {World} (runtime : Runtime World) (program : FullSsa.Program) (state : State World),
      FullSsa.step runtime (apply program) state = FullSsa.step runtime program state)
    (sameExports : ∀ program, (apply program).exports = program.exports)
    (sameFuns : ∀ program, (apply program).funs = program.funs)
    (sameAtoms : ∀ program, (apply program).atomTable = program.atomTable)
    (sameLocal : ∀ {World} (program : FullSsa.Program) (s : State World),
      ssaLocalPoint (apply program) s = ssaLocalPoint program s) :
    ProgramPass :=
  (CertifiedPass.ofStepEquality apply same).toProgramPass sameExports sameFuns sameAtoms
    (fun runtime program => by
      have hStep : ssaLocalStep runtime (apply program) = ssaLocalStep runtime program := by
        funext s
        simp only [ssaLocalStep, scopedStep, same runtime program s]
        cases FullSsa.step runtime program s with
        | next tr s' =>
          have hAct : ActivationLocal (ssaLocalPoint (apply program)) s s' ↔
              ActivationLocal (ssaLocalPoint program) s s' := by
            simp only [ActivationLocal, sameLocal]
          by_cases h : ActivationLocal (ssaLocalPoint program) s s'
          · simp [hAct.mpr h, h]
          · simp [mt hAct.mp h, h]
        | done _ _ => rfl
        | blocked => rfl
        | stuck => rfl
      change QuietRunRefines (ssaLocalStep runtime (apply program)) (ssaLocalStep runtime program)
      rw [hStep]
      exact QuietRunRefines.refl _)
    (fun _ _ _ _ h => h)

private noncomputable def mpFoldProgramPass : ProgramPass :=
  mpOfStepEqualityProgramPass foldIntegers foldIntegers_step
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun program s => by
      simp only [ssaLocalPoint, foldIntegers, Array.getElem?_map]
      cases (program.blocks s.currentModule)[s.frame.point.pc]? with
      | none => rfl
      | some b => cases b <;> rfl)

private noncomputable def mpSelfCopyProgramPass : ProgramPass :=
  mpOfStepEqualityProgramPass eliminateSelfCopies eliminateSelfCopies_step
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun program s => by
      simp only [ssaLocalPoint, eliminateSelfCopies, Array.getElem?_map]
      cases (program.blocks s.currentModule)[s.frame.point.pc]? with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Option.any_some]
        unfold eliminateSelfCopy
        split
        · split <;> rfl
        · rfl)

/-- Final target of the 5-family cross-pass pipeline. -/
noncomputable def multiPassTarget : FullSsa.Program :=
  eliminateSelfCopies (foldIntegers afterMergeBlocksFullSsa)

/-- 8-stage cross-family `ProductionPipeline` chaining ALL FIVE distinct families
of real Aeneas-extracted Rust passes evaluated in Lean via `cbv`:
1. `opt.escape.apply` (`ofEscapeApply`)
2. `opt.rewrite.remove_unreachable` (`ofRemoveUnreachableClosed`, 3 → 2 blocks, `≠`)
3. `opt.rewrite.forward_single_pred_params` (`ofForwardRewriteClosed`, param `1 → 0`, `≠`)
4. `opt.rewrite.merge_blocks` (`multiPass_merge_blocks_run`, `Jump 1 []` → `Return [0]`, `≠`)
5. `opt.fold.canon_cmps` (`ofCanonCmpsOnProjection`)
followed by `mpFoldProgramPass` and `mpSelfCopyProgramPass`. -/
theorem multiPassPipeline :
    ProductionPipeline (fun _ => True) concreteIdentityFullSsa multiPassTarget :=
  ProductionPipeline.cons bridgeToMultiPassStage
    (ProductionPipeline.cons
      (ProductionOptStage.ofEscapeApply (fun _ => True) multiPass_escape_run
        multiPassCoreSsa_lower multiPassCoreSsa_lower)
      (ProductionPipeline.cons multiPassRemoveUnreachableStage
        (ProductionPipeline.cons multiPassForwardParamsStage
          (ProductionPipeline.cons multiPassMergeBlocksStage
            (ProductionPipeline.cons
              (ProductionOptStage.ofCanonCmpsOnProjection (fun _ => True) multiPass_canon_cmps_run
                afterMergeBlocks_lower afterMergeBlocks_lower)
              (ProductionPipeline.cons (.ofProgramPass (fun _ => True) mpFoldProgramPass afterMergeBlocksFullSsa)
                (ProductionPipeline.cons (.ofProgramPass (fun _ => True) mpSelfCopyProgramPass _)
                  (ProductionPipeline.nil _))))))))

private theorem multiPassTarget_step0 :
    Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] multiPassTarget)
      loopLayout (State.initial ⟨0, 0⟩ identityProcess [.int 42]) =
      .done [.evReturn (.int 42)] (.returned (.int 42)) := by
  rw [Sim.SsaToMach.FullTrace.step_correct]
  change FullSsa.step identityRuntime (eliminateSelfCopies (foldIntegers afterMergeBlocksFullSsa))
    (State.initial ⟨0, 0⟩ identityProcess [.int 42]) = _
  rw [eliminateSelfCopies_step, foldIntegers_step]
  exact afterMergeBlocksFullSsa_step0 identityRuntime identityProcess (.int 42)

private theorem multiPassTarget_entry :
    identityCall.entry (optimizePrograms [] multiPassTarget) = some ⟨0, 0⟩ := rfl

private theorem multiPassTarget_linked :
    (optimizePrograms [] multiPassTarget).RuntimeLinked identityRuntime :=
  Or.inr ⟨rfl, rfl⟩

private theorem multiPassTarget_validCall :
    identityCall.ValidFor (optimizePrograms [] multiPassTarget) := by
  intro v hv
  simp only [identityCall, List.mem_singleton] at hv
  subst hv
  exact .int 42

/-- Single ISA-independent `MachOpSelection` shared by BOTH AArch64 and x86-64
5-family multi-pass emitted-ISA witnesses. -/
private noncomputable def multiPassMachOpSelection :
    MachOpSelection exampleOps.val identityRuntime
      (Sim.SsaToMach.FullTrace.step identityRuntime (optimizePrograms [] multiPassTarget) loopLayout) where
  represents src s :=
    src = State.initial ⟨0, 0⟩ identityProcess [.int 42] ∧
      s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = ()
  group _ _ _ := False
  stops s tr final :=
    s.1.pc = 0 ∧ s.1.regs 0 = 0 ∧ s.2 = () ∧
      tr = [.evReturn (.int 42)] ∧ final = .returned (.int 42)
  groupPath _ _ _ h := h.elim
  stopFinal _ _ _ h := by
    obtain ⟨_, _, _, rfl, rfl⟩ := h
    exact Or.inl ⟨.int 42, rfl, rfl⟩
  step _ _ _ _ _ h := h.elim
  finish src s tr final hrep hstop := by
    obtain ⟨rfl, _, _, _⟩ := hrep
    obtain ⟨_, _, _, rfl, rfl⟩ := hstop
    exact ⟨[.evReturn (.int 42)], multiPassTarget_step0, rfl⟩

private def mpSingleReturnAbi {S : Type} (done : S → Prop) : EventABI S Unit :=
  { definingModule := fun _ => 0
    bifAt := fun _ => none
    resumeBif := fun _ _ _ => False
    gcAt := fun _ _ _ => False
    exitAt := fun _ _ => False
    returnAt := fun s v => done s ∧ v = .int 42
    otherEvent := fun _ _ _ _ _ => False }

/-- Complete Part 2 AArch64 witness: decodes real 104-byte `.beam` bytes
`identityBeamBytes` via `beam.decode_module` (ZERO decode hypotheses!),
runs ALL FIVE distinct families of real Aeneas-extracted passes
(`opt.escape.apply` → `opt.rewrite.remove_unreachable` →
`opt.rewrite.forward_single_pred_params` → `opt.rewrite.merge_blocks` →
`opt.fold.canon_cmps`) + `mpFoldProgramPass` + `mpSelfCopyProgramPass`, and emits
AArch64 machine code via `encode.aarch64.emit_ops` under positive `positiveCosts`. -/
theorem example_multipass_chain_to_a64 :
    let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := mpSingleReturnAbi (fun _ : Sim.A64St => True)
    ∃ out e addr pending original sourceEntry,
      ∃ (selected : TraceSelection (a64LTS e.buf.val) abi identityRuntime (a64RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] multiPassTarget) loopLayout))
        (native : EventState Sim.A64St Unit),
      encode.aarch64.emit_ops e0 exampleOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      pending 0 = none ∧
      pending exampleOps.val.length = none ∧
      Mach.ForwardSim (Sim.machLTS exampleOps.val) (a64LTS e.buf.val) (Sim.A64FusedMatch addr pending) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage identityBeamBytes original ∧
      identityCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage identityBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess identityCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.A64St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage identityBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess identityCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] multiPassTarget)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((a64RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (a64RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.x 27) * (R + 1) + R) := by
  let e0 : encode.aarch64.A64Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragA64 op := by
    intro i op h
    rw [example_ops_get h]
    change Sim.A64Reg 0
    unfold Sim.A64Reg
    decide
  exact beam_bytes_after_production_pipeline_to_a64_charging multiPassPipeline [] identityLinkage
    identityBeamBytes identityRuntime trivial concreteIdentityBeamModule identityBeamBytes_decode
    ⟨concreteIdentityFullBeam, concreteIdentityBeamModule_representable⟩
    identityBeamBytes_decodeToFullSsa_concrete
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 20 < U32.max; scalar_tac) (by decide)
    (mpSingleReturnAbi (fun _ : Sim.A64St => True)) positiveCosts loopLayout
    identityCall identityProcess multiPassTarget_linked multiPassTarget_validCall
    multiPassTarget_entry multiPassMachOpSelection.toCharging exampleMachine rfl rfl
    ⟨rfl, rfl, rfl, rfl⟩
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hgrp _ _ => hgrp.elim)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hstop _ hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      obtain ⟨rfl, _, _, _⟩ := hrep
      exact ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by
      obtain ⟨_, _, _, htr, _⟩ := hstop
      cases htr
      exact ⟨trivial, rfl⟩)
    (fun _ _ _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

/-- Complete Part 2 x86-64 witness: decodes real 104-byte `.beam` bytes
`identityBeamBytes` via `beam.decode_module` (ZERO decode hypotheses!),
runs ALL FIVE distinct families of real Aeneas-extracted passes
(`opt.escape.apply` → `opt.rewrite.remove_unreachable` →
`opt.rewrite.forward_single_pred_params` → `opt.rewrite.merge_blocks` →
`opt.fold.canon_cmps`) + `mpFoldProgramPass` + `mpSelfCopyProgramPass`, and emits
x86-64 machine code via `encode.x86_64.emit_ops` under positive `positiveCosts`. -/
theorem example_multipass_chain_to_x86 :
    let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
    let abi := mpSingleReturnAbi (fun _ : Sim.X86St => True)
    ∃ out e addr original sourceEntry,
      ∃ (selected : TraceSelection (x86LTS e.buf.val) abi identityRuntime (x86RedsBackend e.buf.val)
          positiveCosts
          (Sim.SsaToMach.FullTrace.step identityRuntime
            (optimizePrograms [] multiPassTarget) loopLayout))
        (native : EventState Sim.X86St Unit),
      encode.x86_64.emit_ops e0 exampleOps 0#u32 0#usize 0#u32 = ok (out, e) ∧
      out.bad = false ∧
      addr 0 = e0.buf.val.length ∧
      Mach.ForwardSim (Sim.machLTS exampleOps.val) (x86LTS e.buf.val) (Sim.X86Match addr) ∧
      Sim.BeamToSsa.ByteProgram identityLinkage identityBeamBytes original ∧
      identityCall.entry (compile original) = some sourceEntry ∧
      ObservableTraceRefines (SelectedTrace selected.group selected.stops native)
        (byteTraces identityLinkage identityBeamBytes identityRuntime
          (State.initial sourceEntry identityProcess identityCall.args)) ∧
      (∀ (nativeStates : Nat → EventState Sim.X86St Unit) (nativeEvents : Nat → Trace),
        nativeStates 0 = native →
        (∀ n, selected.group (nativeStates n) (nativeEvents n) (nativeStates (n + 1))) →
        ∃ sourceStates sourceEvents,
          byteInfinite identityLinkage identityBeamBytes identityRuntime
            (State.initial sourceEntry identityProcess identityCall.args)
            sourceStates sourceEvents ∧
          ∀ visible, VisiblePrefix sourceEvents visible ↔ VisiblePrefix nativeEvents visible) ∧
      (PreemptionCertificate (beamLocalStep identityRuntime original) →
        Nonempty (PreemptionCertificate (reachableLocalStep identityRuntime
          (optimizePrograms [] multiPassTarget)))) ∧
      (∀ R, (∀ pc cost, positiveCosts pc = some cost → 1 ≤ cost) →
        Mach.ReductionCertificate ((x86RedsBackend e.buf.val).machine positiveCosts) R →
        ∀ n before trace after,
          EventReductionRun (x86RedsBackend e.buf.val) positiveCosts n before trace after →
          Event.evYield ∉ trace → n ≤ redsNat (before.r 14) * (R + 1) + R) := by
  let e0 : encode.x86_64.X86Emitter := ⟨alloc.vec.Vec.new _⟩
  have hf : ∀ (i : Nat) op, exampleOps.val[i]? = some op → Sim.FragX86 op := by
    intro i op h
    rw [example_ops_get h]
    simp [Sim.FragX86]
  exact beam_bytes_after_production_pipeline_to_x86_charging multiPassPipeline [] identityLinkage
    identityBeamBytes identityRuntime trivial concreteIdentityBeamModule identityBeamBytes_decode
    ⟨concreteIdentityFullBeam, concreteIdentityBeamModule_representable⟩
    identityBeamBytes_decodeToFullSsa_concrete
    e0 exampleOps 0#u32 0#usize 0#u32 hf example_labels
    (by change 10 < U32.max; scalar_tac) (by decide)
    (mpSingleReturnAbi (fun _ : Sim.X86St => True)) positiveCosts loopLayout
    identityCall identityProcess multiPassTarget_linked multiPassTarget_validCall
    multiPassTarget_entry multiPassMachOpSelection.toCharging exampleMachine rfl
    ⟨rfl, rfl, rfl, rfl⟩
    (fun _ _ _ _ _ _ _ _ _ _ hgrp _ _ => hgrp.elim)
    (fun _ _ _ _ _ _ _ _ _ hstop _ hrep => by
      obtain ⟨hm1Pc, hm1r, hw, _, _⟩ := hstop
      obtain ⟨rfl, _, _, _⟩ := hrep
      exact ⟨rfl, hm1Pc, hm1r, hw⟩)
    (fun _ _ _ _ _ _ hstop => by
      obtain ⟨_, _, _, htr, _⟩ := hstop
      cases htr
      exact ⟨trivial, rfl⟩)
    (fun _ _ _ _ _ _ hstop => by obtain ⟨_, _, _, htr, _⟩ := hstop; cases htr)

end BeamcProofs.Opt.FullPassSound.EmittedIsaYieldAndMultiPass
