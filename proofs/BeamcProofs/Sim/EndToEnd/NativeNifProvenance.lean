import BeamcProofs.Abi.PclnLookup
import BeamcProofs.Sim.EndToEnd.FullTrace
import BeamcProofs.Sim.MachToIsa.A64BranchIsland

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim.EndToEnd

open beamc_core Spec Abi
open Spec.Mach (LTS Star)
open Opt.FullPassSound (ExternalTraceRefines executionTraces)

private def calls : Slice mach.MachOp := Slice.from [
  .CallFunc 1#u32 0#u32, .Ret, .CallRt .ApplyMfa 1#u32, .Ret] (by scalar_tac)

private def x86NifBytes : List U8 :=
  [0xE8#u8, 1#u8, 0#u8, 0#u8, 0#u8, 0xC3#u8,
   0x4D#u8, 0x89#u8, 0x2F#u8, 0x4D#u8, 0x89#u8, 0x77#u8, 0x20#u8,
   0x49#u8, 0x89#u8, 0x67#u8, 0x58#u8, 0x4C#u8, 0x8D#u8, 0x1D#u8, 0x0D#u8, 0#u8, 0#u8, 0#u8,
   0x4D#u8, 0x89#u8, 0x5F#u8, 0x50#u8, 0x49#u8, 0x8B#u8, 0x67#u8, 0x18#u8,
   0xE8#u8, 0xDB#u8, 0#u8, 0#u8, 0#u8,
   0x49#u8, 0x8B#u8, 0x67#u8, 0x58#u8, 0x4D#u8, 0x8B#u8, 0x2F#u8,
   0x4D#u8, 0x8B#u8, 0x77#u8, 0x20#u8, 0xC3#u8]

private def a64NifBytes : List U8 :=
  ([0x94000002, 0xD65F03C0, 0xF900039A, 0xF900139B, 0x910003F0, 0xF9002F90,
    0x100000B0, 0xF9002B90, 0xF9400F90, 0x9100021F, 0x94000036, 0xF9402F90,
    0x9100021F, 0xF940039A, 0xF940139B, 0xD65F03C0] : List (BitVec 32)).flatMap le32

private def emitX86Nif : Result (List U8 × List U32) := do
  let (out, emit) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ calls 0#u32 2#usize 0#u32
  match out.bad, out.func_fixups.val, out.relocs.val with
  | false, [site], [.RtCall rtPos .ApplyMfa] =>
    match x86ResolveFunction #[0#u32, 6#u32] site with
    | some fixup =>
      let linked ← linkFunctions (fun i => if i = 0 then fixup else x86CallFixup rtPos 256#u32)
        2 emit.buf.slice
      ok (linked.val, out.safepoint_pcs.val)
    | none => fail .arrayOutOfBounds
  | _, _, _ => fail .assertionFailure

private def emitA64Nif : Result (List U8 × List U32) := do
  let (out, emit) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ calls 0#u32 2#usize 0#u32
  match out.bad, out.func_fixups.val, out.relocs.val with
  | false, [site], [.RtCall rtPos .ApplyMfa] =>
    let direct ← a64ResolveFunction #[0#u32, 8#u32, 256#u32] emit.buf.slice site
    let helper ← a64ResolveFunction #[0#u32, 8#u32, 256#u32] emit.buf.slice ⟨rtPos, 2#u32⟩
    match direct, helper with
    | some fixup, some rtFixup =>
      let linked ← linkFunctions (fun i => if i = 0 then fixup else rtFixup) 2 emit.buf.slice
      ok (linked.val, out.safepoint_pcs.val)
    | _, _ => fail .arrayOutOfBounds
  | _, _, _ => fail .assertionFailure

section Emitted

attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok
attribute [local cbv_opaque] Aeneas.Std.loop Aeneas.Std.bind Aeneas.Std.Result.ok Aeneas.Std.Result.fail

open Lean Meta Sym.Simp in
cbv_simproc ↓ resolveNifFixtureWidth (System.Platform.numBits) := fun e => do
  for decl in ← getLCtx do
    if !decl.isImplementationDetail then
      for width in [32, 64] do
        let value := mkNatLit width
        if ← isDefEq decl.type (mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) e value) then
          return .step value decl.toExpr (contextDependent := true)
  return .rfl

attribute [local cbv_opaque] System.Platform.numBits

@[local cbv_eval] private theorem usizeMax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
  simp [Usize.max, Usize.numBits]
@[local cbv_eval] private theorem u32Max : U32.max = 4294967295 := by scalar_tac
@[local cbv_eval] private theorem scalarMax (ty : UScalarTy) : UScalar.max ty = 2 ^ ty.numBits - 1 := by
  simp [UScalar.max]
@[local cbv_eval] private theorem scalarSize (ty : UScalarTy) : UScalar.size ty = 2 ^ ty.numBits := by
  simp [UScalar.size]
@[local cbv_eval] private theorem intMax (ty : IScalarTy) : IScalar.max ty = 2 ^ (ty.numBits - 1) - 1 := by
  simp [IScalar.max]
@[local cbv_eval] private theorem intMin (ty : IScalarTy) : IScalar.min ty = -(2 ^ (ty.numBits - 1)) := by
  simp [IScalar.min]

set_option maxHeartbeats 16000000 in
theorem x86_nif_emitted : emitX86Nif = ok (x86NifBytes, [5#u32, 37#u32]) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

set_option maxHeartbeats 16000000 in
theorem a64_nif_emitted : emitA64Nif = ok (a64NifBytes, [4#u32, 44#u32]) := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end Emitted

private def callerId : Nat := 20
private def loaderId : Nat := 21
private def atoms : CallerSensitiveAtoms := ⟨3, 4⟩
private def nifArgs : List FullVal := [.nil, .atom 5]
private def helperPc : Nat := 256
private def ctx : BitVec 64 := 4096
private def savedPcOffset : BitVec 64 := BitVec.ofInt 64 abi.CTX_OFF_SAVED_PC.val

private def contextMem : Memory :=
  ((Memory.write64 (fun _ => 0) (ctx + 24) 8192).write64 (ctx + 104) 0x1B).write64 (ctx + 112) 0x14B

private def x86Entry : X86St :=
  { pc := 0, r := fun r =>
      if r = 15 ∨ r = 7 then ctx else if r = 4 then 16384
      else if r = 6 then 0xCB else if r = 2 then 0x10B else if r = 1 then 2 else 0,
    flags := ⟨false, false, false, false, none⟩, mem := contextMem }

private def a64Entry : A64St :=
  { pc := 0, x := fun r =>
      if r = 28 ∨ r = 0 then ctx else if r = 1 then 0xCB
      else if r = 2 then 0x10B else if r = 3 then 2 else 0,
    sp := 16384, nzcv := ⟨false, false, false, false⟩, mem := contextMem }

/-- This is the RIP-relative form omitted by the local x86 block semantics.
The fixture fetches its full seven-byte encoding and sign-extends the disp32. -/
private def x86NativeLTS (code : List U8) : LTS where
  St := X86St
  step s e t := (x86LTS code).step s e t ∨
    ∃ disp : BitVec 32, e = none ∧
      X86BytesAt code s.pc ([0x4C#u8, 0x8D#u8, 0x1D#u8] ++ le32 disp) ∧
      t = (s.write 11 (BitVec.ofNat 64 (s.pc + 7) + disp.signExtend 64)).adv 7
  final _ _ := False

private theorem concreteBytes {code : List U8} {pc : Nat} {bytes : List U8}
    (h : code.take pc ++ bytes ++ code.drop (pc + bytes.length) = code)
    (hlen : (code.take pc).length = pc) : X86BytesAt code pc bytes :=
  ⟨code.take pc, code.drop (pc + bytes.length), h.symm, hlen⟩

private theorem x86Ordinary {code s t} (step : (x86LTS code).step s none t) :
    (x86NativeLTS code).step s none t := Or.inl step

private def x86Callee : X86St := x86Entry.call 5 6

private def x86Store (s : X86St) (n : Nat) (r : BitVec 4) (off : BitVec 32) : X86St :=
  ({ s with mem := s.mem.write64 (s.addr 15 off) (s.r r.toNat) }).adv n

private def x86Stores : X86St :=
  x86Store (x86Store (x86Store x86Callee 3 13 0) 4 14 32) 4 4 88

private def x86Lea : X86St := (x86Stores.write 11 37).adv 7
private def x86Saved : X86St := x86Store x86Lea 4 11 80
private def x86Os : X86St := (x86Saved.write 4 (x86Saved.mem.read64 (x86Saved.addr 15 24))).adv 4
private def x86Helper : X86St := x86Os.call 5 helperPc

private theorem x86Direct : (x86NativeLTS x86NifBytes).step x86Entry none x86Callee :=
  .inl (x86_linked_transfer x86Entry 1#u32 6#u32 true (by decide) (by decide)
    (concreteBytes (by decide) (by decide)))

set_option maxHeartbeats 1000000 in
private theorem x86HelperRun : Star (x86NativeLTS x86NifBytes) x86Callee [] x86Helper := by
  refine .step (x86Ordinary (x86_step (s := x86Callee) (bs := [0x4D#u8, 0x89#u8, 0x2F#u8])
    (concreteBytes (by decide) (by decide)) rfl (ExecX86.store64 (r := 13) (b := 15) (off := 0)))) ?_
  refine .step (x86Ordinary (x86_step (s := x86Store x86Callee 3 13 0)
    (bs := [0x4D#u8, 0x89#u8, 0x77#u8, 0x20#u8])
    (concreteBytes (by decide) (by decide)) rfl (ExecX86.store64 (r := 14) (b := 15) (off := 32)))) ?_
  refine .step (x86Ordinary (x86_step (s := x86Store (x86Store x86Callee 3 13 0) 4 14 32)
    (bs := [0x49#u8, 0x89#u8, 0x67#u8, 0x58#u8])
    (concreteBytes (by decide) (by decide)) rfl (ExecX86.store64 (r := 4) (b := 15) (off := 88)))) ?_
  have lea : (x86NativeLTS x86NifBytes).step x86Stores none x86Lea :=
    .inr ⟨13, rfl, concreteBytes (by decide) (by decide), rfl⟩
  refine .step lea ?_
  refine .step (x86Ordinary (x86_step (s := x86Lea) (bs := [0x4D#u8, 0x89#u8, 0x5F#u8, 0x50#u8])
    (concreteBytes (by decide) (by decide)) rfl (ExecX86.store64 (r := 11) (b := 15) (off := 80)))) ?_
  refine .step (x86Ordinary (x86_step (s := x86Saved) (bs := [0x49#u8, 0x8B#u8, 0x67#u8, 0x18#u8])
    (concreteBytes (by decide) (by decide)) rfl (ExecX86.load64 (d := 4) (b := 15) (off := 24)))) ?_
  have call := x86_linked_transfer (code := x86NifBytes) x86Os 33#u32 256#u32 true
    (by decide) (by decide) (concreteBytes (by decide) (by decide))
  exact .step (x86Ordinary call) (.refl _)

private def a64Callee : A64St := { a64Entry.wz 30 4 with pc := 8 }
private def a64Store (s : A64St) (r : A64.Reg) (off : BitVec 64) : A64St :=
  (s.transfer64 false r (s.x 28 + off)).adv
private def a64Heap : A64St := a64Store a64Callee 26 0
private def a64Reds : A64St := a64Store a64Heap 27 32
private def a64Sp : A64St := (a64Reds.wsp 16 a64Reds.sp).adv
private def a64Anchor : A64St := a64Store a64Sp 16 88
private def a64Adr : A64St := (a64Anchor.wz 16 44).adv
private def a64Saved : A64St := a64Store a64Adr 16 80
private def a64Os : A64St := (a64Saved.transfer64 true 16 (a64Saved.x 28 + 24)).adv
private def a64Switched : A64St := (a64Os.wsp 31 (a64Os.x 16)).adv
private def a64Helper : A64St := { a64Switched.wz 30 44 with pc := helperPc }

private theorem a64Direct : (a64NativeLTS (fetch32 a64NifBytes)).step a64Entry none a64Callee :=
  ⟨rfl, .isa (w := 0x94000002) rfl rfl (ExecA64.branchLink rfl)⟩

set_option maxHeartbeats 1000000 in
private theorem a64HelperRun : Star (a64NativeLTS (fetch32 a64NifBytes)) a64Callee [] a64Helper := by
  have heap : A64NativeStep (fetch32 a64NifBytes) a64Callee a64Heap :=
    .isa (w := 0xF900039A) rfl rfl ExecA64.ldStImm
  have reds : A64NativeStep (fetch32 a64NifBytes) a64Heap a64Reds :=
    .isa (w := 0xF900139B) rfl rfl ExecA64.ldStImm
  have sp : A64NativeStep (fetch32 a64NifBytes) a64Reds a64Sp :=
    .isa (w := 0x910003F0) rfl rfl ExecA64.addSubImm
  have anchor : A64NativeStep (fetch32 a64NifBytes) a64Sp a64Anchor :=
    .isa (w := 0xF9002F90) rfl rfl ExecA64.ldStImm
  have adr : A64NativeStep (fetch32 a64NifBytes) a64Anchor a64Adr :=
    .adr (w := 0x100000B0) rfl rfl
  have save : A64NativeStep (fetch32 a64NifBytes) a64Adr a64Saved :=
    .isa (w := 0xF9002B90) rfl rfl ExecA64.ldStImm
  have os : A64NativeStep (fetch32 a64NifBytes) a64Saved a64Os :=
    .isa (w := 0xF9400F90) rfl rfl ExecA64.ldStImm
  have switch : A64NativeStep (fetch32 a64NifBytes) a64Os a64Switched :=
    .isa (w := 0x9100021F) rfl rfl ExecA64.addSubImm
  have call : A64NativeStep (fetch32 a64NifBytes) a64Switched a64Helper :=
    .isa (w := 0x94000036) rfl rfl (ExecA64.branchLink rfl)
  refine .step heap.asStep (.step reds.asStep (.step sp.asStep (.step anchor.asStep ?_)))
  exact .step adr.asStep (.step save.asStep (.step os.asStep
    (.step switch.asStep (.step call.asStep (.refl _)))))


private def rows (callee callerRet helperRet : U32) : PclnTable :=
  #[⟨0#u32, 20#u32, 22#u32, 0#u16, 0#u32, (-1)#i32⟩,
    ⟨callerRet, 20#u32, 22#u32, 0#u16, 1#u32, (-1)#i32⟩,
    ⟨callee, 21#u32, 23#u32, 0#u16, 0#u32, (-1)#i32⟩,
    ⟨helperRet, 21#u32, 23#u32, 0#u16, 2#u32, (-1)#i32⟩]

private def x86Rows := rows 6#u32 5#u32 37#u32
private def a64Rows := rows 8#u32 4#u32 44#u32

private def savedPc {S : Type} (mem : S → Memory) (s : S) : Nat :=
  (mem s |>.read64 (ctx + savedPcOffset)).toNat

private def isNifInput (mem : Memory) (ctxArg m f arity : BitVec 64) : Prop :=
  ctxArg = ctx ∧ m = 0xCB ∧ f = 0x10B ∧ arity = 2 ∧
    mem.read64 (ctx + 104) = 0x1B ∧ mem.read64 (ctx + 112) = 0x14B

instance (mem : Memory) (ctxArg m f arity : BitVec 64) :
    Decidable (isNifInput mem ctxArg m f arity) := by unfold isNifInput; infer_instance

/-- The fixture observes the actual saved-PC word at the runtime entry.
The total definingModule projection is used only after successful lookup. -/
private def nativeAbi {S : Type} (pcln : PclnTable) (textSize : Nat)
    (pc : S → Nat) (mem : S → Memory) (ffi : S → BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
    (resume : S → S) : EventABI S Nat where
  definingModule s := (moduleAtPc pcln 0 textSize (savedPc mem s)).getD 0
  bifAt s := do
    let _ ← moduleAtPc pcln 0 textSize (savedPc mem s)
    let (ctxArg, m, f, arity) := ffi s
    if pc s = helperPc ∧ isNifInput (mem s) ctxArg m f arity then
      some ⟨atoms.erlang, atoms.loadNif, nifArgs⟩
    else none
  resumeBif s result t := result = .returned (.atom 7) ∧ t = resume s
  gcAt _ _ _ := False
  exitAt _ _ := False
  returnAt _ _ := False
  otherEvent _ _ _ _ _ := False

private def resumedX86 (s : X86St) : X86St :=
  let next := (s.write 0 512).write 4 (s.r 4 + 8)
  { next with pc := savedPc X86St.mem s, mem := s.mem.write64 (ctx + 104) 0x1CB }

private def resumedA64 (s : A64St) : A64St :=
  { s.wz 0 512 with pc := savedPc A64St.mem s, mem := s.mem.write64 (ctx + 104) 0x1CB }

private def x86Abi := nativeAbi x86Rows x86NifBytes.length X86St.pc X86St.mem
  (fun s => (s.r 7, s.r 6, s.r 2, s.r 1)) resumedX86
private def a64Abi := nativeAbi a64Rows a64NifBytes.length A64St.pc A64St.mem
  (fun s => (s.x 0, s.x 1, s.x 2, s.x 3)) resumedA64

private def runtime : Runtime Nat where
  atoms := atoms
  tryClauseAtom := 8
  exceptionExitAtom := 9
  infinityAtom := 10
  timeoutValueAtom := 11
  allAtom := 12
  invokeBif _ request :=
    let owner := request.callerMod.getD 0
    (.returned (.atom (if owner = loaderId then 7 else 6)), owner)
  send world _ _ _ := (.returned .nil, world)
  wait world _ _ := (.blocked, world)

private def nifEvent : Event :=
  .evBif (some loaderId) atoms.erlang atoms.loadNif nifArgs (.returned (.atom 7))

private def sourceProgram : FullSsa.Program where
  blocks m :=
    if m = callerId then #[.control (.callImport loaderId 23 [] (.keep 0))]
    else if m = loaderId then #[.control (.callImport atoms.erlang atoms.loadNif
      [.constant .nil, .constant (.atom 5)] (.keep 0))]
    else #[]
  exports m f a :=
    if m = loaderId ∧ f = 23 ∧ a = 0 then .function 0
    else if m = atoms.erlang ∧ f = atoms.loadNif ∧ a = 2 then .builtin else .undefined

private def sourceEntry : FullMachine.State Nat :=
  FullMachine.State.initial ⟨callerId, 0⟩ ⟨⟨0, 0, 1, 0⟩, 4000, #[], {}, 0⟩

private def sourceCallee : FullMachine.State Nat :=
  ⟨⟨⟨loaderId, 0⟩, fun _ => none, [], none⟩,
    [⟨sourceEntry.advance.frame, 0, none⟩], { sourceEntry.process with reds := 3999 }⟩

private def sourceResumed : FullMachine.State Nat :=
  { sourceCallee.advance with
    process := { sourceCallee.process with reds := 3998, world := loaderId },
    frame := { sourceCallee.advance.frame with regs := fun r => if 0 = r then some (.atom 7) else none } }

private def placement : SsaToMach.FullTrace.Placement where
  place _ n := .slot n
  slot _ l := match l with | .slot n => some n | _ => none
  recover _ _ := rfl

private theorem source_call :
    SsaToMach.FullTrace.step runtime sourceProgram placement sourceEntry = .next [] sourceCallee := by
  rw [SsaToMach.FullTrace.step_correct]
  rfl

private theorem source_nif :
    SsaToMach.FullTrace.step runtime sourceProgram placement sourceCallee =
      .next [nifEvent] sourceResumed := by
  rw [SsaToMach.FullTrace.step_correct]
  rfl

private inductive FixtureGroup {S : Type} (entry callee resumed : EventState S Nat) :
    EventState S Nat → Trace → EventState S Nat → Prop where
  | call : FixtureGroup entry callee resumed entry [] callee
  | invoke : FixtureGroup entry callee resumed callee [nifEvent] resumed

private def noStops {S : Type} : EventState S Nat → Trace → Final → Prop := fun _ _ _ => False

private theorem fixtureTrace {I : LTS} {abi : EventABI I.St Nat} {reds : RedsBackend I.St}
    (entry callee resumed : EventState I.St Nat)
    (entryCallee : entry ≠ callee) (entryResumed : entry ≠ resumed) (calleeResumed : callee ≠ resumed)
    (call : EventPath (EventEdge I abi runtime reds (fun _ => none)) entry [] callee)
    (nif : EventPath (EventEdge I abi runtime reds (fun _ => none)) callee [nifEvent] resumed) :
    SelectedTrace (FixtureGroup entry callee resumed) noStops entry [nifEvent] ∧
      ExternalTraceRefines (SelectedTrace (FixtureGroup entry callee resumed) noStops entry)
        (executionTraces runtime sourceProgram sourceEntry) := by
  let selected : TraceSelection I abi runtime reds (fun _ => none)
      (SsaToMach.FullTrace.step runtime sourceProgram placement) :=
    { represents := fun s n =>
        (s = sourceEntry ∧ n = entry) ∨ (s = sourceCallee ∧ n = callee) ∨
          (s = sourceResumed ∧ n = resumed)
      group := FixtureGroup entry callee resumed
      stops := noStops
      groupPath := by intro _ _ _ h; cases h <;> assumption
      stopPath := by intro _ _ _ h; exact h.elim
      step := by
        intro src _ _ _ related group
        cases group with
        | call =>
          rcases related with ⟨rfl, _⟩ | ⟨_, same⟩ | ⟨_, same⟩
          · exact ⟨sourceCallee, [], source_call, .inr (.inl ⟨rfl, rfl⟩), rfl⟩
          · exact (entryCallee same).elim
          · exact (entryResumed same).elim
        | invoke =>
          rcases related with ⟨_, same⟩ | ⟨rfl, _⟩ | ⟨_, same⟩
          · exact (entryCallee same.symm).elim
          · exact ⟨sourceResumed, [nifEvent], source_nif, .inr (.inr ⟨rfl, rfl⟩), rfl⟩
          · exact (calleeResumed same).elim
      finish := by intro _ _ _ _ _ h; exact h.elim }
  exact ⟨SelectedTrace.step FixtureGroup.call (SelectedTrace.step FixtureGroup.invoke (.empty _)),
    selected_backend_trace selected (.inl ⟨rfl, rfl⟩)⟩

private theorem instructionsToEvents {I : LTS} {abi : EventABI I.St Nat}
    {reds : RedsBackend I.St} {s t : I.St} (run : Star I s [] t) :
    EventPath (EventEdge I abi runtime reds (fun _ => none)) ⟨s, 0⟩ [] ⟨t, 0⟩ := by
  generalize h : ([] : List Spec.Mach.Obs) = trace at run
  induction run with
  | refl => exact .refl _
  | @step _ _ _ e tr step _ ih =>
    cases e with
    | none => exact .step (.instruction rfl step) (ih h)
    | some _ => simp at h

private theorem nativeNifEdge {I : LTS} {abi : EventABI I.St Nat} {reds : RedsBackend I.St}
    {s t : I.St} (owner : abi.definingModule s = loaderId)
    (entry : abi.bifAt s = some ⟨atoms.erlang, atoms.loadNif, nifArgs⟩)
    (resume : abi.resumeBif s (.returned (.atom 7)) t) :
    EventEdge I abi runtime reds (fun _ => none) ⟨s, 0⟩ [nifEvent] ⟨t, loaderId⟩ := by
  have h := native_load_nif_event (I := I) (abi := abi) (runtime := runtime)
    (reds := reds) (costs := fun _ => none) (world := 0) (path := .nil) (info := .atom 5)
    entry (by simpa [owner, runtime, nifArgs] using resume)
  simpa [nifEvent, runtime, owner, nifArgs] using h

private theorem nativeAbi_call {S : Type} {pcln : PclnTable} {textSize : Nat}
    {pc : S → Nat} {mem : S → Memory} {ffi : S → BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64}
    {resume : S → S} {s : S} {owner : Nat}
    (origin : moduleAtPc pcln 0 textSize (savedPc mem s) = some owner)
    (atEntry : pc s = helperPc ∧ isNifInput (mem s) (ffi s).1 (ffi s).2.1 (ffi s).2.2.1 (ffi s).2.2.2) :
    (nativeAbi pcln textSize pc mem ffi resume).bifAt s =
      some ⟨atoms.erlang, atoms.loadNif, nifArgs⟩ := by
  unfold nativeAbi
  dsimp only
  rw [origin]
  change (if _ then _ else _) = _
  rw [ite_eq_left atEntry]

private theorem x86_saved_pc : savedPc X86St.mem x86Helper = 37 := by
  simp only [savedPc, savedPcOffset, abi.CTX_OFF_SAVED_PC]
  decide +kernel

private theorem a64_saved_pc : savedPc A64St.mem a64Helper = 44 := by
  simp only [savedPc, savedPcOffset, abi.CTX_OFF_SAVED_PC]
  decide +kernel

section Pcln
attribute [local cbv_eval] partitionFrom.eq_1
attribute [local cbv_opaque] partitionFrom

private theorem x86_module : moduleAtPc x86Rows 0 x86NifBytes.length 37 = some loaderId := by cbv
private theorem a64_module : moduleAtPc a64Rows 0 a64NifBytes.length 44 = some loaderId := by cbv

end Pcln

/-- The x86 CALL crosses from module 20 into module 21. The helper reads the
return PC stored by the callee's actual RIP-relative LEA and store. -/
theorem x86_native_load_nif_provenance :
    emitX86Nif = ok (x86NifBytes, [5#u32, 37#u32]) ∧
    savedPc X86St.mem x86Helper = 37 ∧
    moduleAtPc x86Rows 0 x86NifBytes.length 37 = some loaderId ∧
    let group := FixtureGroup ⟨x86Entry, 0⟩ ⟨x86Callee, 0⟩ ⟨resumedX86 x86Helper, loaderId⟩
    SelectedTrace group noStops ⟨x86Entry, 0⟩ [nifEvent] ∧
      ExternalTraceRefines (SelectedTrace group noStops ⟨x86Entry, 0⟩)
        (executionTraces runtime sourceProgram sourceEntry) := by
  refine ⟨x86_nif_emitted, x86_saved_pc, x86_module, ?_⟩
  let reds := x86RedsBackend x86NifBytes
  let I := x86NativeLTS x86NifBytes
  have owner : x86Abi.definingModule x86Helper = loaderId := by
    change (moduleAtPc x86Rows 0 x86NifBytes.length (savedPc X86St.mem x86Helper)).getD 0 = loaderId
    rw [x86_saved_pc, x86_module]
    rfl
  have call := instructionsToEvents (abi := x86Abi) (reds := reds) (Star.single x86Direct)
  have helper := instructionsToEvents (abi := x86Abi) (reds := reds) x86HelperRun
  have ready : x86Abi.bifAt x86Helper = some ⟨atoms.erlang, atoms.loadNif, nifArgs⟩ := by
    apply nativeAbi_call (owner := loaderId)
    · rw [x86_saved_pc]
      exact x86_module
    · exact ⟨rfl, by decide +kernel⟩
  have invoke := nativeNifEdge (I := I) (reds := reds) owner ready
    (show x86Abi.resumeBif x86Helper (.returned (.atom 7)) (resumedX86 x86Helper) from ⟨rfl, rfl⟩)
  refine fixtureTrace _ _ _ ?_ ?_ ?_ call
    (helper.trans (.step invoke (.refl _)))
  · intro eq
    have := congrArg (fun n : EventState X86St Nat => n.cpu.pc) eq
    change 0 = 6 at this
    omega
  · intro eq
    have := congrArg (fun n : EventState X86St Nat => n.world) eq
    change 0 = 21 at this
    omega
  · intro eq
    have := congrArg (fun n : EventState X86St Nat => n.world) eq
    change 0 = 21 at this
    omega

/-- AArch64 BL enters module 21. The helper reads the PC written by ADR and
STR in the callee, independently of the link register of the outer call. -/
theorem a64_native_load_nif_provenance :
    emitA64Nif = ok (a64NifBytes, [4#u32, 44#u32]) ∧
    savedPc A64St.mem a64Helper = 44 ∧
    moduleAtPc a64Rows 0 a64NifBytes.length 44 = some loaderId ∧
    let group := FixtureGroup ⟨a64Entry, 0⟩ ⟨a64Callee, 0⟩ ⟨resumedA64 a64Helper, loaderId⟩
    SelectedTrace group noStops ⟨a64Entry, 0⟩ [nifEvent] ∧
      ExternalTraceRefines (SelectedTrace group noStops ⟨a64Entry, 0⟩)
        (executionTraces runtime sourceProgram sourceEntry) := by
  refine ⟨a64_nif_emitted, a64_saved_pc, a64_module, ?_⟩
  let reds := a64RedsBackend a64NifBytes
  let I := a64NativeLTS (fetch32 a64NifBytes)
  have owner : a64Abi.definingModule a64Helper = loaderId := by
    change (moduleAtPc a64Rows 0 a64NifBytes.length (savedPc A64St.mem a64Helper)).getD 0 = loaderId
    rw [a64_saved_pc, a64_module]
    rfl
  have call := instructionsToEvents (abi := a64Abi) (reds := reds) (Star.single a64Direct)
  have helper := instructionsToEvents (abi := a64Abi) (reds := reds) a64HelperRun
  have ready : a64Abi.bifAt a64Helper = some ⟨atoms.erlang, atoms.loadNif, nifArgs⟩ := by
    apply nativeAbi_call (owner := loaderId)
    · rw [a64_saved_pc]
      exact a64_module
    · exact ⟨rfl, by decide +kernel⟩
  have invoke := nativeNifEdge (I := I) (reds := reds) owner ready
    (show a64Abi.resumeBif a64Helper (.returned (.atom 7)) (resumedA64 a64Helper) from ⟨rfl, rfl⟩)
  refine fixtureTrace _ _ _ ?_ ?_ ?_ call
    (helper.trans (.step invoke (.refl _)))
  · intro eq
    have := congrArg (fun n : EventState A64St Nat => n.cpu.pc) eq
    change 0 = 8 at this
    omega
  · intro eq
    have := congrArg (fun n : EventState A64St Nat => n.world) eq
    change 0 = 21 at this
    omega
  · intro eq
    have := congrArg (fun n : EventState A64St Nat => n.world) eq
    change 0 = 21 at this
    omega

end BeamcProofs.Sim.EndToEnd
