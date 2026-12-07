/- Two function-level programs run on the bytes produced by the extracted
emitters and function relocation patch. -/
import BeamcProofs.Sim.MachToIsa.FunctionFixup
import BeamcProofs.Sim.MachToIsa.X86BlockFloat
import BeamcProofs.Sim.MachToIsa.SpillReadWrite
import BeamcProofs.EncodeX86.SetCC

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Sim.EndToEnd

open beamc_core Spec
open Spec.Mach (Star)

private def directOps : Slice mach.MachOp := Slice.from [
  .CallFunc 1#u32 0#u32, .AluRI .Add 0#u8 1#i32, .Ret, .MovRI 0#u8 41#u64, .Ret] (by scalar_tac)

private def compareOps : Slice mach.MachOp := Slice.from [
  .TailJmpFunc 1#u32, .Ret, .FloatCmp 32#u8 33#u8, .SetCC .Ult 0#u8, .Ret] (by scalar_tac)

private def linkedX86 (ops : Slice mach.MachOp) (entries : Array U32) (safepoints : Usize) :
    Result (List U8) := do
  let (out, emit) ← encode.x86_64.emit_ops ⟨alloc.vec.Vec.new _⟩ ops 0#u32 safepoints 0#u32
  match out.bad, out.func_fixups.val with
  | false, [site] =>
    match x86ResolveFunction entries site with
    | some fixup =>
      let linked ← linkFunctions (fun _ => fixup) 1 emit.buf.slice
      ok linked.val
    | none => fail .arrayOutOfBounds
  | _, _ => fail .assertionFailure

private def linkedA64 (ops : Slice mach.MachOp) (entries : Array U32) (safepoints : Usize) :
    Result (List U8) := do
  let (out, emit) ← encode.aarch64.emit_ops ⟨alloc.vec.Vec.new _⟩ ops 0#u32 safepoints 0#u32
  match out.bad, out.func_fixups.val with
  | false, [site] =>
    let resolved ← a64ResolveFunction entries emit.buf.slice site
    match resolved with
    | some fixup =>
      let linked ← linkFunctions (fun _ => fixup) 1 emit.buf.slice
      ok linked.val
    | none => fail .arrayOutOfBounds
  | _, _ => fail .assertionFailure

private def directX86 : List U8 :=
  [232#u8, 5#u8, 0#u8, 0#u8, 0#u8, 72#u8, 131#u8, 192#u8, 1#u8, 195#u8, 184#u8, 41#u8, 0#u8, 0#u8, 0#u8, 195#u8]

private def directA64 : List U8 :=
  [3#u8, 0#u8, 0#u8, 148#u8, 0#u8, 4#u8, 0#u8, 177#u8, 192#u8, 3#u8, 95#u8, 214#u8, 32#u8, 5#u8, 128#u8, 210#u8, 192#u8, 3#u8, 95#u8, 214#u8]

private def compareX86 : List U8 :=
  [233#u8, 1#u8, 0#u8, 0#u8, 0#u8, 195#u8, 102#u8, 15#u8, 46#u8, 193#u8, 15#u8, 146#u8, 192#u8, 72#u8, 15#u8, 182#u8, 192#u8, 195#u8]

private def compareA64 : List U8 :=
  [2#u8, 0#u8, 0#u8, 20#u8, 192#u8, 3#u8, 95#u8, 214#u8, 0#u8, 32#u8, 97#u8, 30#u8, 224#u8, 39#u8, 159#u8, 154#u8, 192#u8, 3#u8, 95#u8, 214#u8]

section Emitted

attribute [local cbv_eval] Aeneas.Std.loop.eq_1 Aeneas.Std.bind_ok
attribute [local cbv_opaque] Aeneas.Std.loop Aeneas.Std.bind Aeneas.Std.Result.ok Aeneas.Std.Result.fail

/- The small fixture addresses fit both values of Lean's platform width.
Normalize under either hypothesis without assuming a platform axiom. -/
open Lean Meta Sym.Simp in
cbv_simproc ↓ resolveFixtureWidth (System.Platform.numBits) := fun e => do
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
@[local cbv_eval] private theorem intMin (ty : IScalarTy) : IScalar.min ty = -2 ^ (ty.numBits - 1) := by
  simp [IScalar.min]

set_option maxHeartbeats 16000000 in
private theorem directX86_emitted : linkedX86 directOps #[0#u32, 10#u32] 1#usize = ok directX86 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

set_option maxHeartbeats 16000000 in
private theorem directA64_emitted : linkedA64 directOps #[0#u32, 12#u32] 1#usize = ok directA64 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

set_option maxHeartbeats 16000000 in
private theorem compareX86_emitted : linkedX86 compareOps #[0#u32, 6#u32] 0#usize = ok compareX86 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

set_option maxHeartbeats 16000000 in
private theorem compareA64_emitted : linkedA64 compareOps #[0#u32, 8#u32] 0#usize = ok compareA64 := by
  rcases System.Platform.numBits_eq with h | h <;> cbv

end Emitted

set_option maxHeartbeats 1000000

private def x86Entry : X86St :=
  { pc := 0, r := fun r => if r = 4 then 256 else 0,
    flags := ⟨false, false, false, false, none⟩ }

private def a64Entry : A64St :=
  { pc := 0, x := fun _ => 0, sp := 256, nzcv := ⟨false, false, false, false⟩ }

private def compareInputs (r : Nat) : BitVec 64 :=
  if r = 32 then 0x3FF0000000000000 else if r = 33 then 0x4000000000000000 else 0

private def x86CompareEntry : X86St :=
  { x86Entry with
    r := Function.update compareInputs 4 256
    mem := Memory.write64 (fun _ => 0) 256 200 }

private def a64CompareEntry : A64St :=
  { a64Entry with x := Function.update compareInputs 30 200 }

private theorem concrete_bytes {code : List U8} {pc : Nat} {bytes : List U8}
    (h : code.take pc ++ bytes ++ code.drop (pc + bytes.length) = code)
    (hlen : (code.take pc).length = pc) : X86BytesAt code pc bytes :=
  ⟨code.take pc, code.drop (pc + bytes.length), h.symm, hlen⟩

/-- CALL pushes RIP 5. The callee writes 41 and RET resumes at RIP 5, where
the caller increments the callee result. -/
theorem linked_x86_call_returns :
    ∃ code finish, linkedX86 directOps #[0#u32, 10#u32] 1#usize = ok code ∧
      Star (x86LTS code) x86Entry [] finish ∧ finish.pc = 9 ∧ finish.r 0 = 42 ∧ finish.r 4 = 256 := by
  let callee := x86Entry.call 5 10
  let result := (callee.write 0 41).adv 5
  let resumed := result.ret
  let finish := (resumed.alu .Add 0 1).adv 4
  refine ⟨directX86, finish, directX86_emitted, ?_, ?_, ?_, ?_⟩
  · have call : (x86LTS directX86).step x86Entry none callee :=
      x86_linked_transfer x86Entry 1#u32 10#u32 true (by decide) (by decide) (concrete_bytes (by decide) (by decide))
    have constant : (x86LTS directX86).step callee none result := by
      refine x86_step (bs := [184#u8, 41#u8, 0#u8, 0#u8, 0#u8]) (concrete_bytes (by decide) (by decide)) ?_
        (ExecX86.movRI (i := ⟨0, false, [184], 0, none, [41, 0, 0, 0]⟩) rfl ?_)
      · rfl
      · rfl
    have ret : (x86LTS directX86).step result none resumed :=
      x86_step (bs := [195#u8]) (concrete_bytes (by decide) (by decide)) rfl ExecX86.ret
    have add : (x86LTS directX86).step resumed none finish :=
      x86_step (bs := [72#u8, 131#u8, 192#u8, 1#u8]) (concrete_bytes (by decide) (by decide)) rfl
        (ExecX86.aluRI (op := .Add) (by intro impossible; cases impossible) rfl)
    exact .step call (.step constant (.step ret (.step add (.refl _))))
  all_goals decide

/-- BL writes x30 = 4. RET reads x30 and the caller increments the callee
result on the instruction after BL. -/
theorem linked_a64_call_returns :
    ∃ code finish, linkedA64 directOps #[0#u32, 12#u32] 1#usize = ok code ∧
      Star (a64LTS code) a64Entry [] finish ∧ finish.pc = 8 ∧ finish.x 0 = 42 ∧ finish.sp = 256 := by
  let callee := { a64Entry.wz 30 4 with pc := 12 }
  let result := (callee.wz 0 41).adv
  let resumed := { result with pc := (result.x 30).toNat }
  let finish := ((resumed.wz 0 (resumed.rsp 0 + 1)).setF (addFlags (resumed.rsp 0) 1)).adv
  refine ⟨directA64, finish, directA64_emitted, ?_, ?_, ?_, ?_⟩
  · have call : (a64LTS directA64).step a64Entry none callee :=
      a64_linked_transfer a64Entry 0x94000003 true 3 12 rfl rfl rfl
    have constant : (a64LTS directA64).step callee none result :=
      a64_step (w := 0xD2800520) (i := .movWide 2 0 41 0) rfl rfl
        (ExecA64.movWide (y := 41) (.inl ⟨rfl, rfl⟩))
    have ret : (a64LTS directA64).step result none resumed :=
      a64_step (w := 0xD65F03C0) rfl rfl ExecA64.ret
    have add : (a64LTS directA64).step resumed none finish :=
      a64_step (w := 0xB1000400) rfl rfl (ExecA64.addSubImm (sub := false) (flags := true)
        (lsl := false) (rd := 0) (rn := 0) (imm12 := 1))
    exact .step call (.step constant (.step ret (.step add (.refl _))))
  all_goals decide

/-- The tail JMP preserves the incoming return address. UCOMISD and SETB
turn the ordered comparison of 1.0 and 2.0 into RAX = 1 before RET. -/
theorem linked_x86_tail_float_compare :
    ∃ code finish, linkedX86 compareOps #[0#u32, 6#u32] 0#usize = ok code ∧
      Star (x86LTS code) x86CompareEntry [] finish ∧ finish.pc = 200 ∧ finish.r 0 = 1 := by
  let callee := { x86CompareEntry with pc := 6 }
  let compared := ({ callee with flags := x86FloatFlags .less }).adv 4
  let byte := (compared.writeLow8 0 1).adv 3
  let result := (byte.write 0 1).adv 4
  let finish := { result.write 4 (result.r 4 + 8) with pc := 200 }
  refine ⟨compareX86, finish, compareX86_emitted, ?_, rfl, rfl⟩
  have jump : (x86LTS compareX86).step x86CompareEntry none callee :=
    x86_linked_transfer x86CompareEntry 1#u32 6#u32 false (by decide) (by decide)
      (concrete_bytes (by decide) (by decide))
  have order : F64.compareWords (callee.xmm 0) (callee.xmm 1) = .less := by decide
  have cmp : (x86LTS compareX86).step callee none compared := by
    have h := x86_step (code := compareX86) (bs := [102#u8, 15#u8, 46#u8, 193#u8])
      (concrete_bytes (pc := 6) (by decide) (by decide)) rfl
      (ExecX86.ucomisd (n := 4) (s := callee) (a := 0) (b := 1))
    simpa only [order, compared] using h
  have cc : x86CondHolds compared.flags 2 = some true :=
    x86_float_condition (c := .Ult) (show F64.Comparison.less.condition .Ult = some true from rfl)
  have set : (x86LTS compareX86).step compared none byte :=
    x86_step (bs := [15#u8, 146#u8, 192#u8]) (concrete_bytes (pc := 10) (by decide) (by decide)) rfl
      (ExecX86.setCC (n := 3) (cc := 2) (d := 0) (by decide) (by decide) cc)
  have low : ((byte.r (0 : BitVec 4).toNat).setWidth 8).setWidth 64 = 1 := by decide
  have widen : (x86LTS compareX86).step byte none result := by
    have h := x86_step (code := compareX86) (bs := [72#u8, 15#u8, 182#u8, 192#u8])
      (concrete_bytes (pc := 13) (by decide) (by decide)) rfl
      (ExecX86.movzx8 (n := 4) (s := byte) (d := 0) (r := 0))
    simpa only [low, result] using h
  have saved : result.mem.read64 (result.r 4) = 200 :=
    Memory.read64_write64_same (fun _ => 0) 256 200
  have returnState : result.ret = finish := by
    unfold X86St.ret
    rw [saved]
    rfl
  have ret : (x86LTS compareX86).step result none finish := returnState ▸
    x86_step (bs := [195#u8]) (concrete_bytes (pc := 17) (by decide) (by decide)) rfl ExecX86.ret
  exact .step jump (.step cmp (.step set (.step widen (.step ret (.refl _)))))

/-- The tail B leaves x30 intact. FCMP and CSET produce x0 = 1 for the same
ordered comparison, and RET transfers to the saved caller PC. -/
theorem linked_a64_tail_float_compare :
    ∃ code finish, linkedA64 compareOps #[0#u32, 8#u32] 0#usize = ok code ∧
      Star (a64LTS code) a64CompareEntry [] finish ∧ finish.pc = 200 ∧ finish.x 0 = 1 := by
  let callee := { a64CompareEntry with pc := 8 }
  let order := F64.compareWords (callee.d 0) (callee.d 1)
  let compared := (callee.setF (a64FloatFlags order)).adv
  let result := (compared.wz 0 (if condHolds compared.nzcv 2 then compared.rz 31 else compared.rz 31 + 1)).adv
  let finish := { result with pc := (result.x 30).toNat }
  refine ⟨compareA64, finish, compareA64_emitted, ?_, ?_, ?_⟩
  · have jump : (a64LTS compareA64).step a64CompareEntry none callee :=
      a64_linked_transfer a64CompareEntry 0x14000002 false 2 8 rfl rfl rfl
    have cmp : (a64LTS compareA64).step callee none compared :=
      a64_step (w := 0x1E612000) rfl rfl ExecA64.fcmp
    have set : (a64LTS compareA64).step compared none result :=
      a64_step (w := 0x9A9F27E0) rfl rfl ExecA64.csinc
    have ret : (a64LTS compareA64).step result none finish :=
      a64_step (w := 0xD65F03C0) rfl rfl ExecA64.ret
    exact .step jump (.step cmp (.step set (.step ret (.refl _))))
  all_goals decide

end BeamcProofs.Sim.EndToEnd
