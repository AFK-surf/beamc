/-
# F0: the hop's premises hold for the whole F0 run on AArch64 (`stF0A64`)

`HopOk` for every function of the F0 sample (`tests/fixtures/f0/f0.beam`) as the certified build
compiles it for AArch64: the shared run data (`Top/F0/RunDataA64.lean`, `stF0A64`, checked against
the Rust run by `proofs/scripts/f0-rundata.sh --check`). The AArch64 counterpart of
`WitnessStF0.lean` (AArch64), with the same structure. The program (`progS`) is `stF0A64.mach`'s
functions; the certificate (`certS`) names the lowered functions, which the AArch64 run shares with
the x86-64 one (`stF0A64_low`). **Not wired into the top-level theorem** (`f0_end_to_end` is
x86-64 only) and not counted in the headline. The data is read from `stF0A64`; the transcriptions below (`opsA`
…, `fnA` …) are only the forms the proofs case on, each equal to the data by `rfl` (`funcs_eq`,
`functions_eq`).

* `f/0` (function 0, base row 0): a frameless leaf, `MovRI x0, ENC 42; Ret`.
* `module_info/0` (function 1, base row 4): a 16-byte frame (the saved `x30`), the reduction check
  on `x27` with its `cold_yield` call (`x0 := ctx` in `x28`), `ENC 'f0'` stored to `x[0]`, the packed
  MFA in `x1` (`cArgs[1]`), the `ApplyMfaPacked` call and the tail jump or `cold_propagate`.
* `module_info/1` (function 2, base row 8): the argument arrives in `x0` (`cArgs[0]`, no entry
  move), is saved to the frame's slot 0 at `[sp]` around the `cold_yield` call (a StackMap root
  there) in a 32-byte frame, and passed with `ENC 'f0'` to `erlang:get_module_info/2`.

Differences from x86-64: no `Trap` after the tail jump (op indices shift), the frames include the
link-register save slot (`saveBytes`, `FrameFits Arch.a64`), every call is 16-aligned, and the
return-address register exists (`raFrame`, `callerFrame`: no function has a return point).

**Parameters of `hopOkS`, instantiated by `f0_end_to_end`:** `HeapViewWriteOutside`,
`FullReprFunctional`, `FullReprNotNonValue`, with the theorems `f0_hv`, `f0_functional`,
`f0_notNonValue` of `Sim/F0/HeapFacts.lean`.
**Modelled, not the run's:** as `WitnessStF0.lean`: `thunkOfS` / `exportOfS`, the `Prog` fields
`consts`, `funcAt`, `bifOfKey` (constant); `entryRet` (`er`, META-RT) and `literals` (`lits`) are
parameters and `xret` is the run's (`RunData.xretOffF0A64`),
`sigsS`, `rankS`, the certificate itself (`fcA` / `fcB` / `fcC`, a hand-written witness checked
by the `*RowOk` proofs, not compared with Rust output), `unpackS` (the decoding of
`mach_verify::linear`'s packing, `matcher.rs` `packed_mfa`, written by hand) and `abiS`'s `traceRepr`
(`F0-HAND-WITNESS`). Read from the
run: `progS`'s ops, `frameSize`, `savedCsrMask`, `modAtom` and `stackRoots` (`stackRootsS`, the
safepoints the calls name), `retAddr` (`RetAddr.retAddrA64`: function offset plus the `off` of the
AArch64 encoder step holding the op, `callsEndSteps_a64`), the lowered functions, and `codeS`.
`codeS` is `LinksWitness.f0Lowered`, the x86-64 run's lowered program with the run's link: that
file states it for `stF0` only, and the AArch64 run lowers the same program (`stF0A64` replaces
only `mach`, so `stF0A64_lowered` holds by `rfl`). The `Abi` is `abiReal` (`ProcessCtx`
offsets, target-independent).
-/
import BeamcProofs.Sim.F0.Hop
import BeamcProofs.Sim.F0.AbiWitness
import BeamcProofs.Top.F0.RunDataA64
import BeamcProofs.Sim.F0.RetAddr
import BeamcProofs.Top.F0.LinksWitness

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.WitnessStF0A64

open beamc_core BeamcProofs.Spec FullMachine BeamcProofs.Top BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot instrExt termBlockExt blockPc
  programLink moduleCodeExt ModuleFunctionAt instrOperands instrDests)
open MachEv MachRel BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.AbiWitness
open BeamcProofs.Top.F0.RunData (stF0 stF0A64)

set_option maxRecDepth 8192

/-! ## The run's data -/

/-- The lowered SSA program of the F0 run. -/
def pS : ssa.SsaProgram := loweredProgram stF0A64.optimized stF0A64.low

/-- The selected functions of the F0 run. -/
abbrev mfs : List BeamcCore.Mach.mach.PhysMachFunction := stF0A64.mach.functions.val

/-- A `StackMap` root's location (`GcLocKind`): a register or a frame slot; the saved-CSR mask
is metadata, not a location. -/
def flocOf (r : beamc_core.abi.StackMapRoot) : Option FLoc :=
  match r.loc_kind with
  | .StackSlot => some (.slot r.reg_or_slot.val.toNat)
  | .PhysReg => some (.reg r.reg_or_slot.val.toNat)
  | .SavedCsrMask => none

/-- The `StackMap` row of the call returning to op `k` of function `g`: the roots of the safepoint
the call names. -/
def callSafepoint (f : BeamcCore.Mach.mach.PhysMachFunction) : Nat → Option Std.U32
  | 0 => none
  | k + 1 => match f.ops.val[k]? with
    | some (.CallFunc _ sp) => some sp
    | some (.CallRt _ sp) => some sp
    | _ => none

def stackRootsS (g k : Nat) : Option (List FLoc) := do
  let f ← mfs[g]?
  let sp ← callSafepoint f k
  let row ← f.safepoints.val[sp.val]?
  some (row.roots.val.filterMap flocOf)

/- The boot return address `entryRet` is left a parameter: the native model does not fix it
(`ExportBoot.entered`), META-RT supplies it (R-RT-BOOT-RET, `F0-HAND-WITNESS`), and no op of these
functions reads it, so every witness below holds for every value. So is the constant data
`literals`: its key order and hash decide which maps the arguments and messages of a boot may hold
(`FullRepr.flatMap` / `hamtMap`), so a fixed choice would leave calls out of `f0_end_to_end`; no
witness below reads it. -/
variable {er : BitVec 64} {lits : ConstArea}

def progS (er : BitVec 64) (lits : ConstArea) : Prog where
  funcs := mfs.map (·.ops.val)
  consts _ := {}
  savedCsrMask g := ((mfs[g]?).map (·.saved_csr_mask.val)).getD 0
  frameSize g := ((mfs[g]?).map (·.frame_size.val)).getD 0
  funcAt _ := none
  xret := BitVec.ofNat 64 BeamcProofs.Top.F0.RunData.xretOffF0A64
  retAddr := BeamcProofs.Sim.F0.RetAddr.retAddrA64
  entryRet := er
  literals := lits
  stackRoots := stackRootsS
  modAtom g := ((mfs[g]?).map (·.mod_atom.val)).getD 0
  bifOfKey _ := none
  atomName n := pS.atom_table.val.getD n ""
  bifFirst := fun _ _ _ => False
  nparams g := ((mfs[g]?).map (·.nparams.val)).getD 0

/-- `decide`; where `er` or `lits` occurs in the goal (which `decide` refuses), first unfold
`progS er lits` (only `entryRet` mentions `er` and only `literals` mentions `lits`, and no decided
fact reads either). -/
local macro "er_decide" : tactic =>
  `(tactic| first | decide | (simp only [progS]; decide))

/-- The decoding of `mach_verify::linear`'s packed MFA (`matcher.rs` `packed_mfa`:
`m | f << 16 | arity << 32`). -/
def unpackS (w : BitVec 64) : Option (Nat × Nat × Nat) :=
  some (w.toNat % 65536, w.toNat / 65536 % 65536, w.toNat / 4294967296 % 65536)

def thunkOfS (n : Nat) : Option ThunkKind :=
  if n = 4294967292 then some .applyMfaPacked else none

def exportOfS (_ _ _ : Nat) : Option (BitVec 64) := none

abbrev tblS (W : Type) : AbiTable W := abiTable (W := W) Arch.a64 thunkOfS unpackS exportOfS

abbrev abiS : Abi := abiReal

/-- The AArch64 run lowers the same program as the x86-64 run: `stF0A64` replaces only `mach`
(`Top/F0/RunDataA64.lean`), so its optimized and lowered programs are `stF0`'s. -/
theorem stF0A64_lowered : stF0A64.optimized = stF0.optimized ∧ stF0A64.low = stF0.low :=
  ⟨rfl, rfl⟩

/-- Module `f0`'s rows: the run's lowered program in full form with the run's link
(`LinksWitness.f0Lowered`, #1133), the same as on x86-64 (`stF0A64_lowered`). -/
abbrev codeS : FullSsa.Program := BeamcProofs.Top.F0.LinksWitness.f0Lowered

/-! ## The transcriptions the proofs case on -/

def opsA : List mach.MachOp := [.MovRI 0#u8 687#u64, .Ret]

def opsB : List mach.MachOp :=
  [.FrameEnter 16#u32, .AluRI .Sub 27#u8 1#i32, .Jcc .Le 5#u32, .Label 6#u32,
   .MovRI 0#u8 1995#u64, .Store 0#u8 28#u8 104#i32, .MovRI 1#u8 4297195545#u64,
   .CallFunc 4294967292#u32 1#u32, .CmpRI 0#u8 0#i32, .Jcc .Eq 2#u32, .FrameExit 16#u32,
   .TailJmpInd 0#u8, .Label 5#u32, .MovRR 0#u8 28#u8, .CallRt .Yield 0#u32, .Jmp 6#u32,
   .Label 2#u32, .MovRI 0#u8 19#u64, .FrameExit 16#u32, .Ret]

def opsC : List mach.MachOp :=
  [.FrameEnter 32#u32, .AluRI .Sub 27#u8 1#i32, .Jcc .Le 5#u32, .Label 6#u32,
   .MovRI 1#u8 1995#u64, .Store 1#u8 28#u8 104#i32, .Store 0#u8 28#u8 112#i32,
   .MovRI 1#u8 8592162841#u64, .CallFunc 4294967292#u32 1#u32, .CmpRI 0#u8 0#i32,
   .Jcc .Eq 2#u32, .FrameExit 32#u32, .TailJmpInd 0#u8, .Label 5#u32,
   .Store 0#u8 31#u8 0#i32, .MovRR 0#u8 28#u8, .CallRt .Yield 0#u32, .Load 0#u8 31#u8 0#i32,
   .Jmp 6#u32, .Label 2#u32, .MovRI 0#u8 19#u64, .FrameExit 32#u32, .Ret]

theorem funcs_eq : (progS er lits).funcs = [opsA, opsB, opsC] := rfl

theorem frameSize_eq : ∀ g, (progS er lits).frameSize g =
    if g = 0 then 0 else if g = 1 then 16 else if g = 2 then 32 else 0 := by
  intro g
  match g with
  | 0 | 1 | 2 => rfl
  | g + 3 => simp [progS, mfs, stF0A64]

def blkA0 : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.new _, alloc.vec.Vec.from [.RedsCheck 1#u32] (by scalar_tac),
    .Jump 1#u32 (alloc.vec.Vec.new _)⟩
def blkA1 : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.new _, alloc.vec.Vec.from [.ConstSmall 1#u32 42#i64] (by scalar_tac),
    .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac))⟩
def fnA : ssa.SsaFunction :=
  ⟨0#u32, 31#u32, 32#u32, 0#u16, .Boxed, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.Term] (by scalar_tac), alloc.vec.Vec.from [blkA0, blkA1] (by scalar_tac),
    alloc.vec.Vec.from [.Term, .Term] (by scalar_tac)⟩

def blkB0 : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.new _, alloc.vec.Vec.from [.RedsCheck 1#u32] (by scalar_tac),
    .Jump 1#u32 (alloc.vec.Vec.new _)⟩
def blkB1 : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.new _, alloc.vec.Vec.from [.ConstAtom 1#u32 31#u32] (by scalar_tac),
    .TailCallBif 25#u32 34#u32 (alloc.vec.Vec.from [1#u32] (by scalar_tac))⟩
def fnB : ssa.SsaFunction :=
  ⟨1#u32, 31#u32, 33#u32, 0#u16, .Boxed, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.Term] (by scalar_tac), alloc.vec.Vec.from [blkB0, blkB1] (by scalar_tac),
    alloc.vec.Vec.from [.Term, .Term] (by scalar_tac)⟩

def argsC : alloc.vec.Vec ssa.ValId := alloc.vec.Vec.from [0#u32] (by scalar_tac)

def blkC0 : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.from [0#u32] (by scalar_tac),
    alloc.vec.Vec.from [.RedsCheck 1#u32] (by scalar_tac), .Jump 1#u32 argsC⟩
def blkC1 : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.from [1#u32] (by scalar_tac),
    alloc.vec.Vec.from [.ConstAtom 3#u32 31#u32] (by scalar_tac),
    .TailCallBif 25#u32 34#u32 (alloc.vec.Vec.from [3#u32, 1#u32] (by scalar_tac))⟩
def fnC : ssa.SsaFunction :=
  ⟨2#u32, 31#u32, 33#u32, 1#u16, .Boxed, alloc.vec.Vec.from [.Term] (by scalar_tac),
    alloc.vec.Vec.from [.Term] (by scalar_tac), alloc.vec.Vec.from [blkC0, blkC1] (by scalar_tac),
    alloc.vec.Vec.from [.Term, .Term, .Term, .Term] (by scalar_tac)⟩

theorem functions_eq : pS.functions.val = [fnA, fnB, fnC] := rfl

/-! ## The certificate -/

def fcA : FuncCert where
  fn := fnA
  modAtom := 31
  base := 0
  entry := []
  opAt pc := if pc < 4 then some 0 else none
  retOpAt _ := none
  loc pc id := if pc = 3 ∧ id = 1#u32 then some (.imm 687) else none
  locAcross _ _ := none

def fcB : FuncCert where
  fn := fnB
  modAtom := 31
  base := 4
  entry := []
  opAt pc := if pc = 4 then some 1 else if pc = 5 ∨ pc = 6 ∨ pc = 7 then some 4 else none
  retOpAt _ := none
  loc pc id := if pc = 7 ∧ id = 1#u32 then some (.imm 1995) else none
  locAcross _ _ := none

def fcC : FuncCert where
  fn := fnC
  modAtom := 31
  base := 8
  entry := [0#u32]
  opAt pc := if pc = 8 then some 1 else if pc = 9 ∨ pc = 10 ∨ pc = 11 then some 4 else none
  retOpAt _ := none
  loc pc id :=
    if (pc = 8 ∨ pc = 9) ∧ id = 0#u32 then some (.at (.reg 0))
    else if (pc = 10 ∨ pc = 11) ∧ id = 1#u32 then some (.at (.reg 0))
    else if pc = 11 ∧ id = 3#u32 then some (.imm 1995)
    else none
  locAcross _ _ := none

/-- The certificate: function `g` of the run with its boundaries and locations. -/
def fcOf : Nat → ssa.SsaFunction → Option FuncCert
  | 0, f => some { fcA with fn := f }
  | 1, f => some { fcB with fn := f }
  | 2, f => some { fcC with fn := f }
  | _, _ => none

def certS : Cert := ⟨fun g => (pS.functions.val[g]?).bind (fcOf g)⟩

theorem certS_cases {g : Nat} {fc : FuncCert} (h : certS.funcs g = some fc) :
    (g = 0 ∧ fc = fcA) ∨ (g = 1 ∧ fc = fcB) ∨ (g = 2 ∧ fc = fcC) := by
  simp only [certS] at h
  rw [functions_eq] at h
  match g, h with
  | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
  | 2, h => exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
  | g + 3, h => simp at h

theorem certS_A : certS.funcs 0 = some fcA := rfl
theorem certS_B : certS.funcs 1 = some fcB := rfl
theorem certS_C : certS.funcs 2 = some fcC := rfl

def rankS (pc : Nat) : Nat := 20 - pc

def sigsS : SsaSym.Sigs := ⟨fun _ => none, fun _ => none⟩

/-! ## The program-level premises -/

theorem labelsUnique_A : LabelsUnique opsA := by
  intro l k k' h _
  have hk := (List.getElem?_eq_some_iff.mp h).1
  simp only [opsA, List.length_cons, List.length_nil] at hk
  unfold LabelAt at h
  interval_cases k <;> simp [opsA] at h

theorem labelsUnique_B : LabelsUnique opsB := by
  intro l k k' h h'
  have hk := (List.getElem?_eq_some_iff.mp h).1
  have hk' := (List.getElem?_eq_some_iff.mp h').1
  simp only [opsB, List.length_cons, List.length_nil] at hk hk'
  unfold LabelAt at h h'
  interval_cases k <;> simp [opsB] at h <;> subst h <;> interval_cases k' <;> simp_all [opsB]

theorem labelsUnique_C : LabelsUnique opsC := by
  intro l k k' h h'
  have hk := (List.getElem?_eq_some_iff.mp h).1
  have hk' := (List.getElem?_eq_some_iff.mp h').1
  simp only [opsC, List.length_cons, List.length_nil] at hk hk'
  unfold LabelAt at h h'
  interval_cases k <;> simp [opsC] at h <;> subst h <;> interval_cases k' <;> simp_all [opsC]

theorem progOkS : ProgOk (progS er lits) where
  labels g ops hops := by
    rw [funcs_eq] at hops
    match g, hops with
    | 0, h => cases h; exact labelsUnique_A
    | 1, h => cases h; exact labelsUnique_B
    | 2, h => cases h; exact labelsUnique_C
    | g + 3, h => simp at h
  xret := rfl

theorem frameFitsS : (progS er lits).FrameFits Arch.a64 := by
  intro f
  match f with
  | 0 => left; rfl
  | 1 | 2 =>
    right
    simp [progS, mfs, stF0A64, Prog.saved, savedCsrs, Arch.a64]
  | f + 3 => left; simp [progS, mfs, stF0A64]



/-- Every frame-slot root of every safepoint lies in its function's slot area (a check run on the
data). -/
def slotsFit : Bool :=
  mfs.all fun f => f.safepoints.val.all fun row => row.roots.val.all fun r =>
    match flocOf r with
    | some (.slot o) => decide (o + 8 + 8 * ((savedCsrs Arch.a64.csrs f.saved_csr_mask.val).length + 1) ≤
        f.frame_size.val)
    | _ => true

theorem slotsFit_true : slotsFit = true := by er_decide

theorem rootsInFrameS (g : Nat) : RootsInFrame Arch.a64 (progS er lits) g := by
  intro p rs h fl hfl off hoff
  subst hoff
  simp only [progS, stackRootsS, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f, hf, sp, -, row, hrow, hrs⟩ := h
  obtain rfl := (Option.some.inj hrs).symm
  obtain ⟨r, hr, hfr⟩ := List.mem_filterMap.mp hfl
  have all := List.all_eq_true.mp slotsFit_true f (List.mem_of_getElem? hf)
  have all2 := List.all_eq_true.mp all row (List.mem_of_getElem? hrow)
  have fits := List.all_eq_true.mp all2 r hr
  rw [hfr] at fits
  simp only [decide_eq_true_eq] at fits
  simp [saveBytes, Prog.saved, progS, hf, Arch.a64]
  simpa [Arch.a64] using fits

/-! ## The SSA rows -/

theorem rowsA_cases {pc : Nat} :
    (∀ {ins}, fcA.InstrAt pc ins →
      (pc = 0 ∧ ins = .RedsCheck 1#u32) ∨ (pc = 2 ∧ ins = .ConstSmall 1#u32 42#i64)) ∧
    (∀ {term}, fcA.TermAt pc term →
      (pc = 1 ∧ term = .Jump 1#u32 (alloc.vec.Vec.new _)) ∨
        (pc = 3 ∧ term = .Return (alloc.vec.Vec.from [1#u32] (by scalar_tac)))) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨row, blk, col, hrow, hcol, rfl⟩ := h
    have hr : row < 2 := by
      have := (List.getElem?_eq_some_iff.mp hrow).1
      simpa [fcA, fnA] using this
    interval_cases row
    · have hb : blk = blkA0 := by simpa [fcA, fnA] using hrow.symm
      subst hb
      have hc : col < 1 := by
        have := (List.getElem?_eq_some_iff.mp hcol).1
        simpa [blkA0] using this
      interval_cases col
      left; simp [blkA0] at hcol; exact ⟨rfl, hcol.symm⟩
    · have hb : blk = blkA1 := by simpa [fcA, fnA] using hrow.symm
      subst hb
      have hc : col < 1 := by
        have := (List.getElem?_eq_some_iff.mp hcol).1
        simpa [blkA1] using this
      interval_cases col
      right; simp [blkA1] at hcol; exact ⟨rfl, hcol.symm⟩
  · obtain ⟨row, blk, hrow, hterm, rfl⟩ := h
    have hr : row < 2 := by
      have := (List.getElem?_eq_some_iff.mp hrow).1
      simpa [fcA, fnA] using this
    interval_cases row
    · have hb : blk = blkA0 := by simpa [fcA, fnA] using hrow.symm
      subst hb
      exact .inl ⟨rfl, hterm.symm⟩
    · have hb : blk = blkA1 := by simpa [fcA, fnA] using hrow.symm
      subst hb
      exact .inr ⟨rfl, hterm.symm⟩

theorem rowsB_cases {pc : Nat} :
    (∀ {ins}, fcB.InstrAt pc ins →
      (pc = 4 ∧ ins = .RedsCheck 1#u32) ∨ (pc = 6 ∧ ins = .ConstAtom 1#u32 31#u32)) ∧
    (∀ {term}, fcB.TermAt pc term →
      (pc = 5 ∧ term = .Jump 1#u32 (alloc.vec.Vec.new _)) ∨
        (pc = 7 ∧ term = .TailCallBif 25#u32 34#u32 (alloc.vec.Vec.from [1#u32] (by scalar_tac)))) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨row, blk, col, hrow, hcol, rfl⟩ := h
    have hr : row < 2 := by
      have := (List.getElem?_eq_some_iff.mp hrow).1
      simpa [fcB, fnB] using this
    interval_cases row
    · have hb : blk = blkB0 := by simpa [fcB, fnB] using hrow.symm
      subst hb
      have hc : col < 1 := by
        have := (List.getElem?_eq_some_iff.mp hcol).1
        simpa [blkB0] using this
      interval_cases col
      left; simp [blkB0] at hcol; exact ⟨rfl, hcol.symm⟩
    · have hb : blk = blkB1 := by simpa [fcB, fnB] using hrow.symm
      subst hb
      have hc : col < 1 := by
        have := (List.getElem?_eq_some_iff.mp hcol).1
        simpa [blkB1] using this
      interval_cases col
      right; simp [blkB1] at hcol; exact ⟨rfl, hcol.symm⟩
  · obtain ⟨row, blk, hrow, hterm, rfl⟩ := h
    have hr : row < 2 := by
      have := (List.getElem?_eq_some_iff.mp hrow).1
      simpa [fcB, fnB] using this
    interval_cases row
    · have hb : blk = blkB0 := by simpa [fcB, fnB] using hrow.symm
      subst hb
      exact .inl ⟨rfl, hterm.symm⟩
    · have hb : blk = blkB1 := by simpa [fcB, fnB] using hrow.symm
      subst hb
      exact .inr ⟨rfl, hterm.symm⟩

theorem rowsC_cases {pc : Nat} :
    (∀ {ins}, fcC.InstrAt pc ins →
      (pc = 8 ∧ ins = .RedsCheck 1#u32) ∨ (pc = 10 ∧ ins = .ConstAtom 3#u32 31#u32)) ∧
    (∀ {term}, fcC.TermAt pc term →
      (pc = 9 ∧ term = .Jump 1#u32 argsC) ∨
        (pc = 11 ∧
          term = .TailCallBif 25#u32 34#u32 (alloc.vec.Vec.from [3#u32, 1#u32] (by scalar_tac)))) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨row, blk, col, hrow, hcol, rfl⟩ := h
    have hr : row < 2 := by
      have := (List.getElem?_eq_some_iff.mp hrow).1
      simpa [fcC, fnC] using this
    interval_cases row
    · have hb : blk = blkC0 := by simpa [fcC, fnC] using hrow.symm
      subst hb
      have hc : col < 1 := by
        have := (List.getElem?_eq_some_iff.mp hcol).1
        simpa [blkC0] using this
      interval_cases col
      left; simp [blkC0] at hcol; exact ⟨rfl, hcol.symm⟩
    · have hb : blk = blkC1 := by simpa [fcC, fnC] using hrow.symm
      subst hb
      have hc : col < 1 := by
        have := (List.getElem?_eq_some_iff.mp hcol).1
        simpa [blkC1] using this
      interval_cases col
      right; simp [blkC1] at hcol; exact ⟨rfl, hcol.symm⟩
  · obtain ⟨row, blk, hrow, hterm, rfl⟩ := h
    have hr : row < 2 := by
      have := (List.getElem?_eq_some_iff.mp hrow).1
      simpa [fcC, fnC] using this
    interval_cases row
    · have hb : blk = blkC0 := by simpa [fcC, fnC] using hrow.symm
      subst hb
      exact .inl ⟨rfl, hterm.symm⟩
    · have hb : blk = blkC1 := by simpa [fcC, fnC] using hrow.symm
      subst hb
      exact .inr ⟨rfl, hterm.symm⟩

theorem instrA0 : fcA.InstrAt 0 (.RedsCheck 1#u32) := ⟨0, blkA0, 0, rfl, rfl, rfl⟩
theorem termA1 : fcA.TermAt 1 (.Jump 1#u32 (alloc.vec.Vec.new _)) := ⟨0, blkA0, rfl, rfl, rfl⟩
theorem instrA2 : fcA.InstrAt 2 (.ConstSmall 1#u32 42#i64) := ⟨1, blkA1, 0, rfl, rfl, rfl⟩
theorem termA3 : fcA.TermAt 3 (.Return (alloc.vec.Vec.from [1#u32] (by scalar_tac))) :=
  ⟨1, blkA1, rfl, rfl, rfl⟩

theorem instrB4 : fcB.InstrAt 4 (.RedsCheck 1#u32) := ⟨0, blkB0, 0, rfl, rfl, rfl⟩
theorem termB5 : fcB.TermAt 5 (.Jump 1#u32 (alloc.vec.Vec.new _)) := ⟨0, blkB0, rfl, rfl, rfl⟩
theorem instrB6 : fcB.InstrAt 6 (.ConstAtom 1#u32 31#u32) := ⟨1, blkB1, 0, rfl, rfl, rfl⟩
theorem termB7 :
    fcB.TermAt 7 (.TailCallBif 25#u32 34#u32 (alloc.vec.Vec.from [1#u32] (by scalar_tac))) :=
  ⟨1, blkB1, rfl, rfl, rfl⟩

theorem instrC8 : fcC.InstrAt 8 (.RedsCheck 1#u32) := ⟨0, blkC0, 0, rfl, rfl, rfl⟩
theorem termC9 : fcC.TermAt 9 (.Jump 1#u32 argsC) :=
  ⟨0, blkC0, rfl, rfl, rfl⟩
theorem instrC10 : fcC.InstrAt 10 (.ConstAtom 3#u32 31#u32) := ⟨1, blkC1, 0, rfl, rfl, rfl⟩
theorem termC11 :
    fcC.TermAt 11 (.TailCallBif 25#u32 34#u32 (alloc.vec.Vec.from [3#u32, 1#u32] (by scalar_tac))) :=
  ⟨1, blkC1, rfl, rfl, rfl⟩

/-! ## The certificates are well-formed -/

theorem wfA : fcA.WellFormed Arch.a64 (progS er lits) pS none codeS 0 where
  member := by rw [functions_eq]; exact List.mem_cons_self ..
  placed := by unfold ModuleFunctionAt; exact List.mem_cons_self ..
  modAtom := ⟨rfl, rfl⟩
  entryParams := ⟨blkA0, rfl, rfl⟩
  loweredInstr pc ins h := by
    rcases rowsA_cases.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, none, rfl, rfl⟩
    · exact ⟨_, none, rfl, rfl⟩
  loweredTerm pc term h := by
    rcases rowsA_cases.2 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
  boundaries pc k h := by
    simp only [fcA] at h
    split_ifs at h with hpc
    have : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact .inl ⟨_, instrA0⟩
    · exact .inr ⟨_, termA1⟩
    · exact .inl ⟨_, instrA2⟩
    · exact .inr ⟨_, termA3⟩
  returnPoints pc k h := by simp [fcA] at h
  usesInstr pc ins h id hid := by
    rcases rowsA_cases.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [instrOperands] at hid
  usesTerm pc term h id hid := by
    rcases rowsA_cases.2 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [termUses] at hid
    · simp [termUses] at hid
      subst hid
      simp [fcA]
  flowInstr pc ins h id notDest hl := by
    rcases rowsA_cases.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [fcA] at hl
    · simp only [fcA] at hl
      split_ifs at hl with hc
      · exact absurd (by simp [instrDests, hc.2]) notDest
      · simp at hl
  flowEdge pc term h target args hin blk hblk id notParam hl := by
    rcases rowsA_cases.2 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [termEdges] at hin
      obtain ⟨rfl, -⟩ := hin
      rw [show blockPc fcA.fn fcA.base (1#u32 : Std.U32).val = 2 from rfl] at hl
      simp [fcA] at hl
    · simp [termEdges] at hin
  across pc ins h hcall := by
    rcases rowsA_cases.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [IsCall] at hcall
  roots pc id l k h := by simp [fcA] at h
  locs pc id l h := by
    simp only [fcA] at h
    split_ifs at h
    · cases h; trivial
  locsAcross pc id l h := by simp [fcA] at h
  parity := .inl rfl
  callerFrame _ h := by obtain ⟨_, _, h⟩ := h; simp [fcA] at h

theorem wfB : fcB.WellFormed Arch.a64 (progS er lits) pS none codeS 1 where
  member := by rw [functions_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  placed := by
    unfold ModuleFunctionAt; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  modAtom := ⟨rfl, rfl⟩
  entryParams := ⟨blkB0, rfl, rfl⟩
  loweredInstr pc ins h := by
    rcases rowsB_cases.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, none, rfl, rfl⟩
    · exact ⟨_, none, rfl, rfl⟩
  loweredTerm pc term h := by
    rcases rowsB_cases.2 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
  boundaries pc k h := by
    simp only [fcB] at h
    split_ifs at h with h4 h5
    · subst h4; exact .inl ⟨_, instrB4⟩
    · rcases h5 with rfl | rfl | rfl
      · exact .inr ⟨_, termB5⟩
      · exact .inl ⟨_, instrB6⟩
      · exact .inr ⟨_, termB7⟩
  returnPoints pc k h := by simp [fcB] at h
  usesInstr pc ins h id hid := by
    rcases rowsB_cases.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [instrOperands] at hid
  usesTerm pc term h id hid := by
    rcases rowsB_cases.2 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [termUses] at hid
    · simp [termUses] at hid
      subst hid
      simp [fcB]
  flowInstr pc ins h id notDest hl := by
    rcases rowsB_cases.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [fcB] at hl
    · simp only [fcB] at hl
      split_ifs at hl with hc
      · exact absurd (by simp [instrDests, hc.2]) notDest
      · simp at hl
  flowEdge pc term h target args hin blk hblk id notParam hl := by
    rcases rowsB_cases.2 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [termEdges] at hin
      obtain ⟨rfl, -⟩ := hin
      rw [show blockPc fcB.fn fcB.base (1#u32 : Std.U32).val = 6 from rfl] at hl
      simp [fcB] at hl
    · simp [termEdges] at hin
  across pc ins h hcall := by
    rcases rowsB_cases.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [IsCall] at hcall
  roots pc id l k h := by simp [fcB] at h
  locs pc id l h := by
    simp only [fcB] at h
    split_ifs at h
    · cases h; trivial
  locsAcross pc id l h := by simp [fcB] at h
  parity := .inr (by er_decide)
  callerFrame _ h := by obtain ⟨_, _, h⟩ := h; simp [fcB] at h

theorem wfC : fcC.WellFormed Arch.a64 (progS er lits) pS none codeS 2 where
  member := by
    rw [functions_eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  placed := by
    unfold ModuleFunctionAt
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  modAtom := ⟨rfl, rfl⟩
  entryParams := ⟨blkC0, rfl, rfl⟩
  loweredInstr pc ins h := by
    rcases rowsC_cases.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, none, rfl, rfl⟩
    · exact ⟨_, none, rfl, rfl⟩
  loweredTerm pc term h := by
    rcases rowsC_cases.2 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
  boundaries pc k h := by
    simp only [fcC] at h
    split_ifs at h with h8 h9
    · subst h8; exact .inl ⟨_, instrC8⟩
    · rcases h9 with rfl | rfl | rfl
      · exact .inr ⟨_, termC9⟩
      · exact .inl ⟨_, instrC10⟩
      · exact .inr ⟨_, termC11⟩
  returnPoints pc k h := by simp [fcC] at h
  usesInstr pc ins h id hid := by
    rcases rowsC_cases.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [instrOperands] at hid
  usesTerm pc term h id hid := by
    rcases rowsC_cases.2 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [termUses, argsC] at hid
      subst hid
      simp [fcC]
    · simp [termUses] at hid
      rcases hid with rfl | rfl <;> simp [fcC]
  flowInstr pc ins h id notDest hl := by
    rcases rowsC_cases.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [fcC] at hl ⊢
      split_ifs at hl ⊢ <;> simp_all
    · simp only [fcC] at hl ⊢
      split_ifs at hl ⊢ <;> simp_all [instrDests]
  flowEdge pc term h target args hin blk hblk id notParam hl := by
    rcases rowsC_cases.2 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [termEdges] at hin
      obtain ⟨rfl, -⟩ := hin
      have hb : blk = blkC1 := by simpa [fcC, fnC] using hblk.symm
      subst hb
      rw [show blockPc fcC.fn fcC.base (1#u32 : Std.U32).val = 10 from rfl] at hl
      simp only [fcC] at hl
      split_ifs at hl with h1 h2 <;> simp_all [blkC1]
    · simp [termEdges] at hin
  across pc ins h hcall := by
    rcases rowsC_cases.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [IsCall] at hcall
  roots pc id l k h := by simp [fcC] at h
  locs pc id l h := by
    simp only [fcC] at h
    split_ifs at h <;> cases h <;> simp [LocOk, Arch.a64]
  locsAcross pc id l h := by simp [fcC] at h
  parity := .inr (by er_decide)
  callerFrame _ h := by obtain ⟨_, _, h⟩ := h; simp [fcC] at h

theorem certWfS : Cert.WellFormed Arch.a64 (progS er lits) pS none codeS certS := by
  intro g fc h
  rcases certS_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨by rw [funcs_eq]; decide, wfA⟩
  · exact ⟨by rw [funcs_eq]; decide, wfB⟩
  · exact ⟨by rw [funcs_eq]; decide, wfC⟩

/-! ## The rows -/

theorem labelAt_B {l : Std.U32} {k k' : Nat} (h : LabelAt opsB l k) (h' : LabelAt opsB l k') :
    k = k' := labelsUnique_B l k k' h h'

theorem labelAt_C {l : Std.U32} {k k' : Nat} (h : LabelAt opsC l k) (h' : LabelAt opsC l k') :
    k = k' := labelsUnique_C l k k' h h'

variable {W : Type}

theorem callYieldB : CallCert Arch.a64 (progS er lits) (tblS W) 1 14 (.rt .Yield) where
  align := .inr rfl
  frameless h := absurd h (by er_decide)
  roots _ := rfl

theorem callMfaB : CallCert Arch.a64 (progS er lits) (tblS W) 1 7 (.thunk .applyMfaPacked) where
  align := .inr rfl
  frameless h := absurd h (by er_decide)
  roots _ := rfl

theorem callYieldC : CallCert Arch.a64 (progS er lits) (tblS W) 2 16 (.rt .Yield) where
  align := .inr rfl
  frameless h := absurd h (by er_decide)
  roots _ := rfl

theorem callMfaC : CallCert Arch.a64 (progS er lits) (tblS W) 2 8 (.thunk .applyMfaPacked) where
  align := .inr rfl
  frameless h := absurd h (by er_decide)
  roots _ := rfl

-- `f/0`

theorem redsA : RedsRowOk Arch.a64 abiS (progS er lits) 0 fcA 0 opsA [] 0 where
  funcs := rfl
  start := rfl
  laid i h := absurd h (Nat.not_lt_zero _)
  movesOk := .nil
  shape := .inl ⟨rfl, fun id l' h => by simp [fcA] at h⟩

theorem jumpA : JumpRowOk Arch.a64 abiS (progS er lits) 0 fcA 1 [] [] 2 true where
  ops := ⟨opsA, 0, [], 0, rfl, rfl, fun i h => absurd h (Nat.not_lt_zero _),
    .nil, .inl rfl, rfl, fun _ => ⟨rfl, rfl⟩,
    fun h => absurd h (by er_decide), fun id l' h => by simp [fcA] at h⟩

theorem silentA : SilentRowOk fcA 2 (.ConstSmall 1#u32 42#i64) where
  form := trivial
  empty := rfl
  keep id l h hl := by
    simp only [fcA] at hl
    split_ifs at hl with hc; simp_all [instrDests]
  imm d hd l hl := by
    simp [instrDests] at hd
    subst hd
    simp only [fcA] at hl
    simp at hl
    subst hl
    exact ⟨687, rfl, .inl ⟨rfl, by unfold IsFixnum fixMin fixMax; decide, by er_decide⟩⟩

theorem returnA : ReturnRowOk Arch.a64 abiS (progS er lits) 0 fcA 3 1#u32 where
  term := rfl
  ops := ⟨opsA, 0, [.MovRI 0#u8 687#u64], .imm 687, 1, rfl, rfl,
    fun i h => by
      obtain rfl : i = 0 := by simp at h; omega
      rfl,
    MovesOk.of_all (by simp [MoveOk, IsGpr, pinned, Arch.a64]),
    rfl, by er_decide, .inl ⟨rfl, rfl⟩, rfl⟩

-- `module_info/0`

theorem redsB : RedsRowOk Arch.a64 abiS (progS er lits) 1 fcB 4 opsB [] 1 where
  funcs := rfl
  start := rfl
  laid i h := absurd h (Nat.not_lt_zero _)
  movesOk := .nil
  shape := .inr ⟨27#u8, 1#i32, 5#u32, 6#u32, 12, by unfold IsGpr; decide, by er_decide, rfl, rfl, rfl,
    rfl, rfl, fun id l' h => by simp [fcB] at h⟩

theorem coldB : ∀ (reds : Std.U8) (imm : Std.I32) (cold : Std.U32) (kc : Nat),
    opsB[1 + ([] : List mach.MachOp).length]? = some (.AluRI .Sub reds imm) →
    opsB[1 + ([] : List mach.MachOp).length + 1]? = some (.Jcc .Le cold) → LabelAt opsB cold kc →
    RedsColdOk Arch.a64 abiS (progS er lits) (tblS W) 1 fcB 4 [] reds.val kc
      (1 + ([] : List mach.MachOp).length + 2) := by
  intro reds imm cold kc h1 h2 h3
  simp [opsB] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  subst h2
  obtain rfl : kc = 12 := labelAt_B h3 (by rfl)
  exact
    { ops := ⟨opsB, [.MovRR 0#u8 28#u8], [], 0#u32, 6#u32, 6#u32, [], rfl, ⟨5#u32, rfl⟩,
        fun i h => by
          obtain rfl : i = 0 := by simp at h; omega
          rfl,
        MovesOk.of_all (by simp [MoveOk, IsGpr, pinned, Arch.a64]),
        rfl, rfl, callYieldB,
        fun i h => absurd h (Nat.not_lt_zero _), .nil,
        rfl, rfl, rfl, rfl, fun id l' h => by simp [fcB] at h⟩
      roots := rootsInFrameS 1
      raFrame := fun r _ => by er_decide }

theorem jumpB : JumpRowOk Arch.a64 abiS (progS er lits) 1 fcB 5 [] [] 6 true where
  ops := ⟨opsB, 4, [], 4, rfl, rfl, fun i h => absurd h (Nat.not_lt_zero _),
    .nil, .inl rfl, rfl, fun _ => ⟨rfl, rfl⟩,
    fun h => absurd h (by er_decide), fun id l' h => by simp [fcB] at h⟩

theorem silentB : SilentRowOk fcB 6 (.ConstAtom 1#u32 31#u32) where
  form := trivial
  empty := rfl
  keep id l h hl := by
    simp only [fcB] at hl
    split_ifs at hl with hc; simp_all [instrDests]
  imm d hd l hl := by
    simp [instrDests] at hd
    subst hd
    simp only [fcB] at hl
    simp at hl
    subst hl
    exact ⟨1995, rfl, by er_decide, by er_decide⟩

def movesB : List mach.MachOp :=
  [.MovRI 0#u8 1995#u64, .Store 0#u8 28#u8 104#i32, .MovRI 1#u8 4297195545#u64]

theorem tailB : TailMfaRowOk Arch.a64 abiS (progS er lits) (tblS W) 1 fcB 7 25 34 [1#u32] unpackS where
  ops := ⟨opsB, 4, movesB, 4294967292#u32, 1#u32, 0#u8, 0#i32, 2#u32, 16, 11, 1,
    (4297195545#u64).bv, [.MovRI 0#u8 19#u64], 19,
    rfl, rfl,
    fun i h => by
      have : i < 3 := by simpa [movesB] using h
      interval_cases i <;> rfl,
    MovesOk.of_all (by simp [movesB, MoveOk, IsGpr, pinned, Arch.a64, AddrOk, XOff, abiS, abiReal]),
    rfl, rfl, rfl, by er_decide, by unfold IsGpr; decide, rfl, rfl, rfl,
    .inr ⟨by er_decide, 16#u32, rfl, rfl, rfl⟩, rfl, rfl, by er_decide, by er_decide,
    fun i a h => by
      match i, h with
      | 0, h =>
        simp at h
        subst h
        exact ⟨by er_decide, rfl, .imm 1995, rfl, by er_decide⟩,
    fun i h => by
      obtain rfl : i = 0 := by simp at h; omega
      rfl,
    MovesOk.of_all (by simp [MoveOk, IsGpr, pinned, Arch.a64]),
    by er_decide,
    .inr ⟨by er_decide, 16#u32, rfl, rfl, rfl⟩, rfl, callMfaB⟩
  roots := rootsInFrameS 1
  raFrame r _ := by er_decide

-- `module_info/1`

theorem redsC : RedsRowOk Arch.a64 abiS (progS er lits) 2 fcC 8 opsC [] 1 where
  funcs := rfl
  start := rfl
  laid i h := absurd h (Nat.not_lt_zero _)
  movesOk := .nil
  shape := .inr ⟨27#u8, 1#i32, 5#u32, 6#u32, 13, by unfold IsGpr; decide, by er_decide, rfl, rfl, rfl,
    rfl, rfl, fun id l' h => by
      simp only [fcC] at h
      split_ifs at h with h1 h2 h3
      · cases h
        obtain ⟨-, rfl⟩ := h1
        exact ⟨.at (.reg 0), trivial, by simp [Src.ofVLoc], rfl, rfl⟩
      · simp at h2
      · simp at h3⟩

theorem coldC : ∀ (reds : Std.U8) (imm : Std.I32) (cold : Std.U32) (kc : Nat),
    opsC[1 + ([] : List mach.MachOp).length]? = some (.AluRI .Sub reds imm) →
    opsC[1 + ([] : List mach.MachOp).length + 1]? = some (.Jcc .Le cold) → LabelAt opsC cold kc →
    RedsColdOk Arch.a64 abiS (progS er lits) (tblS W) 2 fcC 8 [] reds.val kc
      (1 + ([] : List mach.MachOp).length + 2) := by
  intro reds imm cold kc h1 h2 h3
  simp [opsC] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  subst h2
  obtain rfl : kc = 13 := labelAt_C h3 (by rfl)
  exact
    { ops := ⟨opsC, [.Store 0#u8 31#u8 0#i32, .MovRR 0#u8 28#u8], [.Load 0#u8 31#u8 0#i32], 0#u32,
        6#u32, 6#u32, [.slot 0], rfl, ⟨5#u32, rfl⟩,
        fun i h => by
          have : i < 2 := by simpa using h
          interval_cases i <;> rfl,
        MovesOk.of_all (by simp [MoveOk, IsGpr, pinned, Arch.a64, AddrOk, SlotIn, saveBytes, Prog.saved,
          savedCsrs, progS]; decide),
        rfl, rfl, callYieldC,
        fun i h => by
          obtain rfl : i = 0 := by simp at h; omega
          rfl,
        MovesOk.of_all (by simp [MoveOk, IsGpr, pinned, Arch.a64, AddrOk, SlotIn, saveBytes, Prog.saved,
          savedCsrs, progS]; decide),
        rfl, rfl, rfl, rfl, fun id l' h => by
          simp only [fcC] at h
          split_ifs at h with h1 h2 h3
          · cases h
            obtain ⟨-, rfl⟩ := h1
            have back : movesSrc Arch.a64 [.Store 0#u8 31#u8 0#i32, .MovRR 0#u8 28#u8] (.slot 0) =
                .reg 0 := by er_decide
            refine ⟨.at (.reg 0), .slot 0, rfl, trivial, by er_decide, ?_, ?_, trivial,
              fun r hr => by rw [back] at hr; cases hr; decide, by er_decide⟩
            · exact ⟨by er_decide, fun _ => by simp, fun h => absurd rfl h⟩
            · simp [SrcOk, SlotIn, saveBytes, Prog.saved, savedCsrs, Arch.a64, progS]; decide
          · simp at h2
          · simp at h3⟩
      roots := rootsInFrameS 2
      raFrame := fun r _ => by er_decide }

theorem jumpC : JumpRowOk Arch.a64 abiS (progS er lits) 2 fcC 9 [1#u32] [0#u32] 10 true where
  ops := ⟨opsC, 4, [], 4, rfl, rfl, fun i h => absurd h (Nat.not_lt_zero _),
    .nil, .inl rfl, rfl, fun _ => ⟨rfl, rfl⟩,
    fun h => absurd h (by er_decide), fun id l' h => by
      simp only [fcC] at h
      split_ifs at h with h1 h2 h3
      · simp at h1
      · cases h
        obtain ⟨-, rfl⟩ := h2
        exact ⟨.at (.reg 0), trivial, rfl, .inr ⟨0, 0#u32, rfl, rfl, rfl⟩⟩
      · simp at h3⟩

theorem silentC : SilentRowOk fcC 10 (.ConstAtom 3#u32 31#u32) where
  form := trivial
  empty := rfl
  keep id l h hl := by
    simp only [fcC] at hl ⊢
    split_ifs at hl ⊢ <;> simp_all [instrDests]
  imm d hd l hl := by
    simp [instrDests] at hd
    subst hd
    simp only [fcC] at hl
    simp at hl
    subst hl
    exact ⟨1995, rfl, by er_decide, by er_decide⟩

def movesC : List mach.MachOp :=
  [.MovRI 1#u8 1995#u64, .Store 1#u8 28#u8 104#i32, .Store 0#u8 28#u8 112#i32,
   .MovRI 1#u8 8592162841#u64]

theorem tailC : TailMfaRowOk Arch.a64 abiS (progS er lits) (tblS W) 2 fcC 11 25 34 [3#u32, 1#u32] unpackS where
  ops := ⟨opsC, 4, movesC, 4294967292#u32, 1#u32, 0#u8, 0#i32, 2#u32, 19, 12, 1,
    (8592162841#u64).bv, [.MovRI 0#u8 19#u64], 22,
    rfl, rfl,
    fun i h => by
      have : i < 4 := by simpa [movesC] using h
      interval_cases i <;> rfl,
    MovesOk.of_all (by simp [movesC, MoveOk, IsGpr, pinned, Arch.a64, AddrOk, XOff, abiS, abiReal, progS]; decide),
    rfl, rfl, rfl, by er_decide, by unfold IsGpr; decide, rfl, rfl, rfl,
    .inr ⟨by er_decide, 32#u32, rfl, rfl, rfl⟩, rfl, rfl, by er_decide, by er_decide,
    fun i a h => by
      match i, h with
      | 0, h =>
        simp at h
        subst h
        exact ⟨by er_decide, rfl, .imm 1995, rfl, by er_decide⟩
      | 1, h =>
        simp at h
        subst h
        exact ⟨by er_decide, rfl, .at (.reg 0), rfl, by er_decide⟩,
    fun i h => by
      obtain rfl : i = 0 := by simp at h; omega
      rfl,
    MovesOk.of_all (by simp [MoveOk, IsGpr, pinned, Arch.a64]),
    by er_decide,
    .inr ⟨by er_decide, 32#u32, rfl, rfl, rfl⟩, rfl, callMfaC⟩
  roots := rootsInFrameS 2
  raFrame r _ := by er_decide

theorem rowsS : F0Rows Arch.a64 abiS (progS er lits) (tblS W) unpackS codeS certS := by
  intro g fc h
  refine ⟨rankS, fun pc k hk => ?_⟩
  rcases certS_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [fcA] at hk
    split_ifs at hk with hpc
    have : pc = 0 ∨ pc = 1 ∨ pc = 2 ∨ pc = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact .inr (.inr (.inl ⟨1#u32, opsA, [], 0, instrA0, redsA,
        fun reds imm cold kc h1 => by simp [opsA] at h1, fun _ => by er_decide⟩))
    · exact .inr (.inr (.inr (.inl ⟨1#u32, alloc.vec.Vec.new _, blkA1, true, termA1, rfl,
        jumpA, List.nodup_nil, List.Forall₂.nil, fun _ => by er_decide⟩)))
    · exact .inr (.inl ⟨1#u32, .ConstSmall 1#u32 42#i64, sigsS, .inl ⟨42#i64, rfl⟩,
        ⟨.Term, .inl rfl, rfl⟩, instrA2, silentA, by er_decide⟩)
    · exact .inr (.inr (.inr (.inr (.inl ⟨_, 1#u32, termA3, rfl, returnA⟩))))
  · simp only [fcB] at hk
    split_ifs at hk with h4 h5
    · subst h4
      exact .inr (.inr (.inl ⟨1#u32, opsB, [], 1, instrB4, redsB, coldB,
        fun h => by simp [fcB] at h⟩))
    · rcases h5 with rfl | rfl | rfl
      · exact .inr (.inr (.inr (.inl ⟨1#u32, alloc.vec.Vec.new _, blkB1, true, termB5, rfl,
          jumpB, List.nodup_nil, List.Forall₂.nil, fun _ => by er_decide⟩)))
      · exact .inr (.inl ⟨1#u32, .ConstAtom 1#u32 31#u32, sigsS, .inr (.inl ⟨31#u32, rfl⟩), rfl,
          instrB6, silentB, by er_decide⟩)
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨25#u32, 34#u32, _, termB7, .inl tailB, by er_decide,
          rfl⟩)))))
  · simp only [fcC] at hk
    split_ifs at hk with h8 h9
    · subst h8
      exact .inr (.inr (.inl ⟨1#u32, opsC, [], 1, instrC8, redsC, coldC,
        fun h => by simp [fcC] at h⟩))
    · rcases h9 with rfl | rfl | rfl
      · exact .inr (.inr (.inr (.inl ⟨1#u32, argsC, blkC1,
          true, termC9, rfl, jumpC, by simp [blkC1],
          List.Forall₂.cons ⟨.Term, rfl, rfl⟩ List.Forall₂.nil, fun _ => by er_decide⟩)))
      · exact .inr (.inl ⟨3#u32, .ConstAtom 3#u32 31#u32, sigsS, .inr (.inl ⟨31#u32, rfl⟩), rfl,
          instrC10, silentC, by er_decide⟩)
      · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨25#u32, 34#u32, _, termC11, .inl tailC, by er_decide,
          rfl⟩)))))

/-! ## The entries -/

theorem entriesS : ∀ g fc, certS.funcs g = some fc → EntryCert Arch.a64 abiS (progS er lits) (tblS W) g fc := by
  intro g fc h
  rcases certS_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨opsA, [], rfl, .inl ⟨by simp [abiS, abiReal, progS]; decide,
      { funcs := rfl
        frame := .inl ⟨rfl, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
        movesOk := .nil
        locs := fun j id l h => by simp [fcA] at h }⟩⟩
  · exact ⟨opsB, [], rfl, .inl ⟨by simp [abiS, abiReal, progS]; decide,
      { funcs := rfl
        frame := .inr ⟨by er_decide, ⟨16#u32, rfl, rfl⟩, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
        movesOk := .nil
        locs := fun j id l h => by simp [fcB] at h }⟩⟩
  · exact ⟨opsC, [], rfl, .inl ⟨by simp [abiS, abiReal, progS]; decide,
      { funcs := rfl
        frame := .inr ⟨by er_decide, ⟨32#u32, rfl, rfl⟩, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
        movesOk := .nil
        locs := fun j id l hj hl => by
          match j, hj with
          | 0, hj =>
            simp only [fcC, List.getElem?_cons_zero, Option.some.injEq] at hj
            subst hj
            simp [fcC] at hl
            subst hl
            exact ⟨by simp [Arch.a64], trivial, by rw [argSrc_reg (r := 0) rfl]; er_decide⟩
          | j + 1, hj => simp [fcC] at hj }⟩⟩

/-- **The premises of the hop hold for the whole F0 run** (AArch64). The three heap facts are
parameters, instantiated by `f0_end_to_end` with the theorems of `Sim/F0/HeapFacts.lean`. -/
theorem hopOkS (hv : HeapViewWriteOutside) (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) :
    HopOk W Arch.a64 abiS (progS er lits) certS pS none codeS thunkOfS unpackS exportOfS where
  archOk := archOk_a64
  abiOk := abiOk_real
  hv := hv
  functional := functional
  notNonValue := notNonValue
  pok := progOkS
  fits := frameFitsS
  certWf := certWfS
  rows := rowsS
  entries := entriesS
  xretNe := by er_decide

end BeamcProofs.Sim.F0.WitnessStF0A64
