/-
# F0: the hop's premises hold for `module_info/0` (non-vacuity)

`module_info() -> erlang:get_module_info(f0)` of the F0 sample (`tests/fixtures/f0/f0.beam`), from
the shared F0 run data (`Top/F0/RunData.lean`, `stF0`: the certified build's stages for x86-64,
computed by running the extracted stage functions outside the kernel).
`proofs/scripts/f0-rundata.sh --check` regenerates `stF0` that way and compares it with the
committed file. It does not compare the ops with the Rust run: against the Rust run it checks
`extraF0`, the step coverage and the function offsets. That the selected ops are the Rust
compiler's rests on the extraction and on the Rust golden test below.

* the lowered SSA function (`fn0`, function 1 of `stF0.low`, at base row 4 of module `f0`:
  `b0: RedsCheck 1; Jump b1`, `b1: ConstAtom v1 'f0'; TailCallBif erlang:get_module_info/1 [v1]`),
  bound to the data by `fn0_shared` (`rfl`);
* its 21 selected Mach ops (`ops0`, function 1 of `stF0.mach`, bound by `ops0_shared`):
  `FrameEnter 8`, the reduction check with its `cold_yield` fragment at label 5, the moves into
  `x0` and the packed MFA, `CallFunc ApplyMfaPacked`, the return check, `FrameExit`, the tail
  jump to `beamc_xret`, and `cold_propagate` at label 2;
* its certificate (`fc0`): boundaries `4 ↦ 1`, `5 ↦ 4` (the jump to `b1`, an empty instance),
  `6 ↦ 4`, `7 ↦ 4`, and `v1` at row 7 as the immediate `ENC 'f0' = 1995` (`skip_def`). The
  Rust test `module_info0_selection_is_the_lean_witness` selects the same function from the
  fixture and checks the ops and these boundaries.

For every premise of `HopOk` but the three B3 premises (below), an instance is constructed
(`hopOk0`), and a boot state satisfying `MachEv.Init` and `BootOk` is exhibited (`init0`). The
evaluation is by `decide` / `rfl` (`native_decide` is banned by `audit.sh`).

**Not instantiated** (one line each):
* `HeapViewWriteOutside`, `FullReprFunctional`, `FullReprNotNonValue`: named premises, unproved in
  this tree (B3's PR); statements about every heap view and every word, not facts of this
  function; `hopOk0` takes them as hypotheses.
* (`SafeFrom` of the lowered program from its entry is proved, `safe0`: the reduction check, the jump,
  constant and the builtin tail call each step, whatever the builtin returns.)

The `Abi` (`abi0 := abiReal`, `Sim/F0/AbiWitness.lean`) is `beamc_core::abi`'s `ProcessCtx` layout (`abi.rs:95-125`, cited per field),
`xRegs` (`CTX_X_REG_COUNT`), the class codes, and `stackGuard` (`STACK_GUARD − CTX_X_EXTRA_COUNT·8 − 16`).
**Read from the run** (definitions over `stF0`, no transcription): `prog0.funcs`
(`[mf0.ops]`), `frameSize` / `savedCsrMask` / `modAtom` (`mf0`'s fields), `stackRoots`
(`rootsAt mf0`: the roots of the safepoint each `CallFunc` / `CallRt` names), `retAddr`
(`RetAddr.retAddrX86` of function 1: the encoder steps' `off`, not checked by `--check`; the bytes
are Front B's `decide` on `imgF0`, #1158, scoreboard `F0-RETADDR-BYTES`), the SSA program
`p0`, and `code0` (`LinksWitness.f0Lowered`, the run's lowered program with its link). The
transcriptions `ops0` / `fn0` the proofs case on are equal to the data by `rfl` (`mf0_ops`,
`fn0_shared`).
**Modelled, not the runtime's** (not instantiated from the real object):
* `abi0.traceRepr`: the erased trace only (the trace decoding is opaque in Lean, R-RT-Raise);
* `thunkOf0` / `unpack0` / `exportOf0`: the thunk id and packed MFA the selected code uses, no
  compiled exports (F0: the builtin has none);
* `prog0` holds `module_info/0`'s code alone (as function 0); `bifOfKey` is `none` (the code
  makes no direct BIF call); `consts`, `entryRet`, `literals`, `funcAt` and `xret`
  are unused by this function's code and chosen freely (`xret = 1 ≠ 0`, `funcAt` empty so `ProgOk.xret` holds);
* `sigs0`, the callee signatures of `SsaSym.RowTyped`: empty (modelled; the rows call no SSA
  function);
* the boot state `s0`: SP, `stackLo`, `stackTop`, `ctx`, the young generation and
  `stack_limit` are chosen to satisfy `Init` (SP entry-aligned, `stack_limit` between the guard
  above `stackLo` and SP, `stackLo ≥ 2^31 + 64`, `ctx` and the young generation away from the
  stack and each other); the boot return address is `entryRet`.
-/
import BeamcProofs.Sim.F0.Hop
import BeamcProofs.Sim.F0.AbiWitness
import BeamcProofs.Top.F0.RunData
import BeamcProofs.Sim.F0.RetAddr
import BeamcProofs.Top.F0.LinksWitness

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.Witness

open beamc_core BeamcProofs.Spec FullMachine BeamcProofs.Top BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot instrExt termBlockExt blockPc
  programLink moduleCodeExt ModuleFunctionAt instrOperands instrDests)
open MachEv MachRel BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.AbiWitness
open BeamcProofs.Top.F0.RunData (stF0)
open BeamcProofs.Opt.FullPassSound (Segment)

set_option maxRecDepth 8192

/-! ## The function: the F0 run's data -/

/-- The lowered SSA program of the F0 run (`Top/F0/RunData.lean`): the program instruction
selection reads and `programExt` translates (`BackendParts.lowLinks`). -/
def p0 : ssa.SsaProgram := loweredProgram stF0.optimized stF0.low

/-- The atom table of the run (`f0` is atom 31, `erlang` 25, `get_module_info` 34). -/
abbrev atomTable : List String := p0.atom_table.val

def block0 : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.RedsCheck 1#u32] (by scalar_tac),
    .Jump 1#u32 (alloc.vec.Vec.new _)⟩

def block1 : ssa.SsaBlock :=
  ⟨1#u32, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.ConstAtom 1#u32 31#u32] (by scalar_tac),
    .TailCallBif 25#u32 34#u32 (alloc.vec.Vec.from [1#u32] (by scalar_tac))⟩

/-- `module_info/0` as lowered, transcribed (`fn0_shared` binds it to the run's data). -/
def fn0 : ssa.SsaFunction :=
  ⟨1#u32, 31#u32, 33#u32, 0#u16, .Boxed, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.Term] (by scalar_tac),
    alloc.vec.Vec.from [block0, block1] (by scalar_tac),
    alloc.vec.Vec.from [.Term, .Term] (by scalar_tac)⟩

/-- **`fn0` is the F0 run's lowered `module_info/0`** (function 1 of `stF0.low`). -/
theorem fn0_shared : p0.functions.val[1]? = some fn0 := rfl

/-- The selected x86-64 code, transcribed (`ops0_shared` binds it to the run's data). -/
def ops0 : List mach.MachOp :=
  [.FrameEnter 8#u32,
   .AluRI .Sub 14#u8 1#i32,
   .Jcc .Le 5#u32,
   .Label 6#u32,
   .MovRI 0#u8 1995#u64,
   .Store 0#u8 15#u8 104#i32,
   .MovRI 6#u8 4297195545#u64,
   .CallFunc 4294967292#u32 1#u32,
   .CmpRI 0#u8 0#i32,
   .Jcc .Eq 2#u32,
   .FrameExit 8#u32,
   .TailJmpInd 0#u8,
   .Trap,
   .Label 5#u32,
   .MovRR 7#u8 15#u8,
   .CallRt .Yield 0#u32,
   .Jmp 6#u32,
   .Label 2#u32,
   .MovRI 0#u8 19#u64,
   .FrameExit 8#u32,
   .Ret]

/-- **`ops0` is the F0 run's selected `module_info/0`** (function 1 of `stF0.mach`, the
certified build's x86-64 selection, `select_and_validate_with_external`). -/
theorem ops0_shared : (stF0.mach.functions.val[1]?).map (·.ops.val) = some ops0 := rfl

/-- The frame size the run selected (`frame_size = 8`, `saved_csr_mask = 0`). -/
theorem frame0_shared :
    (stF0.mach.functions.val[1]?).map (fun f => (f.frame_size.val, f.saved_csr_mask.val)) =
      some (8, 0) := rfl

/-- `module_info/0` as the run selected it (function 1 of `stF0.mach`). -/
def mf0 : BeamcCore.Mach.mach.PhysMachFunction := stF0.mach.functions.val[1]'(by decide)

theorem mf0_ops : mf0.ops.val = ops0 := rfl

/-- A `StackMap` root's location (`GcLocKind`): a register or a frame slot; the saved-CSR mask
is metadata, not a location. -/
def flocOf (r : beamc_core.abi.StackMapRoot) : Option FLoc :=
  match r.loc_kind with
  | .StackSlot => some (.slot r.reg_or_slot.val.toNat)
  | .PhysReg => some (.reg r.reg_or_slot.val.toNat)
  | .SavedCsrMask => none

/-- The safepoint the call at op `k - 1` names. -/
def callSafepoint (f : BeamcCore.Mach.mach.PhysMachFunction) : Nat → Option Std.U32
  | 0 => none
  | k + 1 => match f.ops.val[k]? with
    | some (.CallFunc _ sp) => some sp
    | some (.CallRt _ sp) => some sp
    | _ => none

/-- The `StackMap` row of the call returning to op `k` of `f`: the roots of the safepoint the
call names. -/
def rootsAt (f : BeamcCore.Mach.mach.PhysMachFunction) (k : Nat) : Option (List FLoc) := do
  let sp ← callSafepoint f k
  let row ← f.safepoints.val[sp.val]?
  some (row.roots.val.filterMap flocOf)

/-- Every frame-slot root of `f`'s safepoints lies in its slot area (x86-64). -/
def slotsFitF (f : BeamcCore.Mach.mach.PhysMachFunction) : Bool :=
  f.safepoints.val.all fun row => row.roots.val.all fun r =>
    match flocOf r with
    | some (.slot o) => decide (o + 8 + 8 * (savedCsrs Arch.x86.csrs f.saved_csr_mask.val).length ≤
        f.frame_size.val)
    | _ => true

theorem rootsAt_fit {f : BeamcCore.Mach.mach.PhysMachFunction} (fits : slotsFitF f = true)
    {k : Nat} {rs : List FLoc} (h : rootsAt f k = some rs) :
    ∀ fl ∈ rs, ∀ off, fl = .slot off →
      off + 8 + 8 * (savedCsrs Arch.x86.csrs f.saved_csr_mask.val).length ≤ f.frame_size.val := by
  intro fl hfl off hoff
  subst hoff
  simp only [rootsAt, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨sp, -, row, hrow, hrs⟩ := h
  obtain rfl := (Option.some.inj hrs).symm
  obtain ⟨r, hr, hfr⟩ := List.mem_filterMap.mp hfl
  have all := List.all_eq_true.mp fits row (List.mem_of_getElem? hrow)
  have fit := List.all_eq_true.mp all r hr
  rw [hfr] at fit
  simpa using fit

def prog0 : Prog where
  funcs := [mf0.ops.val]
  consts _ := {}
  savedCsrMask g := if g = 0 then mf0.saved_csr_mask.val else 0
  frameSize g := if g = 0 then mf0.frame_size.val else 0
  funcAt _ := none
  xret := 1
  retAddr g k := if g = 0 then BeamcProofs.Sim.F0.RetAddr.retAddrX86 1 k else 0
  entryRet := 7
  literals := .empty
  stackRoots g k := if g = 0 then rootsAt mf0 k else none
  modAtom _ := mf0.mod_atom.val
  bifOfKey _ := none
  atomName n := atomTable.getD n ""
  bifFirst := fun _ _ _ => False
  nparams _ := 0

/-- The packed MFA `erlang:get_module_info/1` the moves load (atoms 25, 34, arity 1). -/
def packed0 : BitVec 64 := (4297195545#u64).bv

def thunkOf0 (n : Nat) : Option ThunkKind :=
  if n = 4294967292 then some .applyMfaPacked else none

def unpack0 (w : BitVec 64) : Option (Nat × Nat × Nat) :=
  if w = packed0 then some (25, 34, 1) else none

def exportOf0 (_ _ _ : Nat) : Option (BitVec 64) := none

abbrev tbl0 (W : Type) : AbiTable W := abiTable (W := W) Arch.x86 thunkOf0 unpack0 exportOf0

/-- The real `ProcessCtx` layout (`Sim/F0/AbiWitness.lean`, `abi.rs:95-125`). -/
abbrev abi0 : Abi := abiReal

def fc0 : FuncCert where
  fn := fn0
  modAtom := 31
  base := 4
  entry := []
  opAt pc := if pc = 4 then some 1 else if pc = 5 then some 4 else if pc = 6 then some 4
    else if pc = 7 then some 4 else none
  retOpAt _ := none
  loc pc id := if pc = 7 ∧ id = 1#u32 then some (.imm 1995) else none
  locAcross _ _ := none

def cert0 : Cert := ⟨fun g => if g = 0 then some fc0 else none⟩

/-- The lowered program: the run's lowered program in full form with the run's link
(`LinksWitness.f0Lowered`, `BackendParts.lowered` on the F0 run, #1133). -/
abbrev code0 : FullSsa.Program := BeamcProofs.Top.F0.LinksWitness.f0Lowered

def rank0 (pc : Nat) : Nat := 10 - pc

/-! ## The SSA rows -/

theorem blockPc1 : blockPc fn0 4 1 = 6 := rfl

theorem instrAt_cases {pc : Nat} {ins : ssa.SsaInstr} (h : fc0.InstrAt pc ins) :
    (pc = 4 ∧ ins = .RedsCheck 1#u32) ∨ (pc = 6 ∧ ins = .ConstAtom 1#u32 31#u32) := by
  obtain ⟨row, blk, col, hrow, hcol, rfl⟩ := h
  have hr : row < 2 := by
    have := (List.getElem?_eq_some_iff.mp hrow).1
    simpa [fc0, fn0] using this
  interval_cases row
  · have hb : blk = block0 := by simpa [fc0, fn0] using hrow.symm
    subst hb
    have hc : col < 1 := by
      have := (List.getElem?_eq_some_iff.mp hcol).1
      simpa [block0] using this
    interval_cases col
    left; simp [block0] at hcol; exact ⟨rfl, hcol.symm⟩
  · have hb : blk = block1 := by simpa [fc0, fn0] using hrow.symm
    subst hb
    have hc : col < 1 := by
      have := (List.getElem?_eq_some_iff.mp hcol).1
      simpa [block1] using this
    interval_cases col
    right; simp [block1] at hcol; exact ⟨rfl, hcol.symm⟩

theorem termAt_cases {pc : Nat} {term : ssa.SsaTerm} (h : fc0.TermAt pc term) :
    (pc = 5 ∧ term = .Jump 1#u32 (alloc.vec.Vec.new _)) ∨
      (pc = 7 ∧ term = .TailCallBif 25#u32 34#u32 (alloc.vec.Vec.from [1#u32] (by scalar_tac))) := by
  obtain ⟨row, blk, hrow, hterm, rfl⟩ := h
  have hr : row < 2 := by
    have := (List.getElem?_eq_some_iff.mp hrow).1
    simpa [fc0, fn0] using this
  interval_cases row
  · have hb : blk = block0 := by simpa [fc0, fn0] using hrow.symm
    subst hb
    exact .inl ⟨rfl, hterm.symm⟩
  · have hb : blk = block1 := by simpa [fc0, fn0] using hrow.symm
    subst hb
    exact .inr ⟨rfl, hterm.symm⟩

theorem instrAt4 : fc0.InstrAt 4 (.RedsCheck 1#u32) := ⟨0, block0, 0, rfl, rfl, rfl⟩

theorem instrAt6 : fc0.InstrAt 6 (.ConstAtom 1#u32 31#u32) := ⟨1, block1, 0, rfl, rfl, rfl⟩

theorem termAt5 : fc0.TermAt 5 (.Jump 1#u32 (alloc.vec.Vec.new _)) := ⟨0, block0, rfl, rfl, rfl⟩

theorem termAt7 :
    fc0.TermAt 7 (.TailCallBif 25#u32 34#u32 (alloc.vec.Vec.from [1#u32] (by scalar_tac))) :=
  ⟨1, block1, rfl, rfl, rfl⟩

/-! ## The program-level premises -/

theorem labelAt_lt {l : Std.U32} {k : Nat} (h : LabelAt ops0 l k) : k < 21 := by
  have := (List.getElem?_eq_some_iff.mp h).1
  simpa [ops0] using this

theorem progOk0 : ProgOk prog0 where
  labels g ops hops := by
    have hg : g = 0 := by
      have := (List.getElem?_eq_some_iff.mp hops).1
      simp [prog0] at this; omega
    subst hg
    simp only [prog0, List.getElem?_cons_zero, Option.some.injEq, mf0_ops] at hops
    subst hops
    intro l k k' h h'
    have hk := labelAt_lt h
    have hk' := labelAt_lt h'
    unfold LabelAt at h h'
    interval_cases k <;> simp [ops0] at h <;> subst h <;> interval_cases k' <;> simp_all [ops0]
  xret := rfl

theorem frameFits0 : prog0.FrameFits Arch.x86 := by
  intro f
  by_cases h : f = 0
  · subst h
    right
    decide
  · left
    simp [prog0, h]


theorem abiOk0 : AbiOk abi0 := abiOk_real

theorem traces0 : TraceReprTotal abi0 := fun _ _ _ => ⟨.nil, rfl⟩

/-! ## The certificate -/

theorem placed0 : ModuleFunctionAt p0 fn0 4 := by
  unfold ModuleFunctionAt
  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem wf0 : fc0.WellFormed Arch.x86 prog0 p0 none code0 0 where
  member := List.mem_of_getElem? fn0_shared
  placed := placed0
  modAtom := ⟨rfl, rfl⟩
  entryParams := ⟨block0, rfl, rfl⟩
  loweredInstr pc ins h := by
    rcases instrAt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, none, rfl, rfl⟩
    · exact ⟨_, none, rfl, rfl⟩
  loweredTerm pc term h := by
    rcases termAt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, rfl⟩
  boundaries pc k h := by
    simp only [fc0] at h
    split_ifs at h with h4 h5 h6 h7
    · subst h4; exact .inl ⟨_, instrAt4⟩
    · subst h5; exact .inr ⟨_, termAt5⟩
    · subst h6; exact .inl ⟨_, instrAt6⟩
    · subst h7; exact .inr ⟨_, termAt7⟩
  returnPoints pc k h := by simp [fc0] at h
  usesInstr pc ins h id hid := by
    rcases instrAt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [instrOperands] at hid
  usesTerm pc term h id hid := by
    rcases termAt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [termUses] at hid
    · simp [termUses] at hid
      subst hid
      simp [fc0]
  flowInstr pc ins h id notDest hl := by
    rcases instrAt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [fc0] at hl
    · simp only [fc0] at hl
      split_ifs at hl with hc
      · exact absurd (by simp [instrDests, hc.2]) notDest
      · simp at hl
  flowEdge pc term h target args hin blk hblk id notParam hl := by
    rcases termAt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [termEdges] at hin
      obtain ⟨rfl, -⟩ := hin
      rw [show blockPc fc0.fn fc0.base (1#u32 : Std.U32).val = 6 from blockPc1] at hl
      simp [fc0] at hl
    · simp [termEdges] at hin
  across pc ins h hcall := by
    rcases instrAt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [IsCall] at hcall
  roots pc id l k h := by simp [fc0] at h
  locs pc id l h := by
    simp only [fc0] at h
    split_ifs at h
    · cases h; trivial
  locsAcross pc id l h := by simp [fc0] at h
  parity := .inr (by decide)
  callerFrame h := by simp [Arch.x86] at h

theorem certWf0 : Cert.WellFormed Arch.x86 prog0 p0 none code0 cert0 := by
  intro g fc h
  simp only [cert0] at h
  split_ifs at h with hg
  cases h
  subst hg
  exact ⟨by simp [prog0], wf0⟩


/-! ## The rows -/

def sigs0 : SsaSym.Sigs := ⟨fun _ => none, fun _ => none⟩

theorem labelAt_unique {l : Std.U32} {k k' : Nat} (h : LabelAt ops0 l k) (h' : LabelAt ops0 l k') :
    k = k' :=
  progOk0.labels 0 ops0 rfl l k k' h h'

theorem redsOk0 : RedsRowOk Arch.x86 abi0 prog0 0 fc0 4 ops0 [] 1 where
  funcs := rfl
  start := rfl
  laid i h := absurd h (Nat.not_lt_zero _)
  movesOk := .nil
  shape := .inr ⟨14#u8, 1#i32, 5#u32, 6#u32, 13, by unfold IsGpr; decide, by decide, rfl, rfl, rfl, rfl, rfl,
    fun id l' h => by simp [fc0] at h⟩

section World

variable {W : Type}

theorem callCertYield : CallCert Arch.x86 prog0 (tbl0 W) 0 15 (.rt .Yield) where
  align := .inl rfl
  frameless h := absurd h (by decide)
  roots _ := rfl

theorem callCertMfa : CallCert Arch.x86 prog0 (tbl0 W) 0 7 (.thunk .applyMfaPacked) where
  align := .inr rfl
  frameless h := absurd h (by decide)
  roots _ := rfl

theorem rootsInFrame0 : RootsInFrame Arch.x86 prog0 0 := by
  intro p rs h fl hfl off hoff
  have fit := rootsAt_fit (f := mf0) (by decide) h fl hfl off hoff
  simpa [saveBytes, Prog.saved, prog0, Arch.x86] using fit

theorem coldOk0 : ∀ (reds : Std.U8) (imm : Std.I32) (cold : Std.U32) (kc : Nat),
    ops0[1 + ([] : List mach.MachOp).length]? = some (.AluRI .Sub reds imm) →
    ops0[1 + ([] : List mach.MachOp).length + 1]? = some (.Jcc .Le cold) → LabelAt ops0 cold kc →
    RedsColdOk Arch.x86 abi0 prog0 (tbl0 W) 0 fc0 4 [] reds.val kc
      (1 + ([] : List mach.MachOp).length + 2) := by
  intro reds imm cold kc h1 h2 h3
  simp [ops0] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  subst h2
  obtain rfl : kc = 13 := labelAt_unique h3 (by rfl)
  exact
    { ops := ⟨ops0, [.MovRR 7#u8 15#u8], [], 0#u32, 6#u32, 6#u32, [], rfl, ⟨5#u32, rfl⟩,
        fun i h => by
          obtain rfl : i = 0 := by simp at h; omega
          rfl,
        MovesOk.of_all (by simp [MoveOk, IsGpr, pinned, Arch.x86]  <;> decide),
        rfl, rfl, callCertYield,
        fun i h => absurd h (Nat.not_lt_zero _), .nil,
        rfl, rfl, rfl, rfl, fun id l' h => by simp [fc0] at h⟩
      roots := rootsInFrame0
      raFrame := fun r h => by simp [Arch.x86] at h }

theorem jumpOk5 : JumpRowOk Arch.x86 abi0 prog0 0 fc0 5 [] [] 6 true where
  ops := ⟨ops0, 4, [], 4, rfl, rfl, fun i h => absurd h (Nat.not_lt_zero _),
    .nil, .inl rfl, rfl, fun _ => ⟨rfl, rfl⟩,
    fun h => absurd h (by decide), fun id l' h => by simp [fc0] at h⟩

theorem silentOk6 : SilentRowOk fc0 6 (.ConstAtom 1#u32 31#u32) where
  form := trivial
  empty := rfl
  keep id l h hl := by
    simp only [fc0] at hl
    split_ifs at hl with hc <;> simp_all [instrDests]
  imm d hd l hl := by
    simp [instrDests] at hd
    subst hd
    simp only [fc0] at hl
    simp at hl
    subst hl
    exact ⟨1995, rfl, by decide, by decide⟩

def moves0 : List mach.MachOp :=
  [.MovRI 0#u8 1995#u64, .Store 0#u8 15#u8 104#i32, .MovRI 6#u8 4297195545#u64]

theorem tailOk7 : TailMfaRowOk Arch.x86 abi0 prog0 (tbl0 W) 0 fc0 7 25 34 [1#u32] unpack0 where
  ops := ⟨ops0, 4, moves0, 4294967292#u32, 1#u32, 0#u8, 0#i32, 2#u32, 17, 11, 6, packed0,
    [.MovRI 0#u8 19#u64], 20,
    rfl, rfl,
    fun i h => by
      have : i < 3 := by simpa [moves0] using h
      interval_cases i <;> rfl,
    MovesOk.of_all (by simp [moves0, MoveOk, IsGpr, pinned, Arch.x86, AddrOk, XOff, abi0, abiReal]  <;> decide),
    rfl, rfl, rfl, by decide, by unfold IsGpr; decide, rfl, rfl, rfl,
    .inr ⟨by decide, 8#u32, rfl, rfl, rfl⟩, rfl, rfl, by decide, rfl,
    fun i a h => by
      match i, h with
      | 0, h =>
        simp at h
        subst h
        exact ⟨by decide, rfl, .imm 1995, rfl, by decide⟩,
    fun i h => by
      obtain rfl : i = 0 := by simp at h; omega
      rfl,
    MovesOk.of_all (by simp [MoveOk, IsGpr, pinned, Arch.x86]  <;> decide),
    by decide,
    .inr ⟨by decide, 8#u32, rfl, rfl, rfl⟩, rfl, callCertMfa⟩
  roots := rootsInFrame0
  raFrame r h := by simp [Arch.x86] at h

theorem rows0 : F0Rows Arch.x86 abi0 prog0 (tbl0 W) unpack0 code0 cert0 := by
  intro g fc h
  simp only [cert0] at h
  split_ifs at h with hg
  cases h
  subst hg
  refine ⟨rank0, fun pc k hk => ?_⟩
  simp only [fc0] at hk
  split_ifs at hk with h4 h5 h6 h7
  · subst h4
    exact .inr (.inr (.inl ⟨1#u32, ops0, [], 1, instrAt4, redsOk0, coldOk0,
      fun h => by simp [fc0] at h⟩))
  · subst h5
    exact .inr (.inr (.inr (.inl ⟨1#u32, alloc.vec.Vec.new _, block1, true, termAt5, rfl,
      jumpOk5, List.nodup_nil, List.Forall₂.nil, fun _ => by decide⟩)))
  · subst h6
    exact .inr (.inl ⟨1#u32, .ConstAtom 1#u32 31#u32, sigs0, .inr (.inl ⟨31#u32, rfl⟩), rfl,
      instrAt6, silentOk6, by decide⟩)
  · subst h7
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨25#u32, 34#u32, _, termAt7, .inl tailOk7, by decide,
      rfl⟩)))))

theorem entryOk0 : EntryBodyOk Arch.x86 abi0 prog0 0 fc0 ops0 [] 0 where
  funcs := rfl
  frame := .inr ⟨by decide, ⟨8#u32, rfl, rfl⟩, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
  movesOk := .nil
  locs j id l h := by simp [fc0] at h

theorem entries0 : ∀ g fc, cert0.funcs g = some fc → EntryCert Arch.x86 abi0 prog0 (tbl0 W) g fc := by
  intro g fc h
  simp only [cert0] at h
  split_ifs at h with hg
  cases h
  subst hg
  exact ⟨ops0, [], rfl, .inl ⟨by decide, entryOk0⟩⟩

/-- **The premises of the hop hold for `module_info/0`**, but for B3's three. -/
theorem hopOk0 (hv : HeapViewWriteOutside) (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) :
    HopOk W Arch.x86 abi0 prog0 cert0 p0 none code0 thunkOf0 unpack0 exportOf0 where
  archOk := archOk_x86
  abiOk := abiOk0
  hv := hv
  functional := functional
  notNonValue := notNonValue
  pok := progOk0
  fits := frameFits0
  certWf := certWf0
  rows := rows0
  entries := entries0
  xretNe := by decide

end World

/-! ## A boot state -/

def sp0 : BitVec 64 := 4296015864
def ctx0 : BitVec 64 := 0x10000000000
def young0 : BitVec 64 := 0x20000000000
def lim0 : BitVec 64 := 4294985920

/-- `ctx.x_extra`: the overflow x registers at the bottom of the stack reservation, `8 · 240` bytes
below `stackLo` (`XExtraSep`). -/
def xe0 : BitVec 64 := 0x100000000 - 1920

def mem0 : Memory :=
  ((Memory.write64 (Memory.write64 (fun _ => 0) (ctx0 + BitVec.ofNat 64 232) xe0) sp0 7).write64
    (ctx0 + BitVec.ofNat 64 16) lim0).write64 (ctx0 + BitVec.ofNat 64 8) young0

def regs0 (r : Nat) : BitVec 64 :=
  if r = 4 then sp0 else if r = 15 then ctx0 else if r = 13 then young0 else 0

def proc0 : Proc Unit where
  ctxAddr := ctx0
  youngLo := young0
  off _ := none
  bins _ := none
  excTrace := []
  mbox := {}
  pid := ⟨0, 0, 0, 0⟩
  dict := []
  peers := []
  pendingExit := none
  liveX := 0
  world := ()

def s0 : MachEv.State Unit where
  m := { pc := 0, regs := regs0, flags := none, mem := mem0, env := prog0.consts 0 }
  func := 0
  frames := []
  outcome := .running
  stackTop := sp0 + 8
  stackLo := 0x100000000
  entered := false
  proc := proc0

def process0 : Process Unit := ⟨⟨0, 0, 0, 0⟩, 0, #[], {}, ()⟩

theorem read_hl : mem0.read64 (ctx0 + BitVec.ofNat 64 8) = young0 :=
  Memory.read64_write64_same _ _ _

theorem read_lim : mem0.read64 (ctx0 + BitVec.ofNat 64 16) = lim0 := by
  unfold mem0
  rw [read64_write64_apart _ (ctx0 + BitVec.ofNat 64 16) (ctx0 + BitVec.ofNat 64 8) _
    (apart_of_sep (by decide) (by decide) (by decide))]
  exact Memory.read64_write64_same _ _ _

theorem read_ra : mem0.read64 sp0 = 7 := by
  unfold mem0
  rw [read64_write64_apart _ sp0 (ctx0 + BitVec.ofNat 64 8) _
      (apart_of_sep (by decide) (by decide) (by decide)),
    read64_write64_apart _ sp0 (ctx0 + BitVec.ofNat 64 16) _
      (apart_of_sep (by decide) (by decide) (by decide))]
  exact Memory.read64_write64_same _ _ _

theorem off_le {f : CtxField} (hf : CtxReal abi0 f) : abi0.ctxOff f ≤ 232 := by
  cases f <;> simp_all [abi0, abiReal, CtxReal] <;> omega

theorem sep0 : Separated Arch.x86 abi0 s0 := by
  refine ⟨?_, ?_, ?_, by decide, ?_, fun _ _ _ => rfl⟩
  rotate_right
  · show (mem0.read64 (ctx0 + BitVec.ofNat 64 8)).toNat + 2 ^ 31 ≤ 2 ^ 64
    rw [read_hl]; decide
  · show (regs0 13).toNat ≤ (mem0.read64 (ctx0 + BitVec.ofNat 64 8)).toNat
    rw [read_hl]; decide
  · left; decide
  · intro f hf
    have hle := off_le hf
    show (ctx0 + BitVec.ofNat 64 (abi0.ctxOff f)).toNat + 8 ≤ 2 ^ 64 ∧
      ((ctx0 + BitVec.ofNat 64 (abi0.ctxOff f)).toNat + 8 ≤ young0.toNat ∨
        (mem0.read64 (ctx0 + BitVec.ofNat 64 8)).toNat ≤
          (ctx0 + BitVec.ofNat 64 (abi0.ctxOff f)).toNat) ∧
      ((ctx0 + BitVec.ofNat 64 (abi0.ctxOff f)).toNat + 8 ≤ (0x100000000 : BitVec 64).toNat ∨
        (sp0 + 8).toNat ≤ (ctx0 + BitVec.ofNat 64 (abi0.ctxOff f)).toNat)
    have e : (ctx0 + BitVec.ofNat 64 (abi0.ctxOff f)).toNat = 0x10000000000 + abi0.ctxOff f := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show abi0.ctxOff f < 2 ^ 64 by omega),
        show ctx0.toNat = 0x10000000000 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e]
    have : young0.toNat = 0x20000000000 := by decide
    have : (sp0 + 8).toNat = 4296015872 := by decide
    omega

theorem read_xe : mem0.read64 (ctx0 + BitVec.ofNat 64 232) = xe0 := by
  unfold mem0
  rw [read64_write64_apart _ (ctx0 + BitVec.ofNat 64 232) (ctx0 + BitVec.ofNat 64 8) _
      (apart_of_sep (by decide) (by decide) (by decide)),
    read64_write64_apart _ (ctx0 + BitVec.ofNat 64 232) (ctx0 + BitVec.ofNat 64 16) _
      (apart_of_sep (by decide) (by decide) (by decide)),
    read64_write64_apart _ (ctx0 + BitVec.ofNat 64 232) sp0 _
      (apart_of_sep (by decide) (by decide) (by decide))]
  exact Memory.read64_write64_same _ _ _

/-- The overflow buffer sits right below `stackLo`, apart from the young generation and `ctx`. -/
theorem xsep0 : XExtraSep abi0 prog0 s0 := by
  refine ⟨?_, .inl (by decide), ?_, fun _ _ h => by simp [s0, proc0, prog0, ConstArea.empty] at h,
    fun _ _ h => by simp [s0, proc0] at h⟩
  · show (mem0.read64 (ctx0 + BitVec.ofNat 64 232)).toNat + 8 * (256 - 16) =
      (0x100000000 : BitVec 64).toNat
    rw [read_xe]; decide
  · intro f hf
    right
    have hle := off_le hf
    show (0x100000000 : BitVec 64).toNat ≤ (ctx0 + BitVec.ofNat 64 (abi0.ctxOff f)).toNat
    have e : (ctx0 + BitVec.ofNat 64 (abi0.ctxOff f)).toNat = 0x10000000000 + abi0.ctxOff f := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show abi0.ctxOff f < 2 ^ 64 by omega),
        show ctx0.toNat = 0x10000000000 by decide]
      exact Nat.mod_eq_of_lt (by omega)
    rw [e]
    have : (0x100000000 : BitVec 64).toNat = 0x100000000 := by decide
    omega

/-- The boot state has no heap outside the young generation and `prog0` no constant area, so the
old words are in memory and separated vacuously. -/
theorem off0 : OffInMem prog0 s0 ∧ OffSeparated abi0 prog0 s0 :=
  ⟨fun _ _ h => by simp [s0, proc0, prog0, ConstArea.empty] at h, fun _ h => by simp [s0, proc0, prog0, ConstArea.empty] at h⟩

/-- The boot state has no off-heap binaries, so they are in memory and separated vacuously. -/
theorem bins0 : BinsInMem s0 ∧ BinsSeparated abi0 s0 :=
  ⟨fun _ _ h => by simp [s0, proc0] at h, fun _ _ h => by simp [s0, proc0] at h⟩

/-- **A boot state** of `module_info/0` with no arguments: `MachEv.Init` and the boot facts. -/
theorem init0 {runtime : Runtime Unit} :
    Init Arch.x86 abi0 prog0 0 s0 ∧ BootOk Arch.x86 abi0 prog0 runtime s0 fc0 process0 [] ∧
      cert0.funcs s0.func = some fc0 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, by decide, by decide, by decide, by decide,
    ?_, ?_, sep0, off0.1, off0.2, bins0.1, bins0.2, xsep0⟩, ⟨rfl, fun j id r v h => by simp [fc0] at h, fun id x h => ?_,
    ⟨[], .done _, List.Forall₂.nil⟩⟩, rfl⟩
  · show mem0.read64 sp0 = 7
    exact read_ra
  · show 0x100000000 + 18544 + 16 ≤ (mem0.read64 (ctx0 + BitVec.ofNat 64 16)).toNat
    rw [read_lim]; decide
  · show (mem0.read64 (ctx0 + BitVec.ofNat 64 16)).toNat ≤ sp0.toNat
    rw [read_lim]; decide
  · simp [operand, FullSsa.Operand.read] at h


/-- **The hop for `module_info/0`**: with B3's three premises and the source's safety, `f0_hop` gives the simulation from the boot state `s0`. -/
theorem f0_hop_module_info0 (hv : HeapViewWriteOutside) (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) (runtime : Runtime Unit) (one : runtime.OneProcess)
    (applyFree : F0ApplyFree runtime prog0) (exportsFree : ExportsApplyFree runtime code0)
    (safe : SafeFrom (FullSsa.step runtime code0)
      (State.initial ⟨fc0.modAtom, fc0.base⟩ process0 [])) :
    ∃ hop : RankedSimulationRel (MachEvStep Arch.x86 abi0 prog0 (tbl0 Unit) runtime)
        (MachEv.Ends Arch.x86 abi0 prog0 (tbl0 Unit))
        (stepEdge (resumeStep (FullSsa.step runtime code0)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code0)))),
      hop.related s0 (State.initial ⟨fc0.modAtom, fc0.base⟩ process0 []) [] ∧
      ∀ {m s owed}, hop.related m s owed → MachEv.Guard Arch.x86 abi0 prog0 (tbl0 Unit) m :=
  f0_hop (hopOk0 hv functional notNonValue) applyFree exportsFree (frameEnterTotal_x86 frameFits0) (init0 (runtime := runtime)).1 (init0 (runtime := runtime)).2.2 (init0 (runtime := runtime)).2.1 one.arrivalsOk safe


/-! ## The source is safe from its entry -/

theorem row4 : (code0.blocks 31)[4]? = some (.control (.checkReductions (1#u32).val)) := by
  obtain ⟨blk, res, hrow, hlow⟩ := wf0.instr_row instrAt4
  rw [lowered_reds hlow] at hrow
  exact hrow

theorem row5 : (code0.blocks 31)[5]? =
    some (.control (.condBr (.constant (.bool true)) ⟨6, []⟩ ⟨6, []⟩)) := by
  obtain ⟨blk, hrow, hlow⟩ := wf0.term_row termAt5
  rw [(lowered_jump (b := block1) rfl hlow).2] at hrow
  exact hrow

theorem row6 : ∃ v, (code0.blocks 31)[6]? =
    some (.prim ⟨.move, [.constant v], [slot [] 1#u32], none⟩) := by
  obtain ⟨blk, res, hrow, hlow⟩ := wf0.instr_row instrAt6
  obtain ⟨v, rfl, -⟩ := const_cases (sigs := sigs0) (f := fn0) (d := 1#u32)
    (ins := .ConstAtom 1#u32 31#u32) (.inr (.inl ⟨31#u32, rfl⟩))
    (show SsaSym.RowTyped sigs0 fn0 (.ConstAtom 1#u32 31#u32) from rfl) hlow
  exact ⟨v, hrow⟩

theorem row7 : (code0.blocks 31)[7]? = some (.control (.callImport (25#u32).val (34#u32).val
    ([1#u32].map (operand [])) .tail)) := by
  obtain ⟨blk, hrow, hlow⟩ := wf0.term_row termAt7
  rw [lowered_tail hlow] at hrow
  exact hrow

open FullSsa in
/-- **`SafeFrom` for the witness**: the reduction check, the jump, the constant and the builtin
tail call each take a step (the tail call ends, whatever the builtin does). -/
theorem safe0 (runtime : Runtime Unit) :
    SafeFrom (FullSsa.step runtime code0) (State.initial ⟨fc0.modAtom, fc0.base⟩ process0 []) := by
  set t0 : FullMachine.State Unit := State.initial ⟨fc0.modAtom, fc0.base⟩ process0 [] with ht0
  obtain ⟨tr1, t1, h0, -, hp1, -, hh1, -, hs1, -, -⟩ := step_reds runtime code0 t0 row4
  have r5' : (code0.blocks t1.frame.point.modAtom)[t1.frame.point.pc]? =
      some (.control (.condBr (.constant (.bool true)) ⟨6, []⟩ ⟨6, []⟩)) := by
    rw [hp1]; exact row5
  obtain ⟨pairs, rel, hedge⟩ := execEdge_spec runtime t1 ⟨6, []⟩ (fun q h => by cases h)
  obtain rfl : pairs = [] := by cases rel; rfl
  obtain ⟨tr2, t2, hj, -, hp2, -, hh2, -, hs2, -, -⟩ :=
    jump_spec runtime (t1.withRegs (([] : List (Nat × FullVal)).foldl
      (fun (r : RegFile) (p : Nat × FullVal) => r.write p.1 p.2) t1.frame.regs)) 6
  have h1 : FullSsa.step runtime code0 t1 = .next tr2 t2 := by
    rw [← hj]
    show _ = FullMachine.jump runtime _ (Edge.target ⟨6, []⟩)
    rw [← hedge]
    simp only [FullSsa.step, State.currentModule, r5', exec, execTerm, Operand.read, ite_true]
  obtain ⟨v, r6⟩ := row6
  have r6' : (code0.blocks t2.frame.point.modAtom)[t2.frame.point.pc]? =
      some (.prim ⟨.move, [.constant v], [slot [] 1#u32], none⟩) := by
    rw [hp2]; show (code0.blocks t1.frame.point.modAtom)[6]? = _
    rw [hp1]; exact r6
  have h2 := step_move runtime code0 t2 r6'
  set t3 := t2.advance.withRegs (t2.frame.regs.write (slot [] 1#u32) v) with ht3
  have r7' : (code0.blocks t3.frame.point.modAtom)[t3.frame.point.pc]? =
      some (.control (.callImport (25#u32).val (34#u32).val ([1#u32].map (operand [])) .tail)) := by
    show (code0.blocks t2.frame.point.modAtom)[t2.frame.point.pc + 1]? = _
    rw [hp2]; show (code0.blocks t1.frame.point.modAtom)[7]? = _
    rw [hp1]; exact row7
  have reads : ([1#u32].map (operand [])).mapM (FullSsa.Operand.read t3.frame.regs) =
      some [v] := by
    simp [t3, operand, FullSsa.Operand.read, FullMachine.State.withRegs, FullMachine.State.advance,
      FullMachine.State.atPc, RegFile.write]
  obtain ⟨trc, -, h3⟩ := step_tail_bif runtime code0 t3 r7' reads (by simp [Runtime.isApply]) rfl
    (by show t2.frame.handlers = []; rw [hh2]; show t1.frame.handlers = []; rw [hh1]; rfl)
    (by show t2.stack = []; rw [hs2]; show t1.stack = []; rw [hs1]; rfl)
  obtain ⟨last, fin, hd⟩ : ∃ last fin, FullSsa.step runtime code0 t3 = .done last fin := by
    rw [h3]; split <;> exact ⟨_, _, rfl⟩
  intro n trace s seg
  cases seg with
  | nil => rw [h0]; simp
  | cons first rest =>
    rw [resumeStep_next h0] at first
    cases first
    cases rest with
    | nil => rw [h1]; simp
    | cons first2 rest2 =>
      rw [resumeStep_next h1] at first2
      cases first2
      cases rest2 with
      | nil => rw [h2]; simp
      | cons first3 rest3 =>
        rw [resumeStep_next h2] at first3
        cases first3
        cases rest3 with
        | nil => rw [hd]; simp
        | cons first4 _ =>
          rw [resumeStep_done hd] at first4
          cases first4

/-- **The hop for `module_info/0`, safety discharged**: only B3's three premises remain. -/
theorem f0_hop_module_info0_safe (hv : HeapViewWriteOutside) (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) (runtime : Runtime Unit)
    (applyFree : F0ApplyFree runtime prog0) (exportsFree : ExportsApplyFree runtime code0) (one : runtime.OneProcess) :
    ∃ hop : RankedSimulationRel (MachEvStep Arch.x86 abi0 prog0 (tbl0 Unit) runtime)
        (MachEv.Ends Arch.x86 abi0 prog0 (tbl0 Unit))
        (stepEdge (resumeStep (FullSsa.step runtime code0)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code0)))),
      hop.related s0 (State.initial ⟨fc0.modAtom, fc0.base⟩ process0 []) [] ∧
      ∀ {m s owed}, hop.related m s owed → MachEv.Guard Arch.x86 abi0 prog0 (tbl0 Unit) m :=
  f0_hop_module_info0 hv functional notNonValue runtime one applyFree exportsFree (safe0 runtime)


/-- **Row 22 for `module_info/0`**: the hop's related states each step, end, or are at a
permitted middle terminal (`f0_hop_live` with `traces0` and `frameEnterTotal_x86`). -/
theorem f0_hop_live_module_info0 (hv : HeapViewWriteOutside) (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) (runtime : Runtime Unit)
    (applyFree : F0ApplyFree runtime prog0) (exportsFree : ExportsApplyFree runtime code0) (one : runtime.OneProcess) :
    ∃ hop : RankedSimulationRel (MachEvStep Arch.x86 abi0 prog0 (tbl0 Unit) runtime)
        (MachEv.Ends Arch.x86 abi0 prog0 (tbl0 Unit))
        (stepEdge (resumeStep (FullSsa.step runtime code0)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code0)))),
      hop.related s0 (State.initial ⟨fc0.modAtom, fc0.base⟩ process0 []) [] ∧
      (∀ {m s owed}, hop.related m s owed → MachEv.Guard Arch.x86 abi0 prog0 (tbl0 Unit) m) ∧
      ∀ {m s owed}, hop.related m s owed →
        (¬ ∃ trace m', MachEvStep Arch.x86 abi0 prog0 (tbl0 Unit) runtime m trace m') →
        (¬ ∃ last final, MachEv.Ends Arch.x86 abi0 prog0 (tbl0 Unit) m last final) →
        ¬ MidStop Arch.x86 abi0 prog0 (tbl0 Unit) m →
        ∃ n trace s', Segment (resumeStep (FullSsa.step runtime code0)) s n trace s' ∧
          FullSsa.step runtime code0 s' = .stuck :=
  f0_hop_live (hopOk0 hv functional notNonValue) applyFree exportsFree traces0 (frameEnterTotal_x86 frameFits0)
    (init0 (runtime := runtime)).1 (init0 (runtime := runtime)).2.2 (init0 (runtime := runtime)).2.1 one.arrivalsOk (safe0 runtime)

end BeamcProofs.Sim.F0.Witness
