/-
# F0: the hop's premises hold for `module_info/0` (non-vacuity)

`module_info() -> erlang:get_module_info(m)` as `crates/beamc-core/src/mach_verify/linear/tests.rs`
builds it (function 0 of `f0_functions`), lowered by `lower_function` and selected for x86-64 at
`e4216409` (`select_function`; `linear_check` accepts it). Transcribed here:

* the lowered SSA function (`fn0`: `RedsCheck 1; ConstAtom v0 'm'; TailCallBif erlang:get_module_info/1 [v0]`);
* its 21 selected Mach ops (`ops0`: `FrameEnter 8`, the reduction check with its `cold_yield`
  fragment at label 4, the moves into `x0` and the packed MFA, `CallFunc ApplyMfaPacked`, the
  return check, `FrameExit`, the tail jump to `beamc_xret`, and `cold_propagate` at label 1);
* its certificate (`fc0`): boundaries `0 ↦ 1`, `1 ↦ 4`, `2 ↦ 4`, and `v0` at row 2 as the
  immediate `ENC 'm' = 11` (`skip_def`).

For every premise of `HopOk` but the three B3 premises (below), an instance is constructed
(`hopOk0`), and a boot state satisfying `MachEv.Init` and `BootOk` is exhibited (`init0`). The
evaluation is by `decide` / `rfl` (`native_decide` is banned by `audit.sh`).

**Not instantiated** (one line each):
* `HeapViewWriteOutside`, `FullReprFunctional`, `FullReprNotNonValue`: named premises, unproved in
  this tree (B3's PR); statements about every heap view and every word, not facts of this
  function; `hopOk0` takes them as hypotheses.
* (`SafeFrom` of the lowered program from its entry is proved, `safe0`: the reduction check, the
  constant and the builtin tail call each step, whatever the builtin returns.)

The `Abi` (`abi0`) is `beamc_core::abi`'s `ProcessCtx` layout (`abi.rs:95-125`, cited per field),
`xRegs` (`CTX_X_REG_COUNT`), the class codes, and `stackGuard` (`STACK_GUARD − CTX_X_EXTRA_COUNT·8`).
**Modelled, not the runtime's** (not instantiated from the real object):
* `abi0.traceRepr`: the erased trace only (the trace decoding is opaque in Lean, R-RT-Raise);
* `abi0.growExit`: `exit` with an atom whose index is not the runtime's `system_limit`;
* `code0.exports`: every key `.builtin` (the lowered program's link is not modelled);
* `thunkOf0` / `unpack0` / `exportOf0`: the thunk id and packed MFA the selected code uses, no
  compiled exports (F0: the builtin has none);
* `prog0`'s `consts`, `retAddr`, `entryRet`, `literals`, `funcAt`, `xret`: unused by this
  function's code, chosen freely (`xret = 1 ≠ 0`, `funcAt` empty so `ProgOk.xret` holds);
* the boot state `s0`: SP, `stackLo`, `stackTop`, `ctx`, the young generation and
  `stack_limit` are chosen to satisfy `Init` (SP entry-aligned, `stack_limit` between the guard
  above `stackLo` and SP, `stackLo ≥ 2^31 + 64`, `ctx` and the young generation away from the
  stack and each other); the boot return address is `entryRet`.
-/
import BeamcProofs.Sim.F0.Hop

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.Witness

open beamc_core BeamcProofs.Spec FullMachine BeamcProofs.Top BeamcCore.Opt
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot instrExt termBlockExt blockPc
  programLink functionExt ModuleFunctionAt instrOperands instrDests)
open MachEv MachRel BeamcProofs.Sim.F0

set_option maxRecDepth 8192

/-! ## The function -/

def atomTable : List String :=
  ["m", "erlang", "get_module_info", "module_info", "length", "function_clause", "ok", "error"]

def block0 : ssa.SsaBlock :=
  ⟨0#u32, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.RedsCheck 1#u32, .ConstAtom 0#u32 0#u32] (by scalar_tac),
    .TailCallBif 1#u32 2#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac))⟩

def fn0 : ssa.SsaFunction :=
  ⟨0#u32, 0#u32, 3#u32, 0#u16, .Boxed, alloc.vec.Vec.new _,
    alloc.vec.Vec.from [.Term] (by scalar_tac),
    alloc.vec.Vec.from [block0] (by scalar_tac),
    alloc.vec.Vec.from [.Term] (by scalar_tac)⟩

def p0 : ssa.SsaProgram :=
  ⟨alloc.vec.Vec.from atomTable (by simp [atomTable]; scalar_tac), alloc.vec.Vec.from [fn0] (by scalar_tac),
    alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

/-- The selected x86-64 code, pinned by the Rust test
`mach_verify::linear::tests::module_info0_selection_is_the_lean_witness`; change both together. -/
def ops0 : List mach.MachOp :=
  [.FrameEnter 8#u32,
   .AluRI .Sub 14#u8 1#i32,
   .Jcc .Le 4#u32,
   .Label 5#u32,
   .MovRI 0#u8 11#u64,
   .Store 0#u8 15#u8 104#i32,
   .MovRI 6#u8 4295098369#u64,
   .CallFunc 4294967292#u32 1#u32,
   .CmpRI 0#u8 0#i32,
   .Jcc .Eq 1#u32,
   .FrameExit 8#u32,
   .TailJmpInd 0#u8,
   .Trap,
   .Label 4#u32,
   .MovRR 7#u8 15#u8,
   .CallRt .Yield 0#u32,
   .Jmp 5#u32,
   .Label 1#u32,
   .MovRI 0#u8 19#u64,
   .FrameExit 8#u32,
   .Ret]

def prog0 : Prog where
  funcs := [ops0]
  consts _ := {}
  savedCsrMask _ := 0
  frameSize g := if g = 0 then 8 else 0
  funcAt _ := none
  xret := 1
  retAddr _ _ := 0
  entryRet := 7
  literals _ := none
  stackRoots g k := if g = 0 ∧ (k = 8 ∨ k = 16) then some [] else none
  modAtom _ := 0
  bifOfKey _ := none
  atomName n := atomTable.getD n ""

/-- The packed MFA `erlang:get_module_info/1` the moves load. -/
def packed0 : BitVec 64 := (4295098369#u64).bv

def thunkOf0 (n : Nat) : Option ThunkKind :=
  if n = 4294967292 then some .applyMfaPacked else none

def unpack0 (w : BitVec 64) : Option (Nat × Nat × Nat) :=
  if w = packed0 then some (1, 2, 1) else none

def exportOf0 (_ _ _ : Nat) : Option (BitVec 64) := none

abbrev tbl0 : AbiTable Unit := abiTable Arch.x86 thunkOf0 unpack0 exportOf0

/-- The `ProcessCtx` layout of `crates/beamc-core/src/abi.rs`. -/
def abi0 : Abi where
  ctxOff
    | .heapTop => 0x00      -- abi.rs:95  CTX_OFF_HEAP_TOP
    | .heapLimit => 0x08    -- abi.rs:96  CTX_OFF_HEAP_LIMIT
    | .stackLimit => 0x10   -- abi.rs:97  CTX_OFF_STACK_LIMIT
    | .redsLeft => 0x20     -- abi.rs:99  CTX_OFF_REDS_LEFT
    | .excClass => 0x30     -- abi.rs:101 CTX_OFF_EXC_CLASS
    | .excReason => 0x38    -- abi.rs:102 CTX_OFF_EXC_REASON
    | .excTrace => 0x40     -- abi.rs:103 CTX_OFF_EXC_TRACE
    | .savedPc => 0x50      -- abi.rs:105 CTX_OFF_SAVED_PC
    | .savedSp => 0x58      -- abi.rs:106 CTX_OFF_SAVED_SP
    | .xReg i => 0x68 + 8 * i  -- abi.rs:108 CTX_OFF_X_REGS (x register i at 0x68 + 8 i)
  xRegs := 16  -- abi.rs:109 CTX_X_REG_COUNT
  -- abi.rs:122-125 EXC_NONE 0, EXC_THROW 1, EXC_ERROR 2, EXC_EXIT 3
  excClassOf w :=
    if w = 1 then some .throw else if w = 2 then some .error else if w = 3 then some .exit
    else none
  -- Modelled, not the runtime's: the trace decoding (R-RT-Raise) is opaque in Lean; the erased
  -- trace only (`ExitStacktraceErased`, temporary).
  traceRepr _ _ _ st := st = .nil
  -- Modelled, not the runtime's: `exit(system_limit)` (exports.rs:897-899); the atom index of
  -- `system_limit` in the runtime's table is not modelled here.
  growExit := ⟨.exit, .atom 0, .nil⟩
  -- exports.rs:875 STACK_GUARD = STACK_LOW_WATER (asm_ctx.rs:45, 16 KiB) + 4096 = 20480, less
  -- CTX_X_EXTRA_COUNT * 8 = 240 * 8 = 1920 (abi.rs:118, #1092)
  stackGuard := 18560

def fc0 : FuncCert where
  fn := fn0
  modAtom := 0
  base := 0
  entry := []
  opAt pc := if pc = 0 then some 1 else if pc = 1 then some 4 else if pc = 2 then some 4 else none
  retOpAt _ := none
  loc pc id := if pc = 2 ∧ id = 0#u32 then some (.imm 11) else none
  locAcross _ _ := none

def cert0 : Cert := ⟨fun g => if g = 0 then some fc0 else none⟩

/-- The lowered program: module 0's rows are `fn0`'s full-form lowering. -/
def code0 : FullSsa.Program where
  blocks _ := (functionExt atomTable fn0 0 (programLink p0)).getD #[]
  exports _ _ _ := .builtin

def rank0 (pc : Nat) : Nat := 10 - pc

/-! ## The SSA rows -/

theorem instrAt_cases {pc : Nat} {ins : ssa.SsaInstr} (h : fc0.InstrAt pc ins) :
    (pc = 0 ∧ ins = .RedsCheck 1#u32) ∨ (pc = 1 ∧ ins = .ConstAtom 0#u32 0#u32) := by
  obtain ⟨row, blk, col, hrow, hcol, rfl⟩ := h
  have hr : row < 1 := by
    have := (List.getElem?_eq_some_iff.mp hrow).1
    simpa [fc0, fn0] using this
  obtain rfl : row = 0 := by omega
  have hb : blk = block0 := by simpa [fc0, fn0] using hrow.symm
  subst hb
  have hc : col < 2 := by
    have := (List.getElem?_eq_some_iff.mp hcol).1
    simpa [block0] using this
  interval_cases col
  · left; simp [block0] at hcol; exact ⟨rfl, hcol.symm⟩
  · right; simp [block0] at hcol; exact ⟨rfl, hcol.symm⟩

theorem termAt_cases {pc : Nat} {term : ssa.SsaTerm} (h : fc0.TermAt pc term) :
    pc = 2 ∧ term = .TailCallBif 1#u32 2#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac)) := by
  obtain ⟨row, blk, hrow, hterm, rfl⟩ := h
  have hr : row < 1 := by
    have := (List.getElem?_eq_some_iff.mp hrow).1
    simpa [fc0, fn0] using this
  obtain rfl : row = 0 := by omega
  have hb : blk = block0 := by simpa [fc0, fn0] using hrow.symm
  subst hb
  exact ⟨rfl, hterm.symm⟩

theorem instrAt0 : fc0.InstrAt 0 (.RedsCheck 1#u32) := ⟨0, block0, 0, rfl, rfl, rfl⟩

theorem instrAt1 : fc0.InstrAt 1 (.ConstAtom 0#u32 0#u32) := ⟨0, block0, 1, rfl, rfl, rfl⟩

theorem termAt2 :
    fc0.TermAt 2 (.TailCallBif 1#u32 2#u32 (alloc.vec.Vec.from [0#u32] (by scalar_tac))) :=
  ⟨0, block0, rfl, rfl, rfl⟩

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
    simp only [prog0, List.getElem?_cons_zero, Option.some.injEq] at hops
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
    simp [prog0, Prog.saved, savedCsrs, Arch.x86]
  · left
    simp [prog0, h]

theorem bifOnly0 : F0ApplyBifOnly prog0 exportOf0 := fun _ _ _ _ => rfl

theorem abiOk0 : AbiOk abi0 where
  apart f g hne hf hg := by
    cases f <;> cases g <;> simp_all [abi0, CtxReal] <;> omega
  small f hf := by
    cases f <;> simp_all [abi0, CtxReal] <;> omega
  noClassZero := rfl

theorem erased0 : ExitStacktraceErased abi0 := fun _ _ _ _ h => h

theorem traces0 : TraceReprTotal abi0 := fun _ _ _ => ⟨.nil, rfl⟩

/-! ## The certificate -/

theorem placed0 : ModuleFunctionAt p0 fn0 0 := by
  unfold ModuleFunctionAt
  exact List.mem_cons_self ..

theorem wf0 : fc0.WellFormed Arch.x86 prog0 p0 code0 0 where
  member := List.mem_singleton_self _
  placed := placed0
  modAtom := ⟨rfl, rfl⟩
  entryParams := ⟨block0, rfl, rfl⟩
  loweredInstr pc ins h := by
    rcases instrAt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, none, rfl, rfl⟩
    · exact ⟨_, none, rfl, rfl⟩
  loweredTerm pc term h := by
    obtain ⟨rfl, rfl⟩ := termAt_cases h
    exact ⟨_, rfl, rfl⟩
  boundaries pc k h := by
    simp only [fc0] at h
    split_ifs at h with h0 h1 h2
    · subst h0; exact .inl ⟨_, instrAt0⟩
    · subst h1; exact .inl ⟨_, instrAt1⟩
    · subst h2; exact .inr ⟨_, termAt2⟩
  returnPoints pc k h := by simp [fc0] at h
  usesInstr pc ins h id hid := by
    rcases instrAt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [instrOperands] at hid
  usesTerm pc term h id hid := by
    obtain ⟨rfl, rfl⟩ := termAt_cases h
    simp [termUses] at hid
    subst hid
    simp [fc0]
  flowInstr pc ins h id notDest hl := by
    rcases instrAt_cases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [fc0] at hl
    · simp only [fc0] at hl
      split_ifs at hl with hc
      · exact absurd (by simp [instrDests, hc.2]) notDest
      · simp at hl
  flowEdge pc term h target args hin := by
    obtain ⟨rfl, rfl⟩ := termAt_cases h
    simp [termEdges] at hin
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

theorem certWf0 : Cert.WellFormed Arch.x86 prog0 p0 code0 cert0 := by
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

theorem redsOk0 : RedsRowOk Arch.x86 abi0 prog0 0 fc0 0 ops0 [] 1 where
  funcs := rfl
  start := rfl
  laid i h := absurd h (Nat.not_lt_zero _)
  movesOk op h := absurd h List.not_mem_nil
  shape := .inr ⟨14#u8, 1#i32, 4#u32, 5#u32, 13, by unfold IsGpr; decide, by decide, rfl, rfl, rfl, rfl, rfl,
    fun id l' h => by simp [fc0] at h⟩

theorem callCertYield : CallCert Arch.x86 prog0 tbl0 0 15 (.rt .Yield) where
  align := .inl rfl
  frameless h := by simp [prog0] at h
  roots _ := by simp [prog0]

theorem callCertMfa : CallCert Arch.x86 prog0 tbl0 0 7 (.thunk .applyMfaPacked) where
  align := .inr rfl
  frameless h := by simp [prog0] at h
  roots _ := by simp [prog0]

theorem rootsInFrame0 : RootsInFrame Arch.x86 prog0 0 := by
  intro p rs h fl hfl off hoff
  simp only [prog0] at h
  split_ifs at h <;> simp_all

theorem coldOk0 : ∀ (reds : Std.U8) (imm : Std.I32) (cold : Std.U32) (kc : Nat),
    ops0[1 + ([] : List mach.MachOp).length]? = some (.AluRI .Sub reds imm) →
    ops0[1 + ([] : List mach.MachOp).length + 1]? = some (.Jcc .Le cold) → LabelAt ops0 cold kc →
    RedsColdOk Arch.x86 abi0 prog0 tbl0 0 fc0 0 [] reds.val kc
      (1 + ([] : List mach.MachOp).length + 2) := by
  intro reds imm cold kc h1 h2 h3
  simp [ops0] at h1 h2
  obtain ⟨rfl, rfl⟩ := h1
  subst h2
  obtain rfl : kc = 13 := labelAt_unique h3 (by rfl)
  exact
    { ops := ⟨ops0, [.MovRR 7#u8 15#u8], [], 0#u32, 5#u32, 5#u32, [], rfl, ⟨4#u32, rfl⟩,
        fun i h => by
          obtain rfl : i = 0 := by simp at h; omega
          rfl,
        by simp [MoveOk, IsGpr, pinned, Arch.x86]  <;> decide,
        rfl, by simp [prog0], callCertYield,
        fun i h => absurd h (Nat.not_lt_zero _), fun op h => absurd h List.not_mem_nil,
        rfl, rfl, rfl, rfl, fun id l' h => by simp [fc0] at h⟩
      roots := rootsInFrame0
      raFrame := fun r h => by simp [Arch.x86] at h }

theorem silentOk1 : SilentRowOk fc0 1 (.ConstAtom 0#u32 0#u32) where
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
    exact ⟨11, rfl, by decide, by decide⟩

def moves0 : List mach.MachOp :=
  [.MovRI 0#u8 11#u64, .Store 0#u8 15#u8 104#i32, .MovRI 6#u8 4295098369#u64]

theorem tailOk2 : TailMfaRowOk Arch.x86 abi0 prog0 tbl0 0 fc0 2 1 2 [0#u32] unpack0 where
  ops := ⟨ops0, 4, moves0, 4294967292#u32, 1#u32, 0#u8, 0#i32, 1#u32, 17, 11, 6, packed0,
    [.MovRI 0#u8 19#u64], 20,
    rfl, rfl,
    fun i h => by
      have : i < 3 := by simpa [moves0] using h
      interval_cases i <;> rfl,
    by simp [moves0, MoveOk, IsGpr, pinned, Arch.x86, AddrOk, XOff, abi0]  <;> decide,
    rfl, rfl, rfl, by decide, by unfold IsGpr; decide, rfl, rfl, rfl,
    .inr ⟨by simp [prog0], 8#u32, rfl, rfl, rfl⟩, rfl, rfl, by decide, rfl,
    fun i a h => by
      match i, h with
      | 0, h =>
        simp at h
        subst h
        exact ⟨by decide, rfl, .imm 11, rfl, by decide⟩,
    fun i h => by
      obtain rfl : i = 0 := by simp at h; omega
      rfl,
    by simp [MoveOk, IsGpr, pinned, Arch.x86]  <;> decide,
    by decide,
    .inr ⟨by simp [prog0], 8#u32, rfl, rfl, rfl⟩, rfl, callCertMfa⟩
  roots := rootsInFrame0
  raFrame r h := by simp [Arch.x86] at h

theorem rows0 : F0Rows Arch.x86 abi0 prog0 tbl0 unpack0 code0 cert0 := by
  intro g fc h
  simp only [cert0] at h
  split_ifs at h with hg
  cases h
  subst hg
  refine ⟨rank0, fun pc k hk => ?_⟩
  simp only [fc0] at hk
  split_ifs at hk with h0 h1 h2
  · subst h0
    exact .inr (.inr (.inl ⟨1#u32, ops0, [], 1, instrAt0, redsOk0, coldOk0,
      fun h => by simp [fc0] at h⟩))
  · subst h1
    exact .inr (.inl ⟨0#u32, .ConstAtom 0#u32 0#u32, sigs0, .inr (.inl ⟨0#u32, rfl⟩), rfl,
      instrAt1, silentOk1, by decide⟩)
  · subst h2
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨1#u32, 2#u32, _, termAt2, tailOk2, by decide,
      rfl⟩)))))

theorem entryOk0 : EntryBodyOk Arch.x86 abi0 prog0 0 fc0 ops0 [] 0 where
  funcs := rfl
  frame := .inr ⟨by simp [prog0], ⟨8#u32, rfl, rfl⟩, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
  movesOk op h := absurd h List.not_mem_nil
  locs j id l h := by simp [fc0] at h

theorem entries0 : ∀ g fc, cert0.funcs g = some fc → EntryCert Arch.x86 abi0 prog0 tbl0 g fc := by
  intro g fc h
  simp only [cert0] at h
  split_ifs at h with hg
  cases h
  subst hg
  exact ⟨ops0, [], rfl, .inl ⟨by simp [prog0, abi0], entryOk0⟩⟩

/-- **The premises of the hop hold for `module_info/0`**, but for B3's three. -/
theorem hopOk0 (hv : HeapViewWriteOutside) (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) :
    HopOk Unit Arch.x86 abi0 prog0 cert0 p0 code0 thunkOf0 unpack0 exportOf0 where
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
  bifOnly := bifOnly0
  xretNe := by decide

/-! ## A boot state -/

def sp0 : BitVec 64 := 4296015864
def ctx0 : BitVec 64 := 0x10000000000
def young0 : BitVec 64 := 0x20000000000
def lim0 : BitVec 64 := 4294985920

def mem0 : Memory :=
  ((Memory.write64 (fun _ => 0) sp0 7).write64 (ctx0 + BitVec.ofNat 64 16) lim0).write64
    (ctx0 + BitVec.ofNat 64 8) young0

def regs0 (r : Nat) : BitVec 64 :=
  if r = 4 then sp0 else if r = 15 then ctx0 else if r = 13 then young0 else 0

def proc0 : Proc Unit where
  ctxAddr := ctx0
  youngLo := young0
  off _ := none
  bins _ := none
  excTrace := []
  mailbox := []
  cursor := 0
  dict := []
  peers := []
  xExtra := []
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

theorem off_le {f : CtxField} (hf : CtxReal abi0 f) : abi0.ctxOff f ≤ 224 := by
  cases f <;> simp_all [abi0, CtxReal] <;> omega

theorem sep0 : Separated Arch.x86 abi0 s0 := by
  refine ⟨?_, ?_, ?_⟩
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

/-- **A boot state** of `module_info/0` with no arguments: `MachEv.Init` and the boot facts. -/
theorem init0 :
    Init Arch.x86 abi0 prog0 0 s0 ∧ BootOk Arch.x86 abi0 prog0 s0 fc0 process0 [] ∧
      cert0.funcs s0.func = some fc0 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, by decide, by decide, by decide, by decide,
    ?_, ?_, sep0⟩, ⟨rfl, fun j id r v h => by simp [fc0] at h, fun id x h => ?_, rfl,
    List.Forall₂.nil⟩, rfl⟩
  · show mem0.read64 sp0 = 7
    exact read_ra
  · show 0x100000000 + 18560 ≤ (mem0.read64 (ctx0 + BitVec.ofNat 64 16)).toNat
    rw [read_lim]; decide
  · show (mem0.read64 (ctx0 + BitVec.ofNat 64 16)).toNat ≤ sp0.toNat
    rw [read_lim]; decide
  · simp [operand, FullSsa.Operand.read] at h


/-- **The hop for `module_info/0`**: with B3's three premises, `ExitStacktraceErased`
(temporary) and the source's safety, `f0_hop` gives the simulation from the boot state `s0`. -/
theorem f0_hop_module_info0 (hv : HeapViewWriteOutside) (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) (runtime : Runtime Unit)
    (safe : SafeFrom (FullSsa.step runtime code0)
      (State.initial ⟨fc0.modAtom, fc0.base⟩ process0 [])) :
    ∃ hop : RankedSimulationRel (MachEvStep Arch.x86 abi0 prog0 tbl0 runtime)
        (MachEv.Ends Arch.x86 abi0 prog0 tbl0)
        (stepEdge (resumeStep (FullSsa.step runtime code0)))
        (stepEnds (resumeStep (FullSsa.step runtime code0))),
      hop.related s0 (State.initial ⟨fc0.modAtom, fc0.base⟩ process0 []) [] ∧
      ∀ {m s owed}, hop.related m s owed → MachEv.Guard Arch.x86 abi0 prog0 tbl0 m :=
  f0_hop (hopOk0 hv functional notNonValue) erased0 init0.1 init0.2.2 init0.2.1 safe


/-! ## The source is safe from its entry -/

theorem row0 : (code0.blocks 0)[0]? = some (.control (.checkReductions (1#u32).val)) := by
  obtain ⟨blk, res, hrow, hlow⟩ := wf0.instr_row instrAt0
  rw [lowered_reds hlow] at hrow
  exact hrow

theorem row1 : ∃ v, (code0.blocks 0)[1]? =
    some (.prim ⟨.move, [.constant v], [slot [] 0#u32], none⟩) := by
  obtain ⟨blk, res, hrow, hlow⟩ := wf0.instr_row instrAt1
  obtain ⟨v, rfl, -⟩ := const_cases (sigs := sigs0) (f := fn0) (d := 0#u32)
    (ins := .ConstAtom 0#u32 0#u32) (.inr (.inl ⟨0#u32, rfl⟩))
    (show SsaSym.RowTyped sigs0 fn0 (.ConstAtom 0#u32 0#u32) from rfl) hlow
  exact ⟨v, hrow⟩

theorem row2 : (code0.blocks 0)[2]? = some (.control (.callImport (1#u32).val (2#u32).val
    ([0#u32].map (operand [])) .tail)) := by
  obtain ⟨blk, hrow, hlow⟩ := wf0.term_row termAt2
  rw [lowered_tail hlow] at hrow
  exact hrow

/-- **`SafeFrom` for the witness**: the reduction check, the constant and the builtin tail call
each take a step (the tail call ends, whatever the builtin does). -/
theorem safe0 (runtime : Runtime Unit) :
    SafeFrom (FullSsa.step runtime code0) (State.initial ⟨fc0.modAtom, fc0.base⟩ process0 []) := by
  set t0 : FullMachine.State Unit := State.initial ⟨fc0.modAtom, fc0.base⟩ process0 [] with ht0
  obtain ⟨tr1, t1, h0, -, hp1, hr1, hh1, -, hs1, -, -⟩ := step_reds runtime code0 t0 row0
  obtain ⟨v, r1⟩ := row1
  have r1' : (code0.blocks t1.frame.point.modAtom)[t1.frame.point.pc]? =
      some (.prim ⟨.move, [.constant v], [slot [] 0#u32], none⟩) := by
    rw [hp1]; exact r1
  have h1 := step_move runtime code0 t1 r1'
  set t2 := t1.advance.withRegs (t1.frame.regs.write (slot [] 0#u32) v) with ht2
  have r2' : (code0.blocks t2.frame.point.modAtom)[t2.frame.point.pc]? =
      some (.control (.callImport (1#u32).val (2#u32).val ([0#u32].map (operand [])) .tail)) := by
    show (code0.blocks t1.frame.point.modAtom)[t1.frame.point.pc + 1]? = _
    rw [hp1]; exact row2
  have reads : ([0#u32].map (operand [])).mapM (FullSsa.Operand.read t2.frame.regs) =
      some [v] := by
    simp [t2, operand, FullSsa.Operand.read, FullMachine.State.withRegs, FullMachine.State.advance,
      FullMachine.State.atPc, RegFile.write]
  obtain ⟨trc, -, h2⟩ := step_tail_bif runtime code0 t2 r2' reads rfl
    (by show t1.frame.handlers = []; rw [hh1]; rfl) (by show t1.stack = []; rw [hs1]; rfl)
  obtain ⟨last, fin, hd⟩ : ∃ last fin, FullSsa.step runtime code0 t2 = .done last fin := by
    rw [h2]; split <;> exact ⟨_, _, rfl⟩
  intro n trace s seg
  cases seg with
  | nil => rw [h0]; simp
  | cons first rest =>
    rw [resumeStep_next h0] at first
    cases first
    cases rest with
    | nil => rw [h1]; simp
    | cons first' rest' =>
      rw [resumeStep_next h1] at first'
      cases first'
      cases rest' with
      | nil => rw [hd]; simp
      | cons first'' _ =>
        rw [resumeStep_done hd] at first''
        cases first''

/-- **The hop for `module_info/0`, safety discharged**: only B3's three premises and
`ExitStacktraceErased` (temporary) remain. -/
theorem f0_hop_module_info0_safe (hv : HeapViewWriteOutside) (functional : FullReprFunctional)
    (notNonValue : FullReprNotNonValue) (runtime : Runtime Unit) :
    ∃ hop : RankedSimulationRel (MachEvStep Arch.x86 abi0 prog0 tbl0 runtime)
        (MachEv.Ends Arch.x86 abi0 prog0 tbl0)
        (stepEdge (resumeStep (FullSsa.step runtime code0)))
        (stepEnds (resumeStep (FullSsa.step runtime code0))),
      hop.related s0 (State.initial ⟨fc0.modAtom, fc0.base⟩ process0 []) [] ∧
      ∀ {m s owed}, hop.related m s owed → MachEv.Guard Arch.x86 abi0 prog0 tbl0 m :=
  f0_hop_module_info0 hv functional notNonValue runtime (safe0 runtime)

end BeamcProofs.Sim.F0.Witness
