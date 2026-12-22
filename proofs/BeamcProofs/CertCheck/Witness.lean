import BeamcProofs.CertCheck.Eval

/-!
# R10 witness: `check_mach` accepts a real certificate (`= ok VALID`)

The non-vacuity witness for `CheckMachSound` (pre-requisite A, lead 12-13 19:58): the extracted
`certcheck_mach::path_check::check_mach` returns `VALID` on the certificate of
`certcheck_mach`'s own accepting test `accepts_max_and_rejects_wrong_return` — `max(a, b)` on
`I64`, one segment `cmp r0, r1; jl L1; ret r0; L1: ret r1`, two paths, the branch justified by
the word rule `W_I64_CMP`. The nodes are interned by the extracted `intern` exactly as the test's
`max_seg` does, into an empty arena with a small table (`ar0`). Evaluated by `cbv`.
-/

namespace BeamcProofs.CertCheck.Witness

open Aeneas Aeneas.Std Result BeamcCore.CertCheck beamc_core
open scoped BeamcProofs.CertCheck.Eval

set_option maxRecDepth 131072
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

abbrev Node := BeamcCore.Opt.ssa_sym.sym.Node

def vec {α : Type} (rows : List α) (bounded : rows.length ≤ Usize.max := by scalar_tac) :
    alloc.vec.Vec α :=
  alloc.vec.Vec.from rows bounded

/-- `NONE` (`u32::MAX`). -/
def none32 : Std.U32 := 4294967295#u32

/-- `in_reg 0`, `in_reg 1`, `in_flags` (`Opaque` with the reserved codes). -/
def inReg0 : Node := .Opaque 509607936#u32 none32 none32
def inReg1 : Node := .Opaque 509607937#u32 none32 none32
def inFlags : Node := .Opaque 61863#u32 none32 none32

/-- `max(a, b)` on `I64`: block 0 compares and branches; blocks 1 / 2 return `b` / `a`. -/
def maxFn : BeamcCore.Opt.ssa.SsaFunction where
  id := (0#u32 : Std.U32)
  mod_atom := 0#u32
  fun_atom := 0#u32
  arity := 2#u16
  conv := .Boxed
  param_types := vec []
  ret_types := vec [.Term]
  blocks := vec [
    { id := (0#u32 : Std.U32), params := vec [(0#u32 : Std.U32), (1#u32 : Std.U32)],
      instrs := vec [.CmpLt (2#u32 : Std.U32) (0#u32 : Std.U32) (1#u32 : Std.U32)],
      term := .Branch (2#u32 : Std.U32) (1#u32 : Std.U32) (vec []) (2#u32 : Std.U32) (vec []) },
    { id := (1#u32 : Std.U32), params := vec [], instrs := vec [],
      term := .Return (vec [(1#u32 : Std.U32)]) },
    { id := (2#u32 : Std.U32), params := vec [], instrs := vec [],
      term := .Return (vec [(0#u32 : Std.U32)]) }]
  val_types := vec [.I64, .I64, .Bool]

def contract : BeamcCore.Opt.certfmt.ContractExt where
  copies := vec []
  claims := vec []
  pending := vec []
  avail := vec []
  live := vec []
  mach := { frame_live := false, flags := none, reds_owed := false, must_yield := false }
  -- the x86-64 CSRs at their entry words, as the Rust test's `contract` adds them (C1, #1754)
  mach_locs := vec [(.Reg 0#u32, .Val 1#u8 (.Val 0#u32)), (.Reg 1#u32, .Val 1#u8 (.Val 1#u32)),
    (.Reg 3#u32, .EntryWord 3#u32), (.Reg 5#u32, .EntryWord 5#u32), (.Reg 12#u32, .EntryWord 12#u32)]

def decision : BeamcCore.Opt.certfmt.Decision := .FromTgtWord 1#u32 6#u16 0#u32 0#u32

def pathExt : BeamcCore.Opt.certfmt.PathExt where
  pairs := vec []
  decisions := vec [decision]
  tgt_decisions := vec []
  infeasible_fact := none32
  word_premises := vec []
  derive_steps := vec []

def pathCert (arm tb : Std.U32) : BeamcCore.Opt.opt_verify.cut.PathCert where
  g_blocks := vec [0#u32]
  g_arms := vec [arm]
  f_blocks := vec [0#u32, tb]
  f_arms := vec [arm, 0#u32]
  «end» := .Exit

def maxCert : BeamcCore.Opt.certfmt.Cert where
  cut := {
    cuts := vec [(0#u32, 0#u32)]
    paths := vec [pathCert 0#u32 1#u32, pathCert 1#u32 2#u32]
    inv := vec [{ eqs := vec [], facts := vec [] }]
    pure := vec [] }
  contracts := vec [contract]
  paths := vec [pathExt, pathExt]
  cut_rank := vec [0#u32]

def abi : certcheck_mach.path_check.Abi where
  arg_locs := vec [.Reg 0#u32, .Reg 1#u32]
  names := vec []
  heap_reg := none32
  stack_lo := 0#i64
  stack_hi := 0#i64
  csr_slots := vec []
  reg_roles := vec [0#u32, 1#u32, 2#u32, 3#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32, 12#u32, 32#u32, 33#u32, 34#u32, 35#u32, 36#u32, 37#u32, 38#u32, 39#u32, 40#u32, 41#u32, 42#u32, 43#u32, 44#u32, 45#u32, 10#u32, 11#u32, 46#u32, 47#u32, 13#u32, 14#u32, 4#u32, 15#u32]

def step (kind : opt_verify.seg.StepKind) (writes : alloc.vec.Vec opt_verify.seg.Write)
    (next : Std.U32) : opt_verify.seg.SymStep :=
  { kind, writes, fails := none32, exit := none32, next }

/-- The segment of `max_seg` over the nodes the arena returned. -/
def maxSeg (r0 r1 cmp cond : Std.U32) : opt_verify.seg.Segment where
  steps := vec [
    step .Float (vec [{ loc := .Flags, val := cmp }]) 1#u32,
    step (.Branch cond 2#u32 3#u32) (vec []) none32,
    step .End (vec []) none32,
    step .End (vec []) none32]
  ends := vec [(2#u32, .Return (vec [r1])), (3#u32, .Return (vec [r0]))]

/-- An empty arena with a 16-slot table (a power of two, as `Arena::grow` keeps it; `grow`
doubles it as nodes are interned). `Arena::new`'s 1024-slot table is too large for `cbv`; the
table size changes no node id or verdict, only where the hash probes land. -/
def ar0 : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec []
  table := vec (List.replicate 16 none32)
  fresh := 0#u32
  overflow := false

/-- `vals` for `maxFn`: one verified fact per value, all `Any` (as the Rust test's `any_facts`;
`check_mach_listed` refuses a `vals` whose length is not `val_types.len()` with CC_FORMAT). -/
def anyVals : Slice BeamcCore.Opt.witness.ValFact :=
  Slice.from [.Any, .Any, .Any] (by scalar_tac)

/-- The test's run: intern the segment's nodes as `max_seg` does, then `check_mach`. -/
def run : Result Std.U8 := do
  let (r0, ar) ← ssa_sym.sym.Arena.intern ar0 inReg0
  let (r1, ar) ← ssa_sym.sym.Arena.intern ar inReg1
  let (cmp, ar) ← ssa_sym.sym.Arena.intern ar (.Sub r0 r1)
  let (fl, ar) ← ssa_sym.sym.Arena.intern ar inFlags
  let (cond, ar) ← ssa_sym.sym.Arena.intern ar (.SetCC 2#u8 fl fl)
  let (code, _) ← certcheck_mach.path_check.check_mach ar maxFn anyVals
    (Slice.from [maxSeg r0 r1 cmp cond] (by scalar_tac)) maxCert abi
  ok code

-- One declaration per host width, so that each evaluation has its own heartbeat budget.
theorem run_valid32 (h : System.Platform.numBits = 32) : run = ok 0#u8 := by
  unfold run
  conv_lhs => cbv
  rfl

theorem run_valid64 (h : System.Platform.numBits = 64) : run = ok 0#u8 := by
  unfold run
  conv_lhs => cbv
  rfl

/-- **The witness**: `check_mach` accepts `max`'s certificate (`VALID = 0`). -/
theorem run_valid : run = ok 0#u8 :=
  System.Platform.numBits_eq.elim run_valid32 run_valid64

/-- The test's rejected twin: the returns swapped (`ret r1` on the `a < b` arm's partner). -/
def runSwapped : Result Std.U8 := do
  let (r0, ar) ← ssa_sym.sym.Arena.intern ar0 inReg0
  let (r1, ar) ← ssa_sym.sym.Arena.intern ar inReg1
  let (cmp, ar) ← ssa_sym.sym.Arena.intern ar (.Sub r0 r1)
  let (fl, ar) ← ssa_sym.sym.Arena.intern ar inFlags
  let (cond, ar) ← ssa_sym.sym.Arena.intern ar (.SetCC 2#u8 fl fl)
  let (code, _) ← certcheck_mach.path_check.check_mach ar maxFn anyVals
    (Slice.from [maxSeg r1 r0 cmp cond] (by scalar_tac)) maxCert abi
  ok code

-- One declaration per host width, so that each evaluation has its own heartbeat budget.
theorem runSwapped_rejected32 (h : System.Platform.numBits = 32) : runSwapped = ok 44#u8 := by
  unfold runSwapped
  conv_lhs => cbv
  rfl

theorem runSwapped_rejected64 (h : System.Platform.numBits = 64) : runSwapped = ok 44#u8 := by
  unfold runSwapped
  conv_lhs => cbv
  rfl

/-- **The witness discriminates**: the swapped-return segment is rejected with `CC_END` (44),
as the Rust test asserts. -/
theorem runSwapped_rejected : runSwapped = ok 44#u8 :=
  System.Platform.numBits_eq.elim runSwapped_rejected32 runSwapped_rejected64


end BeamcProofs.CertCheck.Witness
