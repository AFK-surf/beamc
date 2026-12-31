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
  reg_roles := vec [0#u32, 1#u32, 2#u32, 3#u32, 5#u32, 6#u32, 7#u32, 8#u32, 9#u32, 12#u32, 32#u32, 33#u32, 34#u32, 35#u32, 36#u32, 37#u32, 38#u32, 39#u32, 40#u32, 41#u32, 42#u32, 43#u32, 44#u32, 45#u32, 10#u32, 11#u32, 46#u32, 47#u32, 13#u32, 14#u32]
  lit_tuples := vec []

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

/-- `max`'s segments over `arPre`'s nodes. -/
def segsMax : Slice opt_verify.seg.Segment :=
  Slice.from [maxSeg 0#u32 1#u32 2#u32 4#u32] (by scalar_tac)

/-- No BIF keys. -/
def bifsMax : Slice (Std.U32 × Std.U32 × Std.Usize) := Slice.from [] (by scalar_tac)

/-- The arena after `max_seg`'s interning: `r0, r1, cmp, fl, cond`. -/
def arPre : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec [inReg0, inReg1, .Sub 0#u32 1#u32, inFlags, .SetCC 2#u8 3#u32 3#u32]
  table := vec [4#u32, none32, none32, 3#u32, 0#u32, 1#u32, none32, none32, 2#u32, none32, none32, none32, none32, none32, none32, none32]
  fresh := 0#u32
  overflow := false

/-- The arena after path 0. Path 1 interns no new node, so it is also the arena after path 1. -/
def arEnd : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec [inReg0, inReg1, .Sub 0#u32 1#u32, inFlags, .SetCC 2#u8 3#u32 3#u32,
    .Val 0#u32, .Val 1#u32, .Csr 3#u8, .Csr 5#u8, .Csr 12#u8, .Sub 5#u32 6#u32,
    .SetCC 2#u8 5#u32 6#u32, .Op 6#u16 5#u32 6#u32]
  table := vec [4#u32, 6#u32, 9#u32, none32, 0#u32, none32, none32, 12#u32, 11#u32, none32, none32, none32, none32, none32, none32, none32,
    7#u32, none32, none32, 3#u32, none32, 1#u32, 8#u32, 10#u32, 2#u32, none32, none32, none32, 5#u32, none32, none32, none32]
  fresh := 0#u32
  overflow := false

/-! The evaluation is cut at the checker's calls, so that each declaration has its own heartbeat
budget: one per path, one for `check_mach_listed` around them, two for `arena_facts_ok` on the end
arena, one for `check_mach` around that, each for a 32- and a 64-bit host. -/

theorem path0_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.path arPre maxFn segsMax maxCert 0#usize 0#usize bifsMax abi 7#u64
      = ok (0#u8, arEnd, 14#u64) := by
  conv_lhs => cbv
  rfl

theorem path0_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.path arPre maxFn segsMax maxCert 0#usize 0#usize bifsMax abi 7#u64
      = ok (0#u8, arEnd, 14#u64) := by
  conv_lhs => cbv
  rfl

theorem path1_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.path arEnd maxFn segsMax maxCert 1#usize 0#usize bifsMax abi 21#u64
      = ok (0#u8, arEnd, 28#u64) := by
  conv_lhs => cbv
  rfl

theorem path1_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.path arEnd maxFn segsMax maxCert 1#usize 0#usize bifsMax abi 21#u64
      = ok (0#u8, arEnd, 28#u64) := by
  conv_lhs => cbv
  rfl

section Listed
attribute [local cbv_opaque] certcheck_mach.path_check.path

theorem listed_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.check_mach_listed arPre maxFn anyVals segsMax maxCert abi
      = ok (0#u8, arEnd) := by
  have h0 := path0_32 h
  have h1 := path1_32 h
  conv at h0 => lhs; cbv
  conv at h1 => lhs; cbv
  conv_lhs => cbv
  rw [h0]
  conv_lhs => cbv
  rw [h1]
  conv_lhs => cbv
  rfl

theorem listed_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.check_mach_listed arPre maxFn anyVals segsMax maxCert abi
      = ok (0#u8, arEnd) := by
  have h0 := path0_64 h
  have h1 := path1_64 h
  conv at h0 => lhs; cbv
  conv at h1 => lhs; cbv
  conv_lhs => cbv
  rw [h0]
  conv_lhs => cbv
  rw [h1]
  conv_lhs => cbv
  rfl

end Listed

/-- `check_mach_listed` accepts `max`'s certificate. -/
theorem listed_ok :
    certcheck_mach.path_check.check_mach_listed arPre maxFn anyVals segsMax maxCert abi
      = ok (0#u8, arEnd) :=
  System.Platform.numBits_eq.elim listed_32 listed_64

/-- A new key bitmap, its first word apart. `arena_facts_ok` and `val_keys_distinct` each start one
of `MAX_NODES / 64 + 1 = 16385` words, which `cbv` must not write out: `max`'s keys are all in the
first word. -/
theorem bitmap_new (n : Std.Usize) (hn : 0 < n.val) :
    ∃ (rest : List Std.U64) (p : (0#u64 :: rest).length ≤ Usize.max),
      alloc.vec.Vec.resize core.clone.CloneU64 (alloc.vec.Vec.new Std.U64) n 0#u64
        = ok (alloc.vec.Vec.from (0#u64 :: rest) p) := by
  obtain ⟨m, hm⟩ : ∃ m, n.val = m + 1 := ⟨n.val - 1, by omega⟩
  refine ⟨List.replicate m 0#u64, by
    simp only [List.length_cons, List.length_replicate]; scalar_tac, ?_⟩
  have hlen : (alloc.vec.Vec.new Std.U64).length = 0 := rfl
  have hval : (alloc.vec.Vec.new Std.U64).val = [] := rfl
  have hcl : core.clone.CloneU64.clone 0#u64 = ok 0#u64 := rfl
  unfold alloc.vec.Vec.resize
  simp only [hlen, Nat.not_lt_zero, ↓reduceIte, hcl, Bind.bind, bind_ok]
  apply congrArg ok
  apply alloc.vec.Vec.ext
  simp only [alloc.vec.Vec.from_val, hval, hm]
  change ([] : List Std.U64).resize (m + 1) 0#u64 = 0#u64 :: List.replicate m 0#u64
  simp [List.resize, List.replicate_succ]

section Facts
attribute [local cbv_opaque] alloc.vec.Vec.resize

theorem valKeys_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.val_keys_distinct arEnd = ok true := by
  obtain ⟨rest, p, hb⟩ := bitmap_new 16385#usize (by scalar_tac)
  conv at hb => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv

theorem valKeys_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.val_keys_distinct arEnd = ok true := by
  obtain ⟨rest, p, hb⟩ := bitmap_new 16385#usize (by scalar_tac)
  conv at hb => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv

attribute [local cbv_opaque] certcheck_mach.val_keys_distinct

theorem arenaFacts_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.arena_facts_ok arEnd = ok true := by
  obtain ⟨rest, p, hb⟩ := bitmap_new 16385#usize (by scalar_tac)
  have hv := valKeys_32 h
  conv at hb => lhs; cbv
  conv at hv => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv
  rw [hv]

theorem arenaFacts_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.arena_facts_ok arEnd = ok true := by
  obtain ⟨rest, p, hb⟩ := bitmap_new 16385#usize (by scalar_tac)
  have hv := valKeys_64 h
  conv at hb => lhs; cbv
  conv at hv => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv
  rw [hv]

end Facts

/-- The end arena passes `arena_facts_ok`. -/
theorem arenaFacts_ok : certcheck_mach.arena_facts_ok arEnd = ok true :=
  System.Platform.numBits_eq.elim arenaFacts_32 arenaFacts_64

/-- `max_seg`'s interning: the nodes `r0`, `r1`, `cmp`, `cond` and the arena. -/
def maxPre : Result (Std.U32 × Std.U32 × Std.U32 × Std.U32 × BeamcCore.Opt.ssa_sym.sym.Arena) := do
  let (r0, ar) ← ssa_sym.sym.Arena.intern ar0 inReg0
  let (r1, ar) ← ssa_sym.sym.Arena.intern ar inReg1
  let (cmp, ar) ← ssa_sym.sym.Arena.intern ar (.Sub r0 r1)
  let (fl, ar) ← ssa_sym.sym.Arena.intern ar inFlags
  let (cond, ar) ← ssa_sym.sym.Arena.intern ar (.SetCC 2#u8 fl fl)
  ok (r0, r1, cmp, cond, ar)

theorem maxPre_32 (h : System.Platform.numBits = 32) :
    maxPre = ok (0#u32, 1#u32, 2#u32, 4#u32, arPre) := by
  unfold maxPre
  conv_lhs => cbv
  rfl

theorem maxPre_64 (h : System.Platform.numBits = 64) :
    maxPre = ok (0#u32, 1#u32, 2#u32, 4#u32, arPre) := by
  unfold maxPre
  conv_lhs => cbv
  rfl

theorem maxPre_ok : maxPre = ok (0#u32, 1#u32, 2#u32, 4#u32, arPre) :=
  System.Platform.numBits_eq.elim maxPre_32 maxPre_64

/-- The test's run: intern the segment's nodes as `max_seg` does, then `check_mach`. -/
def run : Result Std.U8 := do
  let (r0, r1, cmp, cond, ar) ← maxPre
  let (code, _) ← certcheck_mach.path_check.check_mach ar maxFn anyVals
    (Slice.from [maxSeg r0 r1 cmp cond] (by scalar_tac)) maxCert abi
  ok code

section Check
attribute [local cbv_opaque] certcheck_mach.path_check.check_mach_listed
  certcheck_mach.arena_facts_ok

theorem check_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.check_mach arPre maxFn anyVals segsMax maxCert abi
      = ok (0#u8, arEnd) := by
  have hl := listed_ok
  have hf := arenaFacts_ok
  conv at hl => lhs; cbv
  conv at hf => lhs; cbv
  conv_lhs => cbv
  rw [hl]
  conv_lhs => cbv
  rw [hf]
  conv_lhs => cbv
  rfl

theorem check_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.check_mach arPre maxFn anyVals segsMax maxCert abi
      = ok (0#u8, arEnd) := by
  have hl := listed_ok
  have hf := arenaFacts_ok
  conv at hl => lhs; cbv
  conv at hf => lhs; cbv
  conv_lhs => cbv
  rw [hl]
  conv_lhs => cbv
  rw [hf]
  conv_lhs => cbv
  rfl

end Check

/-- `check_mach` accepts `max`'s certificate. -/
theorem check_ok : certcheck_mach.path_check.check_mach arPre maxFn anyVals segsMax maxCert abi
    = ok (0#u8, arEnd) :=
  System.Platform.numBits_eq.elim check_32 check_64

/-- **The witness**: the test's run accepts `max`'s certificate (`VALID = 0`). -/
theorem run_valid : run = ok 0#u8 := by
  unfold run
  rw [maxPre_ok]
  refine (Aeneas.Std.bind_ok _ _).trans ?_
  change Aeneas.Std.bind
    (certcheck_mach.path_check.check_mach arPre maxFn anyVals segsMax maxCert abi)
    (fun r => ok r.1) = _
  rw [check_ok]
  exact Aeneas.Std.bind_ok _ _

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
