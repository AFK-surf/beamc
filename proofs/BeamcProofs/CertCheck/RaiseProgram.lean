import BeamcProofs.CertCheck.Witness

/-!
# A program that raises (`CUT-WITNESS`: `STEP-RAISED`, `WHOLE-STEP`; P1)

The module `wit_atom`, lowered and selected for x86-64 under `CERTIFIED_BUILD`
(`beamc_bench::headline::selected_program`), with the certificates of `beamc_oracle::cut_cert::cert_for`; the driver
was not run:

```erlang
g(a) -> a.
f(X) -> g(X), ok.
```

`f(error)` calls `g`, whose only clause does not match, so `g` raises `function_clause` out of both functions.
Here are the lowered program, the selected code and the certificates, as the Rust compiler produced them
(at `d5fb38cd2`, #2359's head of 2026-12-25; `module_info/0,1` and the functions they call left out; `f/1` is
function 1). `check_program_cut` in Rust accepts them.
`RouteB/Checker/RaiseRun.lean` is the run.
-/

namespace BeamcProofs.CertCheck.RaiseProgram

open Aeneas Aeneas.Std beamc_core
open BeamcProofs.CertCheck.Witness (vec none32)

/-- The compiler's fixed atoms, then the module's. -/
def atomTable : alloc.vec.Vec String := vec [
    "false", "true", "ok", "error", "undefined", "badarg", "badarith", "badmatch", "function_clause",
    "case_clause", "if_clause", "undef", "badarity", "badfun", "badmap", "badkey", "badrecord", "system_limit",
    "normal", "kill", "killed", "exit", "throw", "nil", "dynamic_code_loading_disabled", "erlang", "!",
    "try_clause", "all", "error_handler", "undefined_function", "wit_atom", "g", "a", "f", "module_info",
    "get_module_info"]

/-- `g(a) -> a.`: block 1 is the `function_clause` arm. -/
def gSsa : BeamcCore.Opt.ssa.SsaFunction where
  id := (0#u32 : Std.U32)
  mod_atom := 31#u32
  fun_atom := 32#u32
  arity := 1#u16
  conv := .Boxed
  param_types := vec [.Term]
  ret_types := vec [.Term]
  blocks := vec [
    { id := (0#u32 : Std.U32), params := vec [0#u32],
      instrs := vec [.RedsCheck 1#u32],
      term := .Jump 2#u32 (vec [0#u32]) },
    { id := (1#u32 : Std.U32), params := vec [],
      instrs := vec [.Line 3#u32, .ConstAtom 2#u32 8#u32],
      term := .Raise 2#u64 2#u32 },
    { id := (2#u32 : Std.U32), params := vec [1#u32],
      instrs := vec [.ConstAtom 3#u32 33#u32, .Prim (vec [4#u32]) (.Cmp .EqExact) (vec [1#u32, 3#u32]) none],
      term := .Branch 4#u32 3#u32 (vec []) 1#u32 (vec []) },
    { id := (3#u32 : Std.U32), params := vec [],
      instrs := vec [],
      term := .Return (vec [1#u32]) }]
  val_types := vec [.Term, .Term, .Term, .Term, .Bool]

def gLow : BeamcCore.Mach.lower_rt.LowFunction where
  ssa := gSsa
  safepoints := vec [
    { block := 0#u32, instr := 0#u32, line := 0#u32, roots := vec [(0#u32, .TaggedTerm)] },
    { block := 1#u32, instr := 2#u32, line := 3#u32, roots := vec [] }]

/-- `f(X) -> g(X), ok.` -/
def fSsa : BeamcCore.Opt.ssa.SsaFunction where
  id := (1#u32 : Std.U32)
  mod_atom := 31#u32
  fun_atom := 34#u32
  arity := 1#u16
  conv := .Boxed
  param_types := vec [.Term]
  ret_types := vec [.Term]
  blocks := vec [
    { id := (0#u32 : Std.U32), params := vec [0#u32],
      instrs := vec [.RedsCheck 1#u32],
      term := .Jump 1#u32 (vec [0#u32]) },
    { id := (1#u32 : Std.U32), params := vec [1#u32],
      instrs := vec [.CallDirect (vec [3#u32]) 0#u32 (vec [1#u32]) none, .ConstAtom 4#u32 2#u32],
      term := .Return (vec [4#u32]) }]
  val_types := vec [.Term, .Term, .Term, .Term, .Term]

def fLow : BeamcCore.Mach.lower_rt.LowFunction where
  ssa := fSsa
  safepoints := vec [
    { block := 0#u32, instr := 0#u32, line := 0#u32, roots := vec [(0#u32, .TaggedTerm)] },
    { block := 1#u32, instr := 0#u32, line := 0#u32, roots := vec [] }]

/-- The lowered program: `g` is function 0, `f` function 1, and `f/1` is exported. -/
def low : BeamcCore.Mach.lower_rt.LowProgram where
  atom_table := atomTable
  functions := vec [gLow, fLow]
  exports := vec [((31#u32 : Std.U32), (34#u32 : Std.U32), (1#u32 : Std.U32), (1#u32 : Std.U32))]
  literals := vec []
  on_load := vec []
  records := vec []

/-- The selected code of `g`. -/
def gOps : List mach.MachOp := [
    .FrameEnter 8#u32, .MovRR 0#u8 7#u8, .AluRI .Sub 14#u8 1#i32, .Jcc .Le 7#u32, .Label 8#u32,
    .CmpRI 0#u8 2123#i32, .Jcc .Ne 1#u32, .FrameExit 8#u32, .Ret, .Trap, .Label 1#u32, .MovRI 0#u8 523#u64,
    .MovRR 2#u8 0#u8, .MovRR 7#u8 15#u8, .MovRI 6#u8 2#u64, .CallRt .Raise 1#u32, .Jmp 4#u32, .Label 7#u32,
    .Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8, .CallRt .Yield 0#u32, .Load 0#u8 4#u8 0#i32, .Jmp 8#u32,
    .Label 4#u32, .MovRI 0#u8 19#u64, .FrameExit 8#u32, .Ret]

def gMach : BeamcCore.Mach.mach.PhysMachFunction where
  id := (0#u32 : Std.U32)
  mod_atom := 31#u32
  fun_atom := 32#u32
  arity := 1#u16
  nparams := 1#u32
  nrets := 1#u32
  frame_size := 8#u32
  saved_csr_mask := 0#u8
  num_labels := 9#u32
  ops := vec gOps (by simp only [gOps, List.length_cons, List.length_nil]; scalar_tac)
  jump_tables := vec []
  safepoints := vec [
    { line := 0#u32, roots := vec [{ loc_kind := .StackSlot, root_kind := .TaggedTerm, reg_or_slot := 0#i16 }] },
    { line := 3#u32, roots := vec [] }]
  regalloc := {
    func := (0#u32 : Std.U32), frame_size := 0#u32,
    assignments := vec [(0#u32, .Reg 0#u8), (1#u32, .Reg 0#u8), (2#u32, .Reg 0#u8), (3#u32, .Reg 1#u8), (4#u32, .Reg 1#u8)] }
  regalloc_source := .BaselineAfterRejectedWitness
  prims := vec []

/-- The selected code of `f`. -/
def fOps : List mach.MachOp := [
    .Lea 10#u8 4#u8 (-40)#i32, .Load 11#u8 15#u8 16#i32, .CmpRR 10#u8 11#u8, .Jcc .Ult 3#u32, .Label 4#u32,
    .FrameEnter 8#u32, .MovRR 0#u8 7#u8, .AluRI .Sub 14#u8 1#i32, .Jcc .Le 5#u32, .Label 6#u32,
    .MovRR 7#u8 0#u8, .CallFunc 0#u32 1#u32, .CmpRI 0#u8 19#i32, .Jcc .Eq 2#u32, .MovRI 0#u8 139#u64,
    .FrameExit 8#u32, .Ret, .Trap, .Label 3#u32, .GrowStack 8#u32, .Jmp 4#u32, .Label 5#u32,
    .Store 0#u8 4#u8 0#i32, .MovRR 7#u8 15#u8, .CallRt .Yield 0#u32, .Load 0#u8 4#u8 0#i32, .Jmp 6#u32,
    .Label 2#u32, .MovRI 0#u8 19#u64, .FrameExit 8#u32, .Ret]

def fMach : BeamcCore.Mach.mach.PhysMachFunction where
  id := (1#u32 : Std.U32)
  mod_atom := 31#u32
  fun_atom := 34#u32
  arity := 1#u16
  nparams := 1#u32
  nrets := 1#u32
  frame_size := 8#u32
  saved_csr_mask := 0#u8
  num_labels := 7#u32
  ops := vec fOps (by simp only [fOps, List.length_cons, List.length_nil]; scalar_tac)
  jump_tables := vec []
  safepoints := vec [
    { line := 0#u32, roots := vec [{ loc_kind := .StackSlot, root_kind := .TaggedTerm, reg_or_slot := 0#i16 }] },
    { line := 0#u32, roots := vec [] }]
  regalloc := {
    func := (1#u32 : Std.U32), frame_size := 0#u32,
    assignments := vec [(0#u32, .Reg 0#u8), (1#u32, .Reg 0#u8), (3#u32, .Reg 0#u8), (4#u32, .Reg 0#u8)] }
  regalloc_source := .BaselineAfterRejectedWitness
  prims := vec []

/-- The selected program. -/
def machProg : BeamcCore.Mach.mach.PhysMachProgram where
  atom_table := atomTable
  functions := vec [gMach, fMach]
  exports := vec [((31#u32 : Std.U32), (34#u32 : Std.U32), (1#u32 : Std.U32), (1#u32 : Std.U32))]
  literals := vec []
  on_load := vec []
  records := vec []

/-- The certificate of `g`. -/
def gCert : BeamcCore.Opt.certfmt.Cert where
  cut := {
    cuts := vec [(0#u32, 0#u32), (1#u32, 1#u32)]
    paths := vec [
      { g_blocks := vec [0#u32], g_arms := vec [0#u32], f_blocks := vec [0#u32, 2#u32], f_arms := vec [0#u32, 1#u32],
        «end» := .Block 1#u32 },
      { g_blocks := vec [0#u32], g_arms := vec [1#u32], f_blocks := vec [0#u32, 2#u32, 3#u32], f_arms := vec [0#u32, 0#u32, 0#u32],
        «end» := .Exit },
      { g_blocks := vec [1#u32], g_arms := vec [], f_blocks := vec [1#u32], f_arms := vec [0#u32],
        «end» := .Exit }]
    inv := vec [{ eqs := vec [], facts := vec [] }, { eqs := vec [], facts := vec [] }]
    pure := vec [] }
  contracts := vec [
    { BeamcProofs.CertCheck.Witness.contract with
    mach_locs := vec [(.Reg 3#u32, .EntryWord 3#u32), (.Reg 5#u32, .EntryWord 5#u32), (.Reg 7#u32, .Val 0#u8 (.Val 0#u32)), (.Reg 12#u32, .EntryWord 12#u32)] },
    { BeamcProofs.CertCheck.Witness.contract with
    mach_locs := vec [(.Reg 3#u32, .EntryWord 3#u32), (.Reg 5#u32, .EntryWord 5#u32), (.Reg 12#u32, .EntryWord 12#u32)] }]
  paths := vec [
    { pairs := vec [], decisions := vec [.FromTgtWord 6#u32 28#u16 0#u32 1#u32], tgt_decisions := vec [],
      infeasible_fact := none32, word_premises := vec [.TgtLit 6#u32 true], derive_steps := vec [] },
    { pairs := vec [], decisions := vec [.FromTgtWord 6#u32 28#u16 0#u32 1#u32], tgt_decisions := vec [],
      infeasible_fact := none32, word_premises := vec [.TgtLit 6#u32 false], derive_steps := vec [] },
    { pairs := vec [], decisions := vec [], tgt_decisions := vec [],
      infeasible_fact := none32, word_premises := vec [], derive_steps := vec [] }]
  cut_rank := vec [1#u32, 0#u32]

/-- The certificate of `f`. -/
def fCert : BeamcCore.Opt.certfmt.Cert where
  cut := {
    cuts := vec [(0#u32, 0#u32)]
    paths := vec [
      { g_blocks := vec [0#u32], g_arms := vec [0#u32], f_blocks := vec [0#u32, 1#u32], f_arms := vec [0#u32, 0#u32],
        «end» := .Exit },
      { g_blocks := vec [0#u32], g_arms := vec [1#u32], f_blocks := vec [0#u32, 1#u32], f_arms := vec [0#u32, 0#u32],
        «end» := .Exit }]
    inv := vec [{ eqs := vec [], facts := vec [] }]
    pure := vec [] }
  contracts := vec [
    { BeamcProofs.CertCheck.Witness.contract with
    mach_locs := vec [(.Reg 3#u32, .EntryWord 3#u32), (.Reg 5#u32, .EntryWord 5#u32), (.Reg 7#u32, .Val 0#u8 (.Val 0#u32)), (.Reg 12#u32, .EntryWord 12#u32)] }]
  paths := vec [
    { pairs := vec [(12#u32, 2#u32)], decisions := vec [], tgt_decisions := vec [],
      infeasible_fact := none32, word_premises := vec [.TgtLit 3#u32 true], derive_steps := vec [] },
    { pairs := vec [(23#u32, 2#u32)], decisions := vec [], tgt_decisions := vec [],
      infeasible_fact := none32, word_premises := vec [.TgtLit 3#u32 false], derive_steps := vec [] }]
  cut_rank := vec [1#u32]

def certs : Slice BeamcCore.Opt.certfmt.Cert := Slice.from [gCert, fCert] (by scalar_tac)

end BeamcProofs.CertCheck.RaiseProgram
