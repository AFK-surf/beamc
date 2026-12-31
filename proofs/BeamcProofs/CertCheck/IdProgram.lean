import BeamcProofs.CertCheck.ArenaTab
import BeamcProofs.CertCheck.Witness

/-!
# `check_program_cut` accepts a program (MACRO-FACTS witness, R10; V2)

The program is one function `f(a) = a` on x86-64, its machine code `mov rax, rdi; ret`, no frame, no literal, no export.
`programCut_ok` evaluates the whole extracted `check_program_cut` on it, from `Arena.new`, with no sub-call assumed:
`(1, VALID)`. Each sub-call is one theorem per host width, so that each has its own heartbeat budget.

The machine code and the certificate are written by hand (the Rust `check_program_cut` gives the same answer on them);
they are not the driver's output.
-/

namespace BeamcProofs.CertCheck.IdProgram

open Aeneas Aeneas.Std Result BeamcCore.CertCheck beamc_core
open scoped BeamcProofs.CertCheck.Eval BeamcProofs.CertCheck.ArenaTab
open BeamcProofs.CertCheck.Witness (vec none32)
open BeamcProofs.CertCheck.ArenaTab (tabOf)

set_option maxRecDepth 131072
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

/-! ## The program -/

/-- `f(a) = a`. -/
def fn : BeamcCore.Opt.ssa.SsaFunction where
  id := (0#u32 : Std.U32)
  mod_atom := 0#u32
  fun_atom := 0#u32
  arity := 1#u16
  conv := .Boxed
  param_types := vec [.Term]
  ret_types := vec [.Term]
  blocks := vec [
    { id := (0#u32 : Std.U32), params := vec [(0#u32 : Std.U32)], instrs := vec [],
      term := .Return (vec [(0#u32 : Std.U32)]) }]
  val_types := vec [.Term]

/-- `mov rax, rdi; ret`. -/
def ops : List mach.MachOp := [.MovRR 0#u8 7#u8, .Ret]

def mf : BeamcCore.Mach.mach.PhysMachFunction where
  id := (0#u32 : Std.U32)
  mod_atom := 0#u32
  fun_atom := 0#u32
  arity := 1#u16
  nparams := 1#u32
  nrets := 1#u32
  frame_size := 0#u32
  saved_csr_mask := 0#u8
  num_labels := 0#u32
  ops := vec ops (by simp only [ops, List.length_cons, List.length_nil]; scalar_tac)
  jump_tables := vec []
  safepoints := vec []
  regalloc := { func := (0#u32 : Std.U32), frame_size := 0#u32, assignments := vec [] }
  regalloc_source := .Baseline
  prims := vec []

def low : BeamcCore.Mach.lower_rt.LowProgram where
  atom_table := vec []
  functions := vec [{ ssa := fn, safepoints := vec [] }]
  exports := vec []
  literals := vec []
  on_load := vec []
  records := vec []

def machProg : BeamcCore.Mach.mach.PhysMachProgram where
  atom_table := vec []
  functions := vec [mf]
  exports := vec []
  literals := vec []
  on_load := vec []
  records := vec []

/-- `a` in `rdi`, the callee-saved registers at their entry words. -/
def contract : BeamcCore.Opt.certfmt.ContractExt :=
  { BeamcProofs.CertCheck.Witness.contract with
    mach_locs := vec [(.Reg 3#u32, .EntryWord 3#u32), (.Reg 5#u32, .EntryWord 5#u32),
      (.Reg 7#u32, .Val 0#u8 (.Val 0#u32)), (.Reg 12#u32, .EntryWord 12#u32)] }

/-- One path, from the entry to the return. -/
def cert : BeamcCore.Opt.certfmt.Cert where
  cut := {
    cuts := vec [(0#u32, 0#u32)]
    paths := vec [{ g_blocks := vec [0#u32], g_arms := vec [], f_blocks := vec [0#u32], f_arms := vec [0#u32],
                    «end» := .Exit }]
    inv := vec [{ eqs := vec [], facts := vec [] }]
    pure := vec [] }
  contracts := vec [contract]
  paths := vec [{ pairs := vec [], decisions := vec [], tgt_decisions := vec [], infeasible_fact := none32,
                  word_premises := vec [], derive_steps := vec [] }]
  cut_rank := vec [0#u32]

def certs : Slice BeamcCore.Opt.certfmt.Cert := Slice.from [cert] (by scalar_tac)
def sigs : Slice (Std.U32 × Std.U32) := Slice.from [(1#u32, 1#u32)] (by scalar_tac)
def atoms : Slice String := Slice.from [] (by scalar_tac)
def vals : Slice BeamcCore.Opt.witness.ValFact := Slice.from [.Any] (by scalar_tac)
def bifs : Slice (Std.U32 × Std.U32 × Std.Usize) := Slice.from [] (by scalar_tac)

/-! ## The checker's intermediate values -/

def ar0 : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := alloc.vec.Vec.new _
  table := tabOf []
  fresh := 0#u32
  overflow := false

/-- The producer's arena: `rdi`, `rax`. -/
def arPre : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec [.Opaque 509607943#u32 none32 none32, .Opaque 509607936#u32 none32 none32]
  table := tabOf [(740, 1#u32), (955, 0#u32)]
  fresh := 0#u32
  overflow := false

/-- The arena after the path. -/
def arEnd : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec [.Opaque 509607943#u32 none32 none32, .Opaque 509607936#u32 none32 none32, .Val 0#u32, .Csr 3#u8,
    .Csr 5#u8, .Csr 12#u8, .Fresh 1#u32]
  table := tabOf [(352, 5#u32), (822, 4#u32), (688, 3#u32), (956, 2#u32), (740, 1#u32), (955, 0#u32)]
  fresh := 1#u32
  overflow := false

/-- The one segment. -/
def seg : opt_verify.seg.Segment where
  steps := vec [
    BeamcProofs.CertCheck.Witness.step .Float (vec [{ loc := .Reg 0#u32, val := 0#u32 }]) 1#u32,
    BeamcProofs.CertCheck.Witness.step .End (vec []) none32]
  ends := vec [(1#u32, .Return (vec [1#u32]))]

def segs : Slice opt_verify.seg.Segment := Slice.from [seg] (by scalar_tac)

/-- `cut_abi` for one parameter, no frame and no saved register. -/
def abi : certcheck_mach.path_check.Abi where
  arg_locs := vec [.Reg 7#u32]
  names := vec []
  heap_reg := 13#u32
  stack_lo := 32#i64
  stack_hi := 8#i64
  csr_slots := vec []
  reg_roles := BeamcProofs.CertCheck.Witness.abi.reg_roles
  lit_tuples := vec []

/-! ## The runs -/

theorem struct_ok_32 (h : System.Platform.numBits = 32) :
    mach_verify.cert.check_func_struct low 0#usize .LinuxX86_64 mf = ok (.Ok ()) := by
  conv_lhs => cbv

theorem struct_ok_64 (h : System.Platform.numBits = 64) :
    mach_verify.cert.check_func_struct low 0#usize .LinuxX86_64 mf = ok (.Ok ()) := by
  conv_lhs => cbv

theorem struct_ok :
    mach_verify.cert.check_func_struct low 0#usize .LinuxX86_64 mf = ok (.Ok ()) :=
  System.Platform.numBits_eq.elim struct_ok_32 struct_ok_64

theorem produce_ok_32 (h : System.Platform.numBits = 32) :
    mach_verify.segprod.produce ar0 mf .LinuxX86_64 1#usize (alloc.vec.Vec.deref cert.cut.cuts) sigs atoms =
      ok (.Ok { cut_labels := vec [0#u32], cut_blocks := vec [0#u32], segs := vec [seg], exc_branches := vec [vec []] },
        arPre) := by
  conv_lhs => cbv
  rfl

theorem produce_ok_64 (h : System.Platform.numBits = 64) :
    mach_verify.segprod.produce ar0 mf .LinuxX86_64 1#usize (alloc.vec.Vec.deref cert.cut.cuts) sigs atoms =
      ok (.Ok { cut_labels := vec [0#u32], cut_blocks := vec [0#u32], segs := vec [seg], exc_branches := vec [vec []] },
        arPre) := by
  conv_lhs => cbv
  rfl

theorem produce_ok :
    mach_verify.segprod.produce ar0 mf .LinuxX86_64 1#usize (alloc.vec.Vec.deref cert.cut.cuts) sigs atoms =
      ok (.Ok { cut_labels := vec [0#u32], cut_blocks := vec [0#u32], segs := vec [seg], exc_branches := vec [vec []] },
        arPre) :=
  System.Platform.numBits_eq.elim produce_ok_32 produce_ok_64

theorem cutAbi_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.cut_abi_lits .LinuxX86_64 atoms 0#u32 1#usize 0#u8 (vec []) = ok abi := by
  conv_lhs => cbv
  rfl

theorem cutAbi_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.cut_abi_lits .LinuxX86_64 atoms 0#u32 1#usize 0#u8 (vec []) = ok abi := by
  conv_lhs => cbv
  rfl

theorem cutAbi_ok :
    certcheck_mach.path_check.cut_abi_lits .LinuxX86_64 atoms 0#u32 1#usize 0#u8 (vec []) = ok abi :=
  System.Platform.numBits_eq.elim cutAbi_ok_32 cutAbi_ok_64

theorem path_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.path arPre fn segs cert 0#usize 0#usize bifs abi 3#u64 =
      ok (0#u8, arEnd, 6#u64) := by
  conv_lhs => cbv
  rfl

theorem path_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.path arPre fn segs cert 0#usize 0#usize bifs abi 3#u64 =
      ok (0#u8, arEnd, 6#u64) := by
  conv_lhs => cbv
  rfl

theorem path_ok :
    certcheck_mach.path_check.path arPre fn segs cert 0#usize 0#usize bifs abi 3#u64 =
      ok (0#u8, arEnd, 6#u64) :=
  System.Platform.numBits_eq.elim path_ok_32 path_ok_64

section Listed
attribute [local cbv_opaque] certcheck_mach.path_check.path

theorem listed_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.check_mach_listed arPre fn vals segs cert abi = ok (0#u8, arEnd) := by
  have h0 := path_ok_32 h
  conv at h0 => lhs; cbv
  conv_lhs => cbv
  rw [h0]
  conv_lhs => cbv
  rfl

theorem listed_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.check_mach_listed arPre fn vals segs cert abi = ok (0#u8, arEnd) := by
  have h0 := path_ok_64 h
  conv at h0 => lhs; cbv
  conv_lhs => cbv
  rw [h0]
  conv_lhs => cbv
  rfl

theorem listed_ok :
    certcheck_mach.path_check.check_mach_listed arPre fn vals segs cert abi = ok (0#u8, arEnd) :=
  System.Platform.numBits_eq.elim listed_ok_32 listed_ok_64

end Listed

section Facts
attribute [local cbv_opaque] alloc.vec.Vec.resize

theorem keys_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.val_keys_distinct arEnd = ok true := by
  obtain ⟨rest, p, hb⟩ := BeamcProofs.CertCheck.Witness.bitmap_new 16385#usize (by scalar_tac)
  conv at hb => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv

theorem keys_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.val_keys_distinct arEnd = ok true := by
  obtain ⟨rest, p, hb⟩ := BeamcProofs.CertCheck.Witness.bitmap_new 16385#usize (by scalar_tac)
  conv at hb => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv

theorem keys_ok :
    certcheck_mach.val_keys_distinct arEnd = ok true :=
  System.Platform.numBits_eq.elim keys_ok_32 keys_ok_64

attribute [local cbv_opaque] certcheck_mach.val_keys_distinct

theorem facts_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.arena_facts_ok arEnd = ok true := by
  obtain ⟨rest, p, hb⟩ := BeamcProofs.CertCheck.Witness.bitmap_new 16385#usize (by scalar_tac)
  have hv := keys_ok_32 h
  conv at hb => lhs; cbv
  conv at hv => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv
  rw [hv]

theorem facts_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.arena_facts_ok arEnd = ok true := by
  obtain ⟨rest, p, hb⟩ := BeamcProofs.CertCheck.Witness.bitmap_new 16385#usize (by scalar_tac)
  have hv := keys_ok_64 h
  conv at hb => lhs; cbv
  conv at hv => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv
  rw [hv]

theorem facts_ok :
    certcheck_mach.arena_facts_ok arEnd = ok true :=
  System.Platform.numBits_eq.elim facts_ok_32 facts_ok_64

end Facts

section Check
attribute [local cbv_opaque] certcheck_mach.path_check.check_mach_listed certcheck_mach.arena_facts_ok

theorem check_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.check_mach arPre fn vals segs cert abi = ok (0#u8, arEnd) := by
  have hl := listed_ok
  have hf := facts_ok
  conv at hl => lhs; cbv
  conv at hf => lhs; cbv
  conv_lhs => cbv
  rw [hl]
  conv_lhs => cbv
  rw [hf]
  conv_lhs => cbv
  rfl

theorem check_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.check_mach arPre fn vals segs cert abi = ok (0#u8, arEnd) := by
  have hl := listed_ok
  have hf := facts_ok
  conv at hl => lhs; cbv
  conv at hf => lhs; cbv
  conv_lhs => cbv
  rw [hl]
  conv_lhs => cbv
  rw [hf]
  conv_lhs => cbv
  rfl

theorem check_ok :
    certcheck_mach.path_check.check_mach arPre fn vals segs cert abi = ok (0#u8, arEnd) :=
  System.Platform.numBits_eq.elim check_ok_32 check_ok_64

end Check

section Function
attribute [local cbv_opaque] mach_verify.cert.check_func_struct mach_verify.segprod.produce
  certcheck_mach.path_check.check_mach

theorem functionCut_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.check_function_cut low .LinuxX86_64 machProg certs sigs 0#usize = ok 0#u8 := by
  have hs := struct_ok
  have hp := produce_ok
  have hc := check_ok
  conv at hs => lhs; cbv
  conv at hp => lhs; cbv
  conv at hc => lhs; cbv
  conv_lhs => cbv
  rw [hs]
  conv_lhs => cbv
  rw [hp]
  conv_lhs => cbv
  rw [hc]
  conv_lhs => cbv
  rfl

theorem functionCut_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.check_function_cut low .LinuxX86_64 machProg certs sigs 0#usize = ok 0#u8 := by
  have hs := struct_ok
  have hp := produce_ok
  have hc := check_ok
  conv at hs => lhs; cbv
  conv at hp => lhs; cbv
  conv at hc => lhs; cbv
  conv_lhs => cbv
  rw [hs]
  conv_lhs => cbv
  rw [hp]
  conv_lhs => cbv
  rw [hc]
  conv_lhs => cbv
  rfl

/-- The function is accepted, from `Arena.new`. -/
theorem functionCut_ok :
    certcheck_mach.path_check.check_function_cut low .LinuxX86_64 machProg certs sigs 0#usize = ok 0#u8 :=
  System.Platform.numBits_eq.elim functionCut_ok_32 functionCut_ok_64

end Function

theorem calls_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.cut_calls low .LinuxX86_64 machProg = ok (1#usize, 0#u8) := by
  conv_lhs => cbv
  rfl

theorem calls_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.cut_calls low .LinuxX86_64 machProg = ok (1#usize, 0#u8) := by
  conv_lhs => cbv
  rfl

theorem calls_ok :
    certcheck_mach.path_check.cut_calls low .LinuxX86_64 machProg = ok (1#usize, 0#u8) :=
  System.Platform.numBits_eq.elim calls_ok_32 calls_ok_64

section Program
attribute [local cbv_opaque] certcheck_mach.path_check.check_function_cut certcheck_mach.path_check.cut_calls

theorem programCut_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.check_program_cut low .LinuxX86_64 machProg certs = ok (1#usize, 0#u8) := by
  have hf := functionCut_ok
  have hc := calls_ok
  conv at hf => lhs; cbv
  conv at hc => lhs; cbv
  conv_lhs => cbv
  rw [hf]
  conv_lhs => cbv
  rw [hc]

theorem programCut_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.check_program_cut low .LinuxX86_64 machProg certs = ok (1#usize, 0#u8) := by
  have hf := functionCut_ok
  have hc := calls_ok
  conv at hf => lhs; cbv
  conv at hc => lhs; cbv
  conv_lhs => cbv
  rw [hf]
  conv_lhs => cbv
  rw [hc]

/-- **`check_program_cut` accepts the program.** -/
theorem programCut_ok :
    certcheck_mach.path_check.check_program_cut low .LinuxX86_64 machProg certs = ok (1#usize, 0#u8) :=
  System.Platform.numBits_eq.elim programCut_ok_32 programCut_ok_64

end Program

end BeamcProofs.CertCheck.IdProgram
