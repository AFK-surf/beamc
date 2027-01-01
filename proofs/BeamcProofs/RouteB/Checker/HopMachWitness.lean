import BeamcProofs.CertCheck.BootMax
import BeamcProofs.CertCheck.FreeAccepted
import BeamcProofs.CertCheck.Inv0Witness
import BeamcProofs.CertCheck.SegprodOpPrem
import BeamcProofs.RouteB.Checker.HopMachOf
import BeamcProofs.RouteB.Checker.RunWitness

/-!
# `SegStat` and `HopRun` hold together: `max(a, b)` on x86-64 (HOP-OF-MACH, rule 12; V2)

`HopMachOf.hop_of_run` asks `SegStat` of a function and `HopRun` of a step of the run. This file meets both on one
program (`segStat_hopRun`):

* the machine code `opsX` of `max(a, b)` on `I64` (`cmp; jl; mov; ret; label; mov; ret`), arguments in `rdi`, `rsi`;
* its segment `segX`, as the producer makes it: `produce_ok` evaluates `segprod::produce` on `opsX`;
* the certificate `certX` (`Witness.maxCert` with x86-64's argument registers), accepted by `check_mach` under `abiX`,
  which is what `cut_abi` returns on x86-64 (`cutAbi_ok`, `check_ok`). Its heap register is `r13`; the `Witness.lean`
  fixture has none, so that fixture does not meet `SegStat.hreg`;
* the run's first step, the compare, from `RunWitness.s0`: a macro step at no runtime call (`hop0`).

`SegStat` is not met vacuously there: the segment has steps that write a register and the flags, and both listed paths
are `Accepted` with a running walk state (`accepted0`, `accepted1`, `tgt0`).

Not shown: the function has no frame, so `SegStat.csrs` is at `frame_size = 0` with no saved register; `W.C` is empty
(no call of the producer is recorded: neither structure reads it but `csrs`, at a frame op); the program is no output of
`check_program_cut`, and the other premises of `hop_of_run` (`Inv`, `ProducerOf`, `FnStat`) are not met here.
-/

namespace BeamcProofs.RouteB.Checker.HopMachWitness

open Aeneas Aeneas.Std Result BeamcCore.CertCheck beamc_core
open scoped BeamcProofs.CertCheck.Eval
open BeamcProofs.CertCheck.Witness (vec none32 inFlags maxFn anyVals bifsMax maxCert)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.Inv0Witness (typedB valsB noLitB typedB_sound valsB_sound noLitB_sound valid_eq tgtAt0)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.HopMachOf
open BeamcProofs.Sim
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Spec FullMachine

set_option maxRecDepth 131072
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

variable {World : Type}

/-! ## The function, its segment and its certificate -/

/-- `max(a, b)`: `a` in `rdi` (`7`), `b` in `rsi` (`6`), the result in `rax`. -/
def opsX : List mach.MachOp :=
  [.CmpRR 7#u8 6#u8, .Jcc .Lt 1#u32, .MovRR 0#u8 7#u8, .Ret, .Label 1#u32, .MovRR 0#u8 6#u8, .Ret]

def mfX : BeamcCore.Mach.mach.PhysMachFunction where
  id := (0#u32 : Std.U32)
  mod_atom := 0#u32
  fun_atom := 0#u32
  arity := 2#u16
  nparams := 2#u32
  nrets := 1#u32
  frame_size := 0#u32
  saved_csr_mask := 0#u8
  num_labels := 2#u32
  ops := vec opsX (by simp only [opsX, List.length_cons, List.length_nil]; scalar_tac)
  jump_tables := vec []
  safepoints := vec []
  regalloc := { func := (0#u32 : Std.U32), frame_size := 0#u32, assignments := vec [] }
  regalloc_source := .Baseline
  prims := vec []

def sigsX : Slice (Std.U32 × Std.U32) := Slice.from [(2#u32, 1#u32)] (by scalar_tac)
def atomsX : Slice String := Slice.from [] (by scalar_tac)

/-- An empty arena with a 16-slot table (as `Witness.ar0`). -/
def arX0 : BeamcCore.Opt.ssa_sym.sym.Arena := BeamcProofs.CertCheck.Witness.ar0

/-- The nodes the producer interns: `rdi`, `rsi`, the difference, the flags, the condition, `rax`. -/
def nodesPre : List BeamcCore.Opt.ssa_sym.sym.Node :=
  [.Opaque 509607943#u32 none32 none32, .Opaque 509607942#u32 none32 none32, .Sub 0#u32 1#u32, inFlags,
    .SetCC 2#u8 3#u32 3#u32, .Opaque 509607936#u32 none32 none32]

/-- The nodes path 0 adds. -/
def nodesMid : List BeamcCore.Opt.ssa_sym.sym.Node :=
  [.Val 1#u32, .Val 0#u32, .Csr 3#u8, .Csr 5#u8, .Csr 12#u8, .Fresh 1#u32, .Sub 7#u32 6#u32,
    .SetCC 2#u8 7#u32 6#u32, .Op 6#u16 7#u32 6#u32]

/-- The producer's arena. -/
def arPre : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec nodesPre (by simp only [nodesPre, List.length_cons, List.length_nil]; scalar_tac)
  table := vec [4#u32, none32, none32, 1#u32, 3#u32, 5#u32, none32, none32,
    2#u32, none32, none32, 0#u32, none32, none32, none32, none32]
  fresh := 0#u32
  overflow := false

/-- The arena after path 0. -/
def arMid : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec (nodesPre ++ nodesMid)
    (by simp only [nodesPre, nodesMid, List.length_append, List.length_cons, List.length_nil]; scalar_tac)
  table := vec [4#u32, 6#u32, 10#u32, 13#u32, 5#u32, none32, none32, none32,
    none32, none32, none32, none32, none32, none32, none32, 14#u32,
    8#u32, 12#u32, none32, 1#u32, 3#u32, none32, 9#u32, none32,
    2#u32, none32, none32, 0#u32, 7#u32, none32, none32, none32]
  fresh := 1#u32
  overflow := false

/-- The arena after path 1: its heap register's word is a new `Fresh`. -/
def arEnd : BeamcCore.Opt.ssa_sym.sym.Arena where
  nodes := vec (nodesPre ++ nodesMid ++ [.Fresh 2#u32])
    (by simp only [nodesPre, nodesMid, List.length_append, List.length_cons, List.length_nil]; scalar_tac)
  table := vec [6#u32, 13#u32, none32, none32, none32, none32, none32, none32,
    none32, none32, none32, none32, none32, none32, none32, none32,
    12#u32, none32, none32, 1#u32, 3#u32, none32, none32, none32,
    2#u32, none32, none32, none32, none32, none32, none32, none32,
    4#u32, 10#u32, none32, none32, 5#u32, none32, none32, none32,
    none32, none32, none32, none32, none32, none32, none32, 14#u32,
    8#u32, none32, none32, none32, none32, none32, 9#u32, none32,
    none32, none32, none32, 0#u32, 7#u32, none32, none32, none32]
  fresh := 2#u32
  overflow := false

/-- The segment `produce` makes of `opsX`. -/
def segX : opt_verify.seg.Segment where
  steps := vec [
    BeamcProofs.CertCheck.Witness.step .Float (vec [{ loc := .Flags, val := 2#u32 }]) 1#u32,
    BeamcProofs.CertCheck.Witness.step (.Branch 4#u32 2#u32 4#u32) (vec []) none32,
    BeamcProofs.CertCheck.Witness.step .Float (vec [{ loc := .Reg 0#u32, val := 1#u32 }]) 3#u32,
    BeamcProofs.CertCheck.Witness.step .End (vec []) none32,
    BeamcProofs.CertCheck.Witness.step .Float (vec [{ loc := .Reg 0#u32, val := 0#u32 }]) 5#u32,
    BeamcProofs.CertCheck.Witness.step .End (vec []) none32]
  ends := vec [(3#u32, .Return (vec [5#u32])), (5#u32, .Return (vec [5#u32]))]

def segsX : Slice opt_verify.seg.Segment := Slice.from [segX] (by scalar_tac)

/-- `max`'s contract at x86-64's argument registers. -/
def contractX : BeamcCore.Opt.certfmt.ContractExt :=
  { BeamcProofs.CertCheck.Witness.contract with
    mach_locs := vec [(.Reg 3#u32, .EntryWord 3#u32), (.Reg 5#u32, .EntryWord 5#u32),
      (.Reg 6#u32, .Val 1#u8 (.Val 1#u32)), (.Reg 7#u32, .Val 1#u8 (.Val 0#u32)),
      (.Reg 12#u32, .EntryWord 12#u32)] }

def certX : BeamcCore.Opt.certfmt.Cert := { maxCert with contracts := vec [contractX] }

/-- `cut_abi` on x86-64 for two parameters, no frame and no saved register. -/
def abiX : certcheck_mach.path_check.Abi where
  arg_locs := vec [.Reg 7#u32, .Reg 6#u32]
  names := vec []
  heap_reg := 13#u32
  stack_lo := 32#i64
  stack_hi := 8#i64
  csr_slots := vec []
  reg_roles := BeamcProofs.CertCheck.Witness.abi.reg_roles
  lit_tuples := vec []

/-! ## The checker's runs, evaluated -/

theorem cutAbi_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.cut_abi_lits .LinuxX86_64 atomsX 0#u32 2#usize 0#u8 (vec []) = ok abiX := by
  conv_lhs => cbv
  rfl

theorem cutAbi_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.cut_abi_lits .LinuxX86_64 atomsX 0#u32 2#usize 0#u8 (vec []) = ok abiX := by
  conv_lhs => cbv
  rfl

theorem cutAbi_ok :
    certcheck_mach.path_check.cut_abi_lits .LinuxX86_64 atomsX 0#u32 2#usize 0#u8 (vec []) = ok abiX :=
  System.Platform.numBits_eq.elim cutAbi_ok_32 cutAbi_ok_64

theorem path0_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.path arPre maxFn segsX certX 0#usize 0#usize bifsMax abiX 9#u64 =
      ok (0#u8, arMid, 16#u64) := by
  conv_lhs => cbv
  rfl

theorem path0_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.path arPre maxFn segsX certX 0#usize 0#usize bifsMax abiX 9#u64 =
      ok (0#u8, arMid, 16#u64) := by
  conv_lhs => cbv
  rfl

theorem path0 :
    certcheck_mach.path_check.path arPre maxFn segsX certX 0#usize 0#usize bifsMax abiX 9#u64 =
      ok (0#u8, arMid, 16#u64) :=
  System.Platform.numBits_eq.elim path0_32 path0_64

theorem path1_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.path arMid maxFn segsX certX 1#usize 0#usize bifsMax abiX 25#u64 =
      ok (0#u8, arEnd, 32#u64) := by
  conv_lhs => cbv
  rfl

theorem path1_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.path arMid maxFn segsX certX 1#usize 0#usize bifsMax abiX 25#u64 =
      ok (0#u8, arEnd, 32#u64) := by
  conv_lhs => cbv
  rfl

theorem path1 :
    certcheck_mach.path_check.path arMid maxFn segsX certX 1#usize 0#usize bifsMax abiX 25#u64 =
      ok (0#u8, arEnd, 32#u64) :=
  System.Platform.numBits_eq.elim path1_32 path1_64

section Listed
attribute [local cbv_opaque] certcheck_mach.path_check.path

theorem listed_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.check_mach_listed arPre maxFn anyVals segsX certX abiX = ok (0#u8, arEnd) := by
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

theorem listed_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.check_mach_listed arPre maxFn anyVals segsX certX abiX = ok (0#u8, arEnd) := by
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

theorem listed_ok :
    certcheck_mach.path_check.check_mach_listed arPre maxFn anyVals segsX certX abiX = ok (0#u8, arEnd) :=
  System.Platform.numBits_eq.elim listed_ok_32 listed_ok_64

end Listed

section Facts
attribute [local cbv_opaque] alloc.vec.Vec.resize

theorem keysMid_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.val_keys_distinct arMid = ok true := by
  obtain ⟨rest, p, hb⟩ := BeamcProofs.CertCheck.Witness.bitmap_new 16385#usize (by scalar_tac)
  conv at hb => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv

theorem keysMid_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.val_keys_distinct arMid = ok true := by
  obtain ⟨rest, p, hb⟩ := BeamcProofs.CertCheck.Witness.bitmap_new 16385#usize (by scalar_tac)
  conv at hb => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv

theorem keysMid :
    certcheck_mach.val_keys_distinct arMid = ok true :=
  System.Platform.numBits_eq.elim keysMid_32 keysMid_64

theorem keysEnd_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.val_keys_distinct arEnd = ok true := by
  obtain ⟨rest, p, hb⟩ := BeamcProofs.CertCheck.Witness.bitmap_new 16385#usize (by scalar_tac)
  conv at hb => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv

theorem keysEnd_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.val_keys_distinct arEnd = ok true := by
  obtain ⟨rest, p, hb⟩ := BeamcProofs.CertCheck.Witness.bitmap_new 16385#usize (by scalar_tac)
  conv at hb => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv

theorem keysEnd :
    certcheck_mach.val_keys_distinct arEnd = ok true :=
  System.Platform.numBits_eq.elim keysEnd_32 keysEnd_64

attribute [local cbv_opaque] certcheck_mach.val_keys_distinct

theorem factsMid_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.arena_facts_ok arMid = ok true := by
  obtain ⟨rest, p, hb⟩ := BeamcProofs.CertCheck.Witness.bitmap_new 16385#usize (by scalar_tac)
  have hv := keysMid_32 h
  conv at hb => lhs; cbv
  conv at hv => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv
  rw [hv]

theorem factsMid_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.arena_facts_ok arMid = ok true := by
  obtain ⟨rest, p, hb⟩ := BeamcProofs.CertCheck.Witness.bitmap_new 16385#usize (by scalar_tac)
  have hv := keysMid_64 h
  conv at hb => lhs; cbv
  conv at hv => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv
  rw [hv]

theorem factsMid :
    certcheck_mach.arena_facts_ok arMid = ok true :=
  System.Platform.numBits_eq.elim factsMid_32 factsMid_64

theorem factsEnd_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.arena_facts_ok arEnd = ok true := by
  obtain ⟨rest, p, hb⟩ := BeamcProofs.CertCheck.Witness.bitmap_new 16385#usize (by scalar_tac)
  have hv := keysEnd_32 h
  conv at hb => lhs; cbv
  conv at hv => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv
  rw [hv]

theorem factsEnd_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.arena_facts_ok arEnd = ok true := by
  obtain ⟨rest, p, hb⟩ := BeamcProofs.CertCheck.Witness.bitmap_new 16385#usize (by scalar_tac)
  have hv := keysEnd_64 h
  conv at hb => lhs; cbv
  conv at hv => lhs; cbv
  conv_lhs => cbv
  rw [hb]
  conv_lhs => cbv
  rw [hv]

theorem factsEnd :
    certcheck_mach.arena_facts_ok arEnd = ok true :=
  System.Platform.numBits_eq.elim factsEnd_32 factsEnd_64

end Facts

section Check
attribute [local cbv_opaque] certcheck_mach.path_check.check_mach_listed certcheck_mach.arena_facts_ok

theorem check_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.check_mach arPre maxFn anyVals segsX certX abiX = ok (0#u8, arEnd) := by
  have hl := listed_ok
  have hf := factsEnd
  conv at hl => lhs; cbv
  conv at hf => lhs; cbv
  conv_lhs => cbv
  rw [hl]
  conv_lhs => cbv
  rw [hf]
  conv_lhs => cbv
  rfl

theorem check_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.check_mach arPre maxFn anyVals segsX certX abiX = ok (0#u8, arEnd) := by
  have hl := listed_ok
  have hf := factsEnd
  conv at hl => lhs; cbv
  conv at hf => lhs; cbv
  conv_lhs => cbv
  rw [hl]
  conv_lhs => cbv
  rw [hf]
  conv_lhs => cbv
  rfl

theorem check_ok :
    certcheck_mach.path_check.check_mach arPre maxFn anyVals segsX certX abiX = ok (0#u8, arEnd) :=
  System.Platform.numBits_eq.elim check_ok_32 check_ok_64

end Check

/-- `check_segment` accepts the segment in the producer's arena. -/
theorem segment_ok : opt_verify.seg.check_segment arPre segX = ok true := by
  certcheck_eval

/-- The function saves no register. -/
theorem saved_ok : mach_verify.segprod.saved_csrs mfX = ok (vec []) := by
  certcheck_eval

/-- **The segment is the producer's**: `segprod::produce` on `opsX`, from the empty arena. -/
theorem produce_ok :
    mach_verify.segprod.produce arX0 mfX .LinuxX86_64 1#usize (alloc.vec.Vec.deref certX.cut.cuts) sigsX atomsX =
    ok (.Ok { cut_labels := vec [0#u32], cut_blocks := vec [0#u32], segs := vec [segX], exc_branches := vec [vec []] },
      arPre) := by
  certcheck_eval

theorem check_valid : certcheck_mach.path_check.check_mach arPre maxFn anyVals segsX certX abiX =
    ok (opt_verify.VALID, arEnd) := by
  rw [valid_eq]
  exact check_ok

/-- No register role is SP or `ctx`. -/
theorem roles_free : BeamcProofs.CertCheck.RolesFree.Free abiX MachEv.Arch.x86.spReg MachEv.Arch.x86.ctxReg := by
  have h : ∀ q ∈ BeamcProofs.CertCheck.Witness.abi.reg_roles.val, q.val ≠ 4 ∧ q.val ≠ 15 := by
    unfold BeamcProofs.CertCheck.Witness.abi vec
    simp only [alloc.vec.Vec.from_val]
    decide
  intro q hq
  rw [BeamcProofs.Ssa.deref_val] at hq
  exact h q hq

/-! ## The whole program -/

def prog : MachEv.Prog := { RunWitness.prog with funcs := [opsX], frameSize := fun _ => 0 }

def X (runtime : Runtime World) : CutCtx World where
  runtime := runtime
  code := BeamcProofs.CertCheck.BootMax.maxProgram
  names := ⟨[], [], #[]⟩
  m := 0
  base := 0
  entry := [(0#u32 : Std.U32), (1#u32 : Std.U32)]
  link := { funIndex := none }
  f := maxFn
  cert := certX
  abi := abiX
  segs := segsX
  bifs := bifsMax
  arP := arPre
  func := 0
  arch := MachEv.Arch.x86
  prog := prog
  tbl := RunWitness.tbl
  mabi := abiReal
  litAddr := fun _ => none

/-- `produce`'s state before its first segment. Neither structure reads it. -/
def p0 : mach_verify.segprod.Prod where
  ri := { pool := vec [], falloc := vec [], args := vec [7#u8, 6#u8], rets := vec [0#u8], s0 := 10#u8, s1 := 11#u8,
          sp := 4#u8, ctx := 15#u8, reds := 14#u8, heap := 13#u8, cret := 0#u8, fs0 := 46#u8, fs1 := 47#u8 }
  label_pos := vec []
  cut_of := vec []
  frame := none
  steps := vec []
  ends := vec []
  resolved := none
  resolver_pos := 0#usize
  last_callind := 0#usize
  exc_branches := vec []

def W : SegCalls where
  mf := mfX
  sigs := sigsX
  atoms := atomsX
  arF := arPre
  p0 := p0
  C := fun _ _ => none

/-- The program of the one function. The fields the structures do not read (`paths`, `entry`, `trace`, the unwinding
relation, the prophecies) are empty. -/
def P (runtime : Runtime World) : WProg World where
  arch := MachEv.Arch.x86
  prog := prog
  tbl := RunWitness.tbl
  runtime := runtime
  code := BeamcProofs.CertCheck.BootMax.maxProgram
  nfun := 1
  X := fun _ => X runtime
  paths := fun _ => []
  entry := fun _ => 0
  seg := fun _ _ => segX
  trace := fun _ _ => []
  ulens := []
  unw := fun _ _ _ _ => False
  cm := fun _ _ _ _ _ _ _ => none
  ma := fun _ _ _ _ _ => .none
  pw := fun _ _ _ _ _ _ => none
  W := fun _ => W

theorem shared (runtime : Runtime World) : (P runtime).Shared := by
  intro g hg
  obtain rfl : g = 0 := Nat.lt_one_iff.mp hg
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The accepted paths -/

/-- `EndFacts` of an arena, from its evaluated tests. -/
theorem endFacts_of (S : Nat → Prop) {a : BeamcCore.Opt.ssa_sym.sym.Arena}
    (h : certcheck_mach.arena_facts_ok a = ok true) (ho : a.overflow = false)
    (ht : typedB maxFn (BeamcProofs.SsaSym.Ext.absArena a) = true) (hv : valsB a.nodes.val [] = true)
    (hl : noLitB a.nodes.val = true) : EndFacts maxFn S a := by
  obtain ⟨fa, len⟩ := BeamcProofs.CertCheck.ArenaFactsOk.facts_of_ok h ho
  exact ⟨fa, by omega, typedB_sound ht, (valsB_sound _ _ hv).2, fun i n hi => (noLitB_sound _ hl i n hi).elim, by omega⟩

theorem typedMid : typedB maxFn (BeamcProofs.SsaSym.Ext.absArena arMid) = true := by certcheck_eval
theorem typedEnd : typedB maxFn (BeamcProofs.SsaSym.Ext.absArena arEnd) = true := by certcheck_eval
theorem valsMid : valsB arMid.nodes.val [] = true := by certcheck_eval
theorem valsEnd : valsB arEnd.nodes.val [] = true := by certcheck_eval
theorem noLitMid : noLitB arMid.nodes.val = true := by certcheck_eval
theorem noLitEnd : noLitB arEnd.nodes.val = true := by certcheck_eval
theorem cutOf0 : certcheck_mach.path_check.path_of_cut certX.cut 0#usize 0#usize = ok true := by certcheck_eval
theorem cutOf1 : certcheck_mach.path_check.path_of_cut certX.cut 1#usize 0#usize = ok true := by certcheck_eval

theorem preMid : arPre.nodes.val <+: arMid.nodes.val := ⟨nodesMid, rfl⟩
theorem midEnd : arMid.nodes.val <+: arEnd.nodes.val := ⟨[.Fresh 2#u32], rfl⟩

/-- Every register the end arena reads is a role. -/
theorem leavesEnd : BeamcProofs.CertCheck.RegsIn.LeavesIn
    (fun r => ∃ q ∈ (alloc.vec.Vec.deref abiX.reg_roles).val, q.val = r) arEnd :=
  fun i n r hn hl => ⟨r, BeamcProofs.CertCheck.RegRoles.checkMach_leaves check_valid i n r hn hl, rfl⟩

/-- **Path 0 (`a < b`) is accepted.** -/
theorem accepted0 (runtime : Runtime World) : Accepted (X runtime) 0#usize 0#usize arPre 9#u64 :=
  ⟨arMid, 16#u64, by rw [valid_eq]; exact path0, endFacts_of _ factsMid rfl typedMid valsMid noLitMid,
    List.prefix_refl _, ⟨cutOf0, by simp⟩, leavesEnd.of_prefix midEnd⟩

/-- **Path 1 is accepted.** -/
theorem accepted1 (runtime : Runtime World) : Accepted (X runtime) 1#usize 0#usize arMid 25#u64 :=
  ⟨arEnd, 32#u64, by rw [valid_eq]; exact path1, endFacts_of _ factsEnd rfl typedEnd valsEnd noLitEnd,
    preMid, ⟨cutOf1, by simp⟩, leavesEnd⟩

/-! ## `SegStat` -/

/-- **`SegStat` of `max`.** -/
theorem segStat (runtime : Runtime World) : SegStat (P runtime) 0 where
  arch := rfl
  real := rfl
  hreg := rfl
  chk := by
    have h : ∀ (n : Nat) (hn : n < segsX.val.length), opt_verify.seg.check_segment arPre segsX.val[n] = ok true := by
      intro n hn
      obtain rfl : n = 0 := Nat.lt_one_iff.mp hn
      exact segment_ok
    exact fun ci hs => h ci.val hs
  nw := fun _ hs _ _ hj =>
    BeamcProofs.CertCheck.RolesFree.nw_of_roles check_valid roles_free (List.getElem?_eq_getElem hs) hj
  free := fun _ _ _ _ _ _ _ _ hA hT hy =>
    BeamcProofs.CertCheck.FreeAccepted.free_of_accepted (X := X runtime) check_valid cutAbi_ok roles_free hA hT hy
  keep := by
    have h : ∀ op ∈ opsX, BeamcProofs.Sim.F0.CertCheck.writesConfig op = false ∧
        ∀ d ∈ (BeamcProofs.Sim.F0.CertCheck.localDst op).toList, d ∉ [15, 4] := by decide
    intro j op hj
    obtain ⟨h1, h2⟩ := h op (List.mem_of_getElem? hj)
    exact ⟨h1, fun d hd => h2 d (Option.mem_toList.mpr hd)⟩
  logic := rfl
  csrs := by
    intro f hf sv hsv
    obtain rfl : vec [] = sv := Result.ok_injective (saved_ok.symm.trans hsv)
    have hfr : f = 0#u32 := by
      rcases hf with ⟨cl, kind, ws, hr, ho⟩ | hf
      · have eq := cl.eq
        rw [hr] at eq
        rcases ho with ho | ho <;> rw [ho] at eq
        · exact (BeamcProofs.CertCheck.SegprodOpPrem.one_op_frameEnter_guard eq).1
        · exact BeamcProofs.CertCheck.SegprodOpPrem.one_op_frameExit_guard eq
      · exact hf
    subst hfr
    exact ⟨BeamcProofs.CertCheck.SegprodOpPrem.saved_csrs_prog hsv rfl, Nat.le_refl 0, rfl, fun r hr => by cases hr⟩

/-! ## The run's first step -/

/-- The state after the compare. -/
def s1 (w : World) : MachEv.State World :=
  { RunWitness.s0 w with
    m := ((RunWitness.s0 w).m.setFlags
      (some ((RunWitness.s0 w).m.regs (7#u8 : Std.U8).val, (RunWitness.s0 w).m.regs (6#u8 : Std.U8).val))).adv }

/-- **The compare is a machine step** from `RunWitness.s0`. -/
theorem step0 (runtime : Runtime World) (w : World) :
    MachEvStep MachEv.Arch.x86 abiReal prog RunWitness.tbl runtime (RunWitness.s0 w) [] (s1 w) :=
  .localOp (ops := opsX) rfl rfl (MachStep.cmpRR (a := 7#u8) (b := 6#u8) rfl
    (by show (7#u8 : Std.U8).val < 32; decide) (by show (6#u8 : Std.U8).val < 32; decide)) (.of_mem rfl)

/-- The run of that step: each position is a walk boundary, none has an empty step. -/
def run (runtime : Runtime World) (w : World) : WRun (P runtime) abiReal where
  T := {
    st := fun k => if k = 0 then RunWitness.s0 w else s1 w
    ev := fun _ => []
    len := some 1
    step := fun k h => by
      obtain rfl : k = 0 := Nat.lt_one_iff.mp (h 1 rfl)
      exact step0 runtime w }
  B := fun _ => True
  Cut := fun x => x = (0, 0)
  E := fun _ => 0
  U := fun _ => False

/-- **The compare is a hop of the run.** -/
theorem hop0 (runtime : Runtime World) (w : World) :
    (run runtime w).T.hop (run runtime w).B (run runtime w).E (0, 0) [] (1, 0) := by
  refine .inr ⟨rfl, rfl, Nat.zero_lt_one, trivial, fun j h1 h2 => ?_, fun j hj n hn => ?_, rfl⟩
  · exact absurd h2 (Nat.not_lt.mpr h1)
  · cases hn
    exact hj

/-- **`HopRun` of that hop.** Its position is at no runtime call, so `lim` is asked there. -/
theorem hopRun (runtime : Runtime World) (w : World) : HopRun (run runtime w) 0 (0, 0) (1, 0) where
  env := rfl
  lim := by
    intro m _ h2 _
    obtain rfl : m = 0 := Nat.lt_one_iff.mp h2
    rfl

theorem no_callee (runtime : Runtime World) (w : World) :
    (P runtime).tbl.calleeAt (P runtime).prog ((run runtime w).T.st 0).func ((run runtime w).T.st 0).m.pc = none := rfl

/-- **`SegStat` and `HopRun` hold together**, at a hop of a machine run of an accepted function: both listed paths are
accepted and have a running walk state, and the hop's position is at no runtime call. -/
theorem segStat_hopRun (runtime : Runtime World) (w : World) :
    ∃ (P : WProg World) (R : WRun P abiReal), P.Shared ∧ 0 < P.nfun ∧ SegStat P 0 ∧
      (∀ pi : Std.Usize, pi = 0#usize ∨ pi = 1#usize → ∃ ar0 w0 y psT lits,
        Accepted (P.X 0) pi 0#usize ar0 w0 ∧ TgtAt (P.X 0) pi 0#usize ar0 w0 0 y psT lits ∧ y.2.2.2.2 = true) ∧
      R.T.hop R.B R.E (0, 0) [] (1, 0) ∧
      P.tbl.calleeAt P.prog (R.T.st 0).func (R.T.st 0).m.pc = none ∧ HopRun R 0 (0, 0) (1, 0) := by
  refine ⟨P runtime, run runtime w, shared runtime, Nat.zero_lt_one, segStat runtime, ?_, hop0 runtime w,
    no_callee runtime w, hopRun runtime w⟩
  rintro pi (rfl | rfl)
  · obtain ⟨y, psT, lits, h, hy⟩ := tgtAt0 (accepted0 runtime)
    exact ⟨_, _, y, psT, lits, accepted0 runtime, h, hy⟩
  · obtain ⟨y, psT, lits, h, hy⟩ := tgtAt0 (accepted1 runtime)
    exact ⟨_, _, y, psT, lits, accepted1 runtime, h, hy⟩

end BeamcProofs.RouteB.Checker.HopMachWitness
