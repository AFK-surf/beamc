import BeamcProofs.CertCheck.RaiseData

/-!
# `check_function_cut` accepts `g` of `RaiseProgram` (`CUT-WITNESS`; P1)

The extracted checker evaluated from `Arena.new` on function 0, no sub-call assumed, as `IdProgram.lean` does it: one
theorem per sub-call and host width.
-/

namespace BeamcProofs.CertCheck.RaiseProgram.G

open Aeneas Aeneas.Std Result BeamcCore.CertCheck beamc_core
open scoped BeamcProofs.CertCheck.Eval BeamcProofs.CertCheck.ArenaTab BeamcProofs.CertCheck.VecFold
open BeamcProofs.CertCheck.Witness (vec none32 step)
open BeamcProofs.CertCheck.ArenaTab (tabOf)

set_option maxRecDepth 131072
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 20000000

theorem struct_ok_32 (h : System.Platform.numBits = 32) :
    mach_verify.cert.check_func_struct low 0#usize .LinuxX86_64 gMach =
      ok (.Ok ()) := by
  conv_lhs => cbv
  first | done | rfl

theorem struct_ok_64 (h : System.Platform.numBits = 64) :
    mach_verify.cert.check_func_struct low 0#usize .LinuxX86_64 gMach =
      ok (.Ok ()) := by
  conv_lhs => cbv
  first | done | rfl

theorem struct_ok :
    mach_verify.cert.check_func_struct low 0#usize .LinuxX86_64 gMach =
      ok (.Ok ()) :=
  System.Platform.numBits_eq.elim struct_ok_32 struct_ok_64

theorem produce_ok_32 (h : System.Platform.numBits = 32) :
    mach_verify.segprod.produce ar0 gMach .LinuxX86_64 4#usize (alloc.vec.Vec.deref gCert.cut.cuts) sigs atoms =
      ok (.Ok { cut_labels := vec [0#u32, 1#u32], cut_blocks := vec [0#u32, 1#u32], segs := vec [gSeg0, gSeg1], exc_branches := vec [vec [], vec []] },
        gAr0) := by
  conv_lhs => cbv
  first | done | rfl

theorem produce_ok_64 (h : System.Platform.numBits = 64) :
    mach_verify.segprod.produce ar0 gMach .LinuxX86_64 4#usize (alloc.vec.Vec.deref gCert.cut.cuts) sigs atoms =
      ok (.Ok { cut_labels := vec [0#u32, 1#u32], cut_blocks := vec [0#u32, 1#u32], segs := vec [gSeg0, gSeg1], exc_branches := vec [vec [], vec []] },
        gAr0) := by
  conv_lhs => cbv
  first | done | rfl

theorem produce_ok :
    mach_verify.segprod.produce ar0 gMach .LinuxX86_64 4#usize (alloc.vec.Vec.deref gCert.cut.cuts) sigs atoms =
      ok (.Ok { cut_labels := vec [0#u32, 1#u32], cut_blocks := vec [0#u32, 1#u32], segs := vec [gSeg0, gSeg1], exc_branches := vec [vec [], vec []] },
        gAr0) :=
  System.Platform.numBits_eq.elim produce_ok_32 produce_ok_64

theorem cutAbi_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.cut_abi_lits .LinuxX86_64 atoms 8#u32 1#usize 0#u8 (vec []) =
      ok abi := by
  conv_lhs => cbv
  first | done | rfl

theorem cutAbi_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.cut_abi_lits .LinuxX86_64 atoms 8#u32 1#usize 0#u8 (vec []) =
      ok abi := by
  conv_lhs => cbv
  first | done | rfl

theorem cutAbi_ok :
    certcheck_mach.path_check.cut_abi_lits .LinuxX86_64 atoms 8#u32 1#usize 0#u8 (vec []) =
      ok abi :=
  System.Platform.numBits_eq.elim cutAbi_ok_32 cutAbi_ok_64

theorem path0_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.path gAr0 gSsa gSegs gCert 0#usize 0#usize bifs abi 15#u64 =
      ok (0#u8, gAr1, 21#u64) := by
  conv_lhs => cbv
  first | done | rfl

theorem path0_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.path gAr0 gSsa gSegs gCert 0#usize 0#usize bifs abi 15#u64 =
      ok (0#u8, gAr1, 21#u64) := by
  conv_lhs => cbv
  first | done | rfl

theorem path0_ok :
    certcheck_mach.path_check.path gAr0 gSsa gSegs gCert 0#usize 0#usize bifs abi 15#u64 =
      ok (0#u8, gAr1, 21#u64) :=
  System.Platform.numBits_eq.elim path0_ok_32 path0_ok_64

theorem path1_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.path gAr1 gSsa gSegs gCert 1#usize 0#usize bifs abi 37#u64 =
      ok (0#u8, gAr2, 44#u64) := by
  conv_lhs => cbv
  first | done | rfl

theorem path1_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.path gAr1 gSsa gSegs gCert 1#usize 0#usize bifs abi 37#u64 =
      ok (0#u8, gAr2, 44#u64) := by
  conv_lhs => cbv
  first | done | rfl

theorem path1_ok :
    certcheck_mach.path_check.path gAr1 gSsa gSegs gCert 1#usize 0#usize bifs abi 37#u64 =
      ok (0#u8, gAr2, 44#u64) :=
  System.Platform.numBits_eq.elim path1_ok_32 path1_ok_64

theorem path2_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.path gAr2 gSsa gSegs gCert 2#usize 1#usize bifs abi 52#u64 =
      ok (0#u8, gAr3, 54#u64) := by
  conv_lhs => cbv
  first | done | rfl

theorem path2_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.path gAr2 gSsa gSegs gCert 2#usize 1#usize bifs abi 52#u64 =
      ok (0#u8, gAr3, 54#u64) := by
  conv_lhs => cbv
  first | done | rfl

theorem path2_ok :
    certcheck_mach.path_check.path gAr2 gSsa gSegs gCert 2#usize 1#usize bifs abi 52#u64 =
      ok (0#u8, gAr3, 54#u64) :=
  System.Platform.numBits_eq.elim path2_ok_32 path2_ok_64

section Listed
attribute [local cbv_opaque] certcheck_mach.path_check.path

theorem listed_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.check_mach_listed gAr0 gSsa vals gSegs gCert abi =
      ok (0#u8, gAr3) := by
  have h0 := path0_ok
  have h1 := path1_ok
  have h2 := path2_ok
  conv at h0 => lhs; cbv
  conv at h1 => lhs; cbv
  conv at h2 => lhs; cbv
  conv_lhs => cbv
  step_by h0
  conv_lhs => cbv
  step_by h1
  conv_lhs => cbv
  step_by h2
  conv_lhs => cbv
  first | done | rfl

theorem listed_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.check_mach_listed gAr0 gSsa vals gSegs gCert abi =
      ok (0#u8, gAr3) := by
  have h0 := path0_ok
  have h1 := path1_ok
  have h2 := path2_ok
  conv at h0 => lhs; cbv
  conv at h1 => lhs; cbv
  conv at h2 => lhs; cbv
  conv_lhs => cbv
  step_by h0
  conv_lhs => cbv
  step_by h1
  conv_lhs => cbv
  step_by h2
  conv_lhs => cbv
  first | done | rfl

theorem listed_ok :
    certcheck_mach.path_check.check_mach_listed gAr0 gSsa vals gSegs gCert abi =
      ok (0#u8, gAr3) :=
  System.Platform.numBits_eq.elim listed_ok_32 listed_ok_64

end Listed

section Facts
attribute [local cbv_opaque] alloc.vec.Vec.resize

theorem keys_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.val_keys_distinct gAr3 =
      ok true := by
  obtain ⟨rest, p, hb⟩ := bitmap_new5 16385#usize (by scalar_tac)
  conv at hb => lhs; cbv
  conv_lhs => cbv
  step_by hb
  conv_lhs => cbv

theorem keys_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.val_keys_distinct gAr3 =
      ok true := by
  obtain ⟨rest, p, hb⟩ := bitmap_new5 16385#usize (by scalar_tac)
  conv at hb => lhs; cbv
  conv_lhs => cbv
  step_by hb
  conv_lhs => cbv

theorem keys_ok :
    certcheck_mach.val_keys_distinct gAr3 =
      ok true :=
  System.Platform.numBits_eq.elim keys_ok_32 keys_ok_64

attribute [local cbv_opaque] certcheck_mach.val_keys_distinct

theorem facts_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.arena_facts_ok gAr3 =
      ok true := by
  obtain ⟨rest, p, hb⟩ := bitmap_new5 16385#usize (by scalar_tac)
  have hv := keys_ok
  conv at hb => lhs; cbv
  conv at hv => lhs; cbv
  conv_lhs => cbv
  step_by hb
  conv_lhs => cbv
  step_by hv
  first | done | rfl

theorem facts_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.arena_facts_ok gAr3 =
      ok true := by
  obtain ⟨rest, p, hb⟩ := bitmap_new5 16385#usize (by scalar_tac)
  have hv := keys_ok
  conv at hb => lhs; cbv
  conv at hv => lhs; cbv
  conv_lhs => cbv
  step_by hb
  conv_lhs => cbv
  step_by hv
  first | done | rfl

theorem facts_ok :
    certcheck_mach.arena_facts_ok gAr3 =
      ok true :=
  System.Platform.numBits_eq.elim facts_ok_32 facts_ok_64

end Facts

section Check
attribute [local cbv_opaque] certcheck_mach.path_check.check_mach_listed certcheck_mach.arena_facts_ok

theorem check_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.check_mach gAr0 gSsa vals gSegs gCert abi =
      ok (0#u8, gAr3) := by
  have h0 := listed_ok
  have h1 := facts_ok
  conv at h0 => lhs; cbv
  conv at h1 => lhs; cbv
  conv_lhs => cbv
  step_by h0
  conv_lhs => cbv
  step_by h1
  conv_lhs => cbv
  first | done | rfl

theorem check_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.check_mach gAr0 gSsa vals gSegs gCert abi =
      ok (0#u8, gAr3) := by
  have h0 := listed_ok
  have h1 := facts_ok
  conv at h0 => lhs; cbv
  conv at h1 => lhs; cbv
  conv_lhs => cbv
  step_by h0
  conv_lhs => cbv
  step_by h1
  conv_lhs => cbv
  first | done | rfl

theorem check_ok :
    certcheck_mach.path_check.check_mach gAr0 gSsa vals gSegs gCert abi =
      ok (0#u8, gAr3) :=
  System.Platform.numBits_eq.elim check_ok_32 check_ok_64

end Check

section Function
attribute [local cbv_opaque] mach_verify.cert.check_func_struct mach_verify.segprod.produce
  certcheck_mach.path_check.check_mach

theorem functionCut_ok_32 (h : System.Platform.numBits = 32) :
    certcheck_mach.path_check.check_function_cut low .LinuxX86_64 machProg certs sigs 0#usize =
      ok 0#u8 := by
  have h0 := struct_ok
  have h1 := produce_ok
  have h2 := check_ok
  conv at h0 => lhs; cbv
  conv at h1 => lhs; cbv
  conv at h2 => lhs; cbv
  conv_lhs => cbv
  step_by h0
  conv_lhs => cbv
  step_by h1
  conv_lhs => cbv
  step_by h2
  conv_lhs => cbv
  first | done | rfl

theorem functionCut_ok_64 (h : System.Platform.numBits = 64) :
    certcheck_mach.path_check.check_function_cut low .LinuxX86_64 machProg certs sigs 0#usize =
      ok 0#u8 := by
  have h0 := struct_ok
  have h1 := produce_ok
  have h2 := check_ok
  conv at h0 => lhs; cbv
  conv at h1 => lhs; cbv
  conv at h2 => lhs; cbv
  conv_lhs => cbv
  step_by h0
  conv_lhs => cbv
  step_by h1
  conv_lhs => cbv
  step_by h2
  conv_lhs => cbv
  first | done | rfl

/-- `g` is accepted, from `Arena.new`. -/
theorem functionCut_ok :
    certcheck_mach.path_check.check_function_cut low .LinuxX86_64 machProg certs sigs 0#usize =
      ok 0#u8 :=
  System.Platform.numBits_eq.elim functionCut_ok_32 functionCut_ok_64

end Function

end BeamcProofs.CertCheck.RaiseProgram.G
