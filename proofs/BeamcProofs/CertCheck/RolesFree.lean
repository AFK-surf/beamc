import BeamcProofs.CertCheck.BarNcKeepRun
import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.SegprodGcSite

/-! # No step names SP or `ctx` (FRAME-STEP-PIN, P4)

`FrameCoh.cohAtP_iterPin`'s two premises at a step of an accepted `check_mach`, from the checker's register roles
(`Free`: no role is SP or `ctx`):

* `nw_of_roles` (`nw`): no write of a step names either, by `seg_writes_ok`.
* `free_tgtAt` (`free`): no state of a listed path's walk holds a node in either, by `RegsIn.regsIn_run`.
  `leaves`: the register reads of the path's end arena `arE` name roles, the last fact of `CutWalk.Accepted`;
  `FreeAccepted.free_of_accepted` is the theorem with it supplied.
* `free_x86` (`Free`): `segprod::reg_roles` lists neither on x86-64.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.RolesFree

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.RegsIn
open BeamcProofs.CertCheck.BarNcKeepRun

/-- No register role is `spR` or `ctxR`. -/
def Free (abi : certcheck_mach.path_check.Abi) (spR ctxR : Nat) : Prop :=
  ∀ q ∈ (alloc.vec.Vec.deref abi.reg_roles).val, q.val ≠ spR ∧ q.val ≠ ctxR

theorem Free.inRoles {abi : certcheck_mach.path_check.Abi} {spR ctxR r : Nat} (hf : Free abi spR ctxR)
    (h : InRoles abi r) : r ≠ spR ∧ r ≠ ctxR := by
  obtain ⟨q, hq, rfl⟩ := h
  exact hf q hq

/-- **`nw`**: no write of a step of an accepted segment names SP or `ctx`. -/
theorem nw_of_roles {arA arA' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {vals : Slice BeamcCore.Opt.witness.ValFact}
    {segs : Slice opt_verify.seg.Segment} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi}
    (hcm : certcheck_mach.path_check.check_mach arA f vals segs cert abi = ok (opt_verify.VALID, arA'))
    {spR ctxR : Nat} (hf : Free abi spR ctxR) {i : Nat} {s : opt_verify.seg.Segment} (hs : segs.val[i]? = some s)
    {j : Nat} {stp : opt_verify.seg.SymStep} (hj : s.steps.val[j]? = some stp) :
    ∀ r : U32, r.val = spR ∨ r.val = ctxR → NoWrite (alloc.vec.Vec.deref stp.writes).val (.Reg r) := by
  intro r hr w hw hl
  rw [BeamcProofs.Ssa.deref_val] at hw
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  obtain ⟨h1, h2⟩ := hf r (BeamcProofs.CertCheck.RegRoles.checkMach_segWrites hcm hs j stp hj k hk r hl)
  exact hr.elim h1 h2

/-- **`free`**: a running state of a listed path's walk holds no node in SP or `ctx`. -/
theorem free_tgtAt {World : Type} {X : BeamcProofs.CertCheck.CutWalk.CutCtx World}
    {arA arA' : BeamcCore.Opt.ssa_sym.sym.Arena} {vals : Slice BeamcCore.Opt.witness.ValFact}
    (hcm : certcheck_mach.path_check.check_mach arA X.f vals X.segs X.cert X.abi = ok (opt_verify.VALID, arA'))
    {target : BeamcCore.Opt.Target} {names : Slice String} {fs : U32} {np : Usize} {mask : U8}
    {lts : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    (habi : certcheck_mach.path_check.cut_abi_lits target names fs np mask lts = ok X.abi)
    {spR ctxR : Nat} (hf : Free X.abi spR ctxR)
    {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (hT : BeamcProofs.CertCheck.CutWalk.TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {arE : BeamcCore.Opt.ssa_sym.sym.Arena} (leaves : LeavesIn (InRoles X.abi) arE)
    (pre : y.1.nodes.val <+: arE.nodes.val) :
    RegsIn (fun r => r ≠ spR ∧ r ≠ ctxR) y.2.1 := by
  obtain ⟨hpc, hpx, hs, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp0, ar4s, st2s, ps0, al, smf0, q0, hstart, -, -, -, hsm, -, -, hasp, -, hrun⟩ := hT
  have hsg := List.getElem?_eq_getElem hs
  have hW : SegWritesIn (InRoles X.abi) X.segs.val[ci.val] := fun j stp hj k hk rr hl =>
    ⟨rr, BeamcProofs.CertCheck.RegRoles.checkMach_segWrites hcm hsg j stp hj k hk rr hl, rfl⟩
  have hSM : SIn (InRoles X.abi) st2s := by
    have h0 := sIn_start hcm habi hstart
    have hfM := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hfM
    obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
    have hr : st2s.regs = st.regs := by rw [hst2s]; exact congrArg (·.regs) hfM
    have hh : st2s.heap_reg = st.heap_reg := by rw [hst2s]; exact congrArg (·.heap_reg) hfM
    exact ⟨fun r y ⟨e, he, h1, h2⟩ => h0.1 r y ⟨e, by rw [← hr]; exact he, h1, h2⟩,
      by rw [hh]; exact h0.2⟩
  have h : RegsIn (InRoles X.abi) y.2.1 := (regsIn_run (InRoles X.abi) ⟨fun _ => 0, fun _ => 0, none, none, none⟩
    hrun (.inl hy) hW (leaves.of_prefix pre) hSM).1
  exact fun r n hr => hf.inRoles (h r n hr)

/-- x86-64's listed registers (`mach.rs` `X86_REGS`) are neither `rsp` nor `r15`. -/
theorem x86_listed_ne :
    (∀ a ∈ beamc_core.mach.X86_REGS.alloc.val, a.val ≠ 4 ∧ a.val ≠ 15) ∧
    (∀ a ∈ beamc_core.mach.X86_REGS.falloc.val, a.val ≠ 4 ∧ a.val ≠ 15) ∧
    beamc_core.mach.X86_REGS.s0.val = 10 ∧ beamc_core.mach.X86_REGS.s1.val = 11 ∧
    beamc_core.mach.X86_REGS.fs0.val = 46 ∧ beamc_core.mach.X86_REGS.fs1.val = 47 ∧
    beamc_core.mach.X86_REGS.heap.val = 13 ∧ beamc_core.mach.X86_REGS.reds.val = 14 := by
  unfold beamc_core.mach.X86_REGS beamc_core.mach.X86_ALLOC beamc_core.mach.X86_FALLOC
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro a ha
    simp [Array.to_slice, Array.make] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro a ha
    simp [Array.to_slice, Array.make] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **`Free` on x86-64**: the checker's roles are `segprod::reg_roles` (`BarNcKeepRun.cut_abi_roles`), which lists
neither SP nor `ctx`. -/
theorem free_x86 {target : BeamcCore.Opt.Target} {rg : mach_verify.segprod.Regs}
    {abi : certcheck_mach.path_check.Abi}
    (hri : BeamcCore.CertCheck.mach.reg_info target = ok beamc_core.mach.X86_REGS)
    (hrg : mach_verify.segprod.regs_of beamc_core.mach.X86_REGS = ok rg)
    {names : Slice String} {fs : U32} {np : Usize} {mask : U8}
    {lts : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    (habi : certcheck_mach.path_check.cut_abi_lits target names fs np mask lts = ok abi) :
    Free abi BeamcProofs.Sim.MachEv.Arch.x86.spReg BeamcProofs.Sim.MachEv.Arch.x86.ctxReg := by
  intro q hq
  rw [BeamcProofs.Ssa.deref_val] at hq
  show q.val ≠ 4 ∧ q.val ≠ 15
  have hl := BeamcProofs.CertCheck.BarNcKeep.regRoles_listed hri hrg (cut_abi_roles habi) q hq
  unfold mach_verify.segprod.regs_of at hrg
  obtain ⟨v0, h0, hrg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrg
  obtain ⟨v1, h1, hrg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrg
  obtain ⟨v2, -, hrg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrg
  obtain ⟨v3, -, hrg⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hrg
  have erg := (Result.ok_injective hrg).symm
  subst erg
  obtain ⟨na, nf, e0, e1, ef0, ef1, eh, er⟩ := x86_listed_ne
  have cv : ∀ x : U8, (UScalar.cast .U32 x : U32).val = x.val := BeamcProofs.CertCheck.SegprodSound.cast32_val
  unfold BeamcProofs.CertCheck.BarNcKeep.Listed at hl
  rcases hl with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [cv]
    exact na x (BeamcProofs.CertCheck.BarNcKeep.toVec8 h0 ▸ hx)
  · rw [cv]
    exact nf x (BeamcProofs.CertCheck.BarNcKeep.toVec8 h1 ▸ hx)
  all_goals (rw [cv]; dsimp only; omega)

end BeamcProofs.CertCheck.RolesFree
