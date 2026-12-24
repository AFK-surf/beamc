import BeamcProofs.CertCheck.FreeAccepted
import BeamcProofs.CertCheck.SegprodOpPrem
import BeamcProofs.RouteB.Checker.HopMachOf
import BeamcProofs.Top.CutProg

/-!
# `SegStat` of an accepted function (HOP-OF-MACH; V2)

`HopMachOf.SegStat` is what the machine half of a silent step asks of one function's segments. `segStat_of` proves it of
the whole program `CutProg.wprog` on x86-64, from the acceptance and the linked program:

* `chk`: `check_mach_listed`'s first loop checks every segment in the producer's last arena (`ListedCuts`);
* `nw`, `free`: `check_mach`'s register roles (`RolesFree`, `FreeAccepted`, P4), of which none is SP or `ctx`;
* `keep`: the structural check 62 (`StructProg.pinOk`);
* `csrs`: `produce`'s frame facts (`SegprodOpPrem`, P3) and the linked program's CSR masks (`LinkedX86.mask`);
* `hreg`: `cut_abi`'s heap register; `real`: `cutCtxOf` is stated at `abiReal`.

Named premises: `short`, until TERMCMP-COUNT-U32 (#2118, P1) drops the field; and `logic`, the linked program's x86-64
flag rule (`InstanceOf.consts`), which `LinkedX86` does not carry (`CodeStaticCut.codeStatic_of_cut` asks the same).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.SegStatOf

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.StructProg (ProgStruct)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.HopMachOf (SegStat)
open BeamcProofs.Sim
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutProg

variable {World : Type}

/-- Check 62's op writes neither SP nor `ctx`: both are pinned, and neither is the heap register. -/
theorem keep_of_pinOk {op : beamc_core.mach.MachOp} (h : BeamcProofs.CertCheck.StructProg.PinOk MachEv.Arch.x86 op) :
    BeamcProofs.Sim.F0.CertCheck.writesConfig op = false ∧
      ∀ d, BeamcProofs.Sim.F0.CertCheck.localDst op = some d →
        d ∉ [MachEv.Arch.x86.ctxReg, MachEv.Arch.x86.spReg] := by
  refine ⟨h.1, fun d hd hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases h.2 d hd with hp | rfl
  · rcases hm with rfl | rfl <;> revert hp <;> decide
  · revert hm
    decide

section
variable {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World}
  {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData}

/-- `check_segment` accepts each segment of an accepted function in the producer's last arena. -/
theorem chk_of {target : BeamcCore.Opt.Target} {g : Nat} {d : CutFnData} (hd : d.Accepts low target mach' certs sigs g)
    (ci : Nat) (h : ci < d.segs.val.length) : opt_verify.seg.check_segment d.arP d.segs.val[ci] = ok true := by
  obtain ⟨-, hlen, -⟩ := checkMachListed_meta hd.listed
  obtain ⟨_, s, _, -, hs, -, -, hck, -⟩ :=
    (BeamcProofs.CertCheck.ListedCuts.checkMach_cutRow hd.listed).2 ci (by omega)
  rw [List.getElem?_eq_getElem h] at hs
  cases hs
  exact hck

/-- No state of an accepted walk holds a node in SP or `ctx` (`FreeAccepted`, P4), at the program's context. -/
theorem free_of {target : BeamcCore.Opt.Target} {g : Nat} {d : CutFnData} (hd : d.Accepts low target mach' certs sigs g)
    (hf : BeamcProofs.CertCheck.RolesFree.Free d.abi MachEv.Arch.x86.spReg MachEv.Arch.x86.ctxReg) :
    ∀ pi ci ar0 w0 i y psT lits, Accepted (cutCtxOf E p t g d) pi ci ar0 w0 →
      TgtAt (cutCtxOf E p t g d) pi ci ar0 w0 i y psT lits → y.2.2.2.2 = true →
      BeamcProofs.CertCheck.RegsIn.RegsIn
        (fun r => r ≠ MachEv.Arch.x86.spReg ∧ r ≠ MachEv.Arch.x86.ctxReg) y.2.1 := by
  have hc := hd.checked
  have ha := hd.abi
  exact fun _ _ _ _ _ _ _ _ hA hT hy =>
    BeamcProofs.CertCheck.FreeAccepted.free_of_accepted (X := cutCtxOf E p t g d) (vals := d.vals) hc ha hf hA hT hy

/-- `cut_abi`'s roles on x86-64 are neither SP nor `ctx`. -/
theorem roles_of {g : Nat} {d : CutFnData} (hd : d.Accepts low .LinuxX86_64 mach' certs sigs g)
    {rg : mach_verify.segprod.Regs}
    (h : ∃ ri, BeamcCore.CertCheck.mach.reg_info .LinuxX86_64 = ok ri ∧ mach_verify.segprod.regs_of ri = ok rg) :
    BeamcProofs.CertCheck.RolesFree.Free d.abi MachEv.Arch.x86.spReg MachEv.Arch.x86.ctxReg := by
  have hri : BeamcCore.CertCheck.mach.reg_info .LinuxX86_64 = ok beamc_core.mach.X86_REGS := rfl
  obtain ⟨ri, h1, hrg⟩ := h
  rw [hri] at h1
  obtain rfl := Result.ok_injective h1
  exact BeamcProofs.CertCheck.RolesFree.free_x86 hri hrg hd.abi

/-- **`csrs`**: the saved registers of an accepted function, at its own frame and at each frame op it has a step for. -/
theorem csrs_of {V : SegCalls} {g : Nat} {d : CutFnData} (hd : d.Accepts low .LinuxX86_64 mach' certs sigs g)
    (e : V.mf = d.mf) (L : LinkedX86 E mach') :
    ∀ (f : U32), ((∃ (cl : Call V.mf V.sigs V.atoms) (kind : _) (ws : _),
        cl.r = .Ok (.Step kind ws) ∧ (cl.op = .FrameEnter f ∨ cl.op = .FrameExit f)) ∨ f = V.mf.frame_size) →
      ∀ sv, mach_verify.segprod.saved_csrs V.mf = ok sv →
        E.prog.saved MachEv.Arch.x86 g = sv.val.map (·.val) ∧ 8 * sv.val.length ≤ f.val ∧ f.val % 8 = 0 ∧
          ∀ r ∈ sv.val, r.val < 65536 := by
  intro f hf sv hsv
  have hfr : f = V.mf.frame_size := by
    rcases hf with ⟨cl, kind, ws, hr, ho⟩ | rfl
    · have eq := cl.eq
      rw [hr] at eq
      rcases ho with ho | ho <;> rw [ho] at eq
      · exact (BeamcProofs.CertCheck.SegprodOpPrem.one_op_frameEnter_guard eq).1
      · exact BeamcProofs.CertCheck.SegprodOpPrem.one_op_frameExit_guard eq
    · rfl
  subst hfr
  rw [e] at hsv ⊢
  obtain ⟨_, _, -, hp, -⟩ := hd.segs
  obtain ⟨h8, hm⟩ := BeamcProofs.CertCheck.SegprodOpPrem.frame_nums hp hsv
  refine ⟨BeamcProofs.CertCheck.SegprodOpPrem.saved_csrs_prog hsv ?_, h8, hm,
    (BeamcProofs.CertCheck.SegprodOpPrem.saved_csrs_small hsv).1⟩
  rw [L.mask, hd.mf]
  rfl

/-- **`SegStat` of an accepted function** on x86-64, given the linked program's flag rule. -/
theorem segStat_of (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) (logic : (E.prog.consts g).logicFlags = true)
    (short : ∀ pi ci ar0 w0 i y psT lits, Accepted (cutCtxOf E p t g (D g)) pi ci ar0 w0 →
      TgtAt (cutCtxOf E p t g (D g)) pi ci ar0 w0 i y psT lits → y.2.2.2.2 = true →
      y.2.1.mem.val.length < 4294967296) :
    SegStat (wprog E p t mach'.functions.val.length D W rd) g := by
  have hd := A.acc g hg
  have ha : (wprog E p t mach'.functions.val.length D W rd).arch = MachEv.Arch.x86 := L.arch
  have roles := roles_of hd (A.calls g hg).ri
  have hW : (wprog E p t mach'.functions.val.length D W rd).W g = W g := rfl
  exact {
    arch := ha
    real := rfl
    hreg := by
      rw [ha]
      exact CutFnStat.cut_abi_x86_heap hd.abi
    short := short
    chk := fun ci hs => by
      rw [hW, A.arF g hg]
      exact chk_of hd ci.val hs
    nw := fun ci hs j stp hj => by
      rw [ha]
      exact BeamcProofs.CertCheck.RolesFree.nw_of_roles hd.checked roles (List.getElem?_eq_getElem hs) hj
    free := by
      rw [ha]
      exact free_of hd roles
    keep := fun j op hj => by
      rw [hW, A.mf g hg] at hj
      rw [ha]
      exact keep_of_pinOk (st.pinOk g _ j op hd.mf hj)
    logic := logic
    csrs := by
      have hx : ((wprog E p t mach'.functions.val.length D W rd).X g).arch = MachEv.Arch.x86 := L.arch
      rw [hx]
      exact csrs_of hd (A.mf g hg) L }

end

end BeamcProofs.Top.SegStatOf
