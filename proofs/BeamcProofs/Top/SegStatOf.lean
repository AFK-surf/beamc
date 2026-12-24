import BeamcProofs.CertCheck.FreeAccepted
import BeamcProofs.RouteB.Checker.HopMachOf
import BeamcProofs.Top.CutProg

/-!
# `SegStat` of an accepted function (HOP-OF-MACH; V2)

`HopMachOf.SegStat` is what the machine half of a silent step asks of one function's segments. `segStat_of` reads it off
the acceptance, for the whole program `CutProg.wprog` on x86-64:

* `chk`: `check_mach_listed`'s first loop checks every segment in the producer's last arena (`ListedCuts`);
* `hreg`: `cut_abi`'s heap register;
* `nw`, `free`: `check_mach`'s register roles (`RolesFree`, `FreeAccepted`, P4), of which none is SP or `ctx`;
* `keep`: the structural check 62 (`StructProg.pinOk`).

Named premises, `SegOwes`: `roles` (FRAME-STEP-PIN: `segprod::reg_roles` stops listing SP and `ctx`, #2071, P4);
`mem` (`segprod` refuses a write at the address `NONE`, #2071, P4); `short` (TERMCMP-COUNT-U32, #2118, P1); `setcc`,
`csrs` (the producer's facts, #2077, P3); `logic` (the linked program's x86-64 flag rule).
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

/-- **What is still owed of each accepted function's segments**, by row (see the file's header). -/
structure SegOwes (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) (g : Nat) (d : CutFnData) : Prop where
  roles : BeamcProofs.CertCheck.RolesFree.Free d.abi MachEv.Arch.x86.spReg MachEv.Arch.x86.ctxReg
  mem : ∀ (ci : Usize) (hs : ci.val < d.segs.val.length) (j : Nat) stp,
    d.segs.val[ci.val].steps.val[j]? = some stp →
      BeamcProofs.CertCheck.SegCheckSound.MemAddrs (alloc.vec.Vec.deref stp.writes)
  short : ∀ pi ci ar0 w0 i y psT lits, Accepted (cutCtxOf E p t g d) pi ci ar0 w0 →
    TgtAt (cutCtxOf E p t g d) pi ci ar0 w0 i y psT lits → y.2.2.2.2 = true → y.2.1.mem.val.length < 4294967296
  logic : (E.prog.consts g).logicFlags = true
  setcc : ∀ sigs atoms (cl : Call d.mf sigs atoms) kind ws, cl.r = .Ok (.Step kind ws) →
    ∀ cond dst, cl.op = .SetCC cond dst → cond ≠ .MulOvf ∧ cond ≠ .Unord ∧ cond ≠ .Ord
  csrs : ∀ (f : U32), ((∃ sigs atoms, ∃ (cl : Call d.mf sigs atoms) (kind : _) (ws : _),
      cl.r = .Ok (.Step kind ws) ∧ (cl.op = .FrameEnter f ∨ cl.op = .FrameExit f)) ∨ f = d.mf.frame_size) →
    ∀ sv, mach_verify.segprod.saved_csrs d.mf = ok sv →
      E.prog.saved MachEv.Arch.x86 g = sv.val.map (·.val) ∧ 8 * sv.val.length ≤ f.val ∧
        f.val % 8 = 0 ∧ ∀ r ∈ sv.val, r.val < 65536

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

/-- `SegOwes.setcc` at the producer's table, which runs over the same function. -/
theorem setcc_of {V : SegCalls} {mf : BeamcCore.Mach.mach.PhysMachFunction} (e : V.mf = mf)
    (h : ∀ sigs atoms (cl : Call mf sigs atoms) kind ws, cl.r = .Ok (.Step kind ws) →
      ∀ cond dst, cl.op = .SetCC cond dst → cond ≠ .MulOvf ∧ cond ≠ .Unord ∧ cond ≠ .Ord) :
    ∀ (cl : Call V.mf V.sigs V.atoms) kind ws, cl.r = .Ok (.Step kind ws) →
      ∀ cond dst, cl.op = .SetCC cond dst → cond ≠ .MulOvf ∧ cond ≠ .Unord ∧ cond ≠ .Ord := by
  subst e
  exact h _ _

/-- `SegOwes.csrs` at the producer's table. -/
theorem csrs_of {V : SegCalls} {mf : BeamcCore.Mach.mach.PhysMachFunction} {S S' : List Nat} (e : V.mf = mf)
    (es : S' = S)
    (h : ∀ (f : U32), ((∃ sigs atoms, ∃ (cl : Call mf sigs atoms) (kind : _) (ws : _),
        cl.r = .Ok (.Step kind ws) ∧ (cl.op = .FrameEnter f ∨ cl.op = .FrameExit f)) ∨ f = mf.frame_size) →
      ∀ sv, mach_verify.segprod.saved_csrs mf = ok sv →
        S = sv.val.map (·.val) ∧ 8 * sv.val.length ≤ f.val ∧ f.val % 8 = 0 ∧ ∀ r ∈ sv.val, r.val < 65536) :
    ∀ (f : U32), ((∃ (cl : Call V.mf V.sigs V.atoms) (kind : _) (ws : _),
        cl.r = .Ok (.Step kind ws) ∧ (cl.op = .FrameEnter f ∨ cl.op = .FrameExit f)) ∨ f = V.mf.frame_size) →
      ∀ sv, mach_verify.segprod.saved_csrs V.mf = ok sv →
        S' = sv.val.map (·.val) ∧ 8 * sv.val.length ≤ f.val ∧ f.val % 8 = 0 ∧ ∀ r ∈ sv.val, r.val < 65536 := by
  subst e es
  exact fun f hf => h f (hf.imp_left fun ⟨cl, kind, ws, x⟩ => ⟨_, _, cl, kind, ws, x⟩)

/-- **`SegStat` of an accepted function** on x86-64, from what `SegOwes` names. -/
theorem segStat_of (st : ProgStruct low mach') (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    {g : Nat} (hg : g < mach'.functions.val.length) (O : SegOwes E p t g (D g)) :
    SegStat (wprog E p t mach'.functions.val.length D W rd) g := by
  have hd := A.acc g hg
  have ha : (wprog E p t mach'.functions.val.length D W rd).arch = MachEv.Arch.x86 := L.arch
  have hW : (wprog E p t mach'.functions.val.length D W rd).W g = W g := rfl
  exact {
    arch := ha
    real := rfl
    hreg := by
      rw [ha]
      exact CutFnStat.cut_abi_x86_heap hd.abi
    chk := fun ci hs => by
      rw [hW, A.arF g hg]
      exact chk_of hd ci.val hs
    mem := O.mem
    nw := fun ci hs j stp hj => by
      rw [ha]
      exact BeamcProofs.CertCheck.RolesFree.nw_of_roles hd.checked O.roles (List.getElem?_eq_getElem hs) hj
    free := by
      rw [ha]
      exact free_of hd O.roles
    short := O.short
    keep := fun j op hj => by
      rw [hW, A.mf g hg] at hj
      rw [ha]
      exact keep_of_pinOk (st.pinOk g _ j op hd.mf hj)
    logic := O.logic
    setcc := setcc_of (A.mf g hg) O.setcc
    csrs := csrs_of (A.mf g hg) (congrArg (fun a => E.prog.saved a g) L.arch) O.csrs }

end

end BeamcProofs.Top.SegStatOf
