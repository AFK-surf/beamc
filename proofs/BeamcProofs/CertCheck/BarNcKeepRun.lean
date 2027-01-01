import BeamcProofs.CertCheck.BarNcKeep
import BeamcProofs.CertCheck.BarNcStart

/-! # BAR-NC-KEEP assembled on an accepted `check_mach`'s walk (P4)

Part C on a walk of an accepted `check_mach` (`regsIn_checkMach`): with `P := (· ∈ reg_roles)`,
`RegsIn.regsIn_run`'s premises come from the checker's fail-closed checks — `SegWritesIn` from
`seg_writes_ok` (`RegRoles.checkMach_segWrites`), `LeavesIn` on the walk's arena (a prefix of the
final one) from `reg_leaves_ok` (`RegRoles.checkMach_leaves`), and `SIn` at the start from
`contract_regs_ok` and `cut_abi`'s heap register (`BarNcStart`). With parts A (`call_clobbers`)
and B (the row's register frame), `keepW_checkMach` / `keepW_checkMachPK` are
`keepW` (every register that holds a node keeps its word) at a `call_clobbers` / `call_clobbers_pinned_kept` barrier step.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.BarNcKeepRun

open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.RegsIn
open BeamcProofs.CertCheck.SegprodClobbers (CsrX86)

/-- The checker's register roles as a predicate on register numbers. -/
def InRoles (abi : certcheck_mach.path_check.Abi) (r : Nat) : Prop :=
  ∃ q ∈ (alloc.vec.Vec.deref abi.reg_roles).val, q.val = r

/-- **Part C on an accepted `check_mach`'s walk**: every register the walk state holds a node in
is a register role. -/
theorem regsIn_checkMach {arA arA' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {vals : Slice BeamcCore.Opt.witness.ValFact}
    {segs : Slice opt_verify.seg.Segment} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi}
    (hcm : certcheck_mach.path_check.check_mach arA f vals segs cert abi =
      ok (opt_verify.VALID, arA'))
    (R : BeamcProofs.SsaSym.W.Reads) {i : Nat} {s : opt_verify.seg.Segment}
    (hs : segs.val[i]? = some s)
    {choices : Slice U32} {cfg : BeamcProofs.CertCheck.CutWalk.SmfCtx}
    {x0 : BeamcProofs.RouteB.Checker.Walk.WState}
    {ps0 : certcheck_mach.path_check.P} {q0 : BeamcProofs.CertCheck.CutWalk.SmfState} {n : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ps : certcheck_mach.path_check.P}
    {q : BeamcProofs.CertCheck.CutWalk.SmfState}
    (h : BeamcProofs.CertCheck.CutWalk.WalkRun s choices cfg x0 ps0 q0 n y ps q)
    (hy : y.2.2.2.2 = true ∨ ∀ k, y.2.2.2.1 = .Bad k → k = opt_verify.VALID)
    (pre : y.1.nodes.val <+: arA'.nodes.val) (h0 : SIn (InRoles abi) x0.2.1) :
    RegsIn (InRoles abi) y.2.1 := by
  have hW : SegWritesIn (InRoles abi) s := fun j stp hj k hk rr hl =>
    ⟨rr, BeamcProofs.CertCheck.RegRoles.checkMach_segWrites hcm hs j stp hj k hk rr hl, rfl⟩
  have hL : LeavesIn (InRoles abi) arA' := fun i n r hn hl =>
    ⟨r, BeamcProofs.CertCheck.RegRoles.checkMach_leaves hcm i n r hn hl, rfl⟩
  exact (regsIn_run (InRoles abi) R h hy hW (hL.of_prefix pre) h0).1

/-- `SIn` at the start of a walk of an accepted `check_mach` whose ABI is `cut_abi`'s. -/
theorem sIn_start {arA arA' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {vals : Slice BeamcCore.Opt.witness.ValFact}
    {segs : Slice opt_verify.seg.Segment} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi}
    (hcm : certcheck_mach.path_check.check_mach arA f vals segs cert abi =
      ok (opt_verify.VALID, arA'))
    {target : BeamcCore.Opt.Target} {names : Slice String} {fs : U32} {np : Usize} {mask : U8}
    (habi : certcheck_mach.path_check.cut_abi_lits target names fs np mask lts = ok abi)
    {bifs : Slice (U32 × U32 × Usize)} {c : Nat}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {work work1 : U64} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {env : alloc.vec.Vec U32}
    {rd : alloc.vec.Vec Bool} {lits : certcheck_word.Lits}
    (h : BeamcProofs.CertCheck.CutWalk.StartRun f cert abi bifs c ar0 work work1 ar st env rd lits) :
    SIn (InRoles abi) st :=
  BeamcProofs.CertCheck.BarNcStart.startRun_sIn_checkMach hcm h
    (.inr (BeamcProofs.CertCheck.BarNcStart.cut_abi_heap habi))

/-- `cut_abi`'s `reg_roles` is `segprod::reg_roles target`. -/
theorem cut_abi_roles {target : BeamcCore.Opt.Target} {names : Slice String} {fs : U32}
    {np : Usize} {mask : U8}
    {lts : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U64)}
    {abi : certcheck_mach.path_check.Abi}
    (h : certcheck_mach.path_check.cut_abi_lits target names fs np mask lts = ok abi) :
    mach_verify.segprod.reg_roles target = ok abi.reg_roles := by
  unfold certcheck_mach.path_check.cut_abi_lits at h
  obtain ⟨ri, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨_, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨v2, hv2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have e := (Result.ok_injective h).symm
  subst e
  exact hv2

/-- **BAR-NC-KEEP (`keepW`) at a `call_clobbers` barrier step of an accepted `check_mach`'s walk**
(T7 `CallFunc`, T8 `CallBif` / resolver rows, T9 `Send`): a register the walk state `st` holds a
node in and the step does not write keeps its word across the call. Premises: the walk reaches `st`
(`RegsIn` from `regsIn_checkMach`), the producer's `Prod` reads `reg_info target` (`hrg`,
`SegprodDispatch`), the step's writes name `call_clobbers`' locations (`hloc`, E2 `Barrier.lean`),
and the call keeps the callee-saved registers, `sp` and `ctx` (`keep`, `RowKeep.rowSat_keeps`). -/
theorem keepW_checkMach {abi : certcheck_mach.path_check.Abi} {st : certcheck_mach.MState}
    (hin : RegsIn (InRoles abi) st)
    {target : BeamcCore.Opt.Target} {ri : beamc_core.mach.RegInfo}
    (hri : BeamcCore.CertCheck.mach.reg_info target = ok ri)
    (hroles : mach_verify.segprod.reg_roles target = ok abi.reg_roles)
    {p : mach_verify.segprod.Prod} (hrg : mach_verify.segprod.regs_of ri = ok p.ri)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {rets : Slice U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write} {writes : List opt_verify.seg.Write}
    {regA regB : Nat → BitVec 64}
    (hcc : mach_verify.segprod.call_clobbers p ar rets = ok (ws, ar'))
    (hloc : ∀ w ∈ ws.val, ∃ w' ∈ writes, w'.loc = w.loc)
    (keep : ∀ q : U32, CsrX86 q ∨ q = UScalar.cast .U32 p.ri.sp ∨ q = UScalar.cast .U32 p.ri.ctx →
      regB q.val = regA q.val) :
    ∀ r y, RegHolds st r y →
      (∀ j (hj : j < writes.length) (r' : U32), writes[j].loc = .Reg r' → r'.val ≠ r) →
      regB r = regA r :=
  BeamcProofs.CertCheck.BarNcKeep.keepW_callClobbers (Holds := RegHolds st) (roles := alloc.vec.Vec.deref abi.reg_roles)
    hri hrg hroles (by simp [BeamcProofs.Ssa.deref_val]) hin hcc hloc keep

/-- `keepW_checkMach` at a `call_clobbers_pinned_kept` barrier step (T13 `BifCmp`). -/
theorem keepW_checkMachPK {abi : certcheck_mach.path_check.Abi} {st : certcheck_mach.MState}
    (hin : RegsIn (InRoles abi) st)
    {target : BeamcCore.Opt.Target} {ri : beamc_core.mach.RegInfo}
    (hri : BeamcCore.CertCheck.mach.reg_info target = ok ri)
    (hroles : mach_verify.segprod.reg_roles target = ok abi.reg_roles)
    {p : mach_verify.segprod.Prod} (hrg : mach_verify.segprod.regs_of ri = ok p.ri)
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {rets : Slice U32}
    {ws : alloc.vec.Vec opt_verify.seg.Write} {writes : List opt_verify.seg.Write}
    {regA regB : Nat → BitVec 64}
    (hcc : mach_verify.segprod.call_clobbers_pinned_kept p ar rets = ok (ws, ar'))
    (hloc : ∀ w ∈ ws.val, ∃ w' ∈ writes, w'.loc = w.loc)
    (keep : ∀ q : U32, CsrX86 q ∨ q = UScalar.cast .U32 p.ri.sp ∨ q = UScalar.cast .U32 p.ri.ctx ∨
      q = UScalar.cast .U32 p.ri.heap ∨ q = UScalar.cast .U32 p.ri.reds →
      regB q.val = regA q.val) :
    ∀ r y, RegHolds st r y →
      (∀ j (hj : j < writes.length) (r' : U32), writes[j].loc = .Reg r' → r'.val ≠ r) →
      regB r = regA r :=
  BeamcProofs.CertCheck.BarNcKeep.keepW_callClobbersPK (Holds := RegHolds st) (roles := alloc.vec.Vec.deref abi.reg_roles)
    hri hrg hroles (by simp [BeamcProofs.Ssa.deref_val]) hin hcc hloc keep

end BeamcProofs.CertCheck.BarNcKeepRun
