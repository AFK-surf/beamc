import BeamcProofs.Top.CutFollowedProg
import BeamcProofs.Top.F0.BootEntry
import BeamcProofs.Top.F0.ComposeHop
import BeamcProofs.Top.F0.CutSrcChecked

/-!
# The static facts of a CUT build's whole program hold together on the F0 sample (R10, x86-64)

`stats_f0`: from the checker's acceptance of the really compiled sample `stF0` (`CutAccepted.accepted_f0`) there is one
whole program `P` (`CutProg.wprog`, over the sample's linked program `iF0`) with every static premise of `StepsOwed` and
`StubRun` at once: `ProgStat`, `CallersStat`, `Keys`, `BifKeys`, the propagation codes after a raise, and, at each of
its three functions, `MoveStat`, `BifStat`, `StubStat` and `SegStat`. So these premises do not contradict one another, and
the theorems that take them are not vacuous for that reason.

No fact is taken from the compiler's run (`F0-RUN-TRACE`): the linked program is `ComposeWitness.instanceOf_f0`, the
source functions' checks are evaluated (`CutSrcChecked`).

What the sample does not exercise. It has a tail call of the packed resolver and a cold stub for the yield, but no call
between compiled functions, no raise, no direct builtin call and no heap allocation: there `CallersStat.calls`,
`raise`, `BifKeys.key` and `StubStat.roomRegs` hold of no op. It has no `MakeFun`: on a finished image no op is one
(`CutRtOps.rt_absurd`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.F0.CutStats

open BeamcCore.Opt BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace (Call)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink ExtCtx)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CallersRun (CallersStat)
open BeamcProofs.RouteB.Checker.CutUnwind (PropCode)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcStubRun (StubStat)
open BeamcProofs.RouteB.Checker.GuardPreRun (BifKeys)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.HopMachOf (SegStat)
open BeamcProofs.RouteB.Checker.ResolverKey (Keys)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.WitnessStF0 (fnA fnB fnC)
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym (Env EnvTyped sigsOf)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutProg BeamcProofs.Top.CutInst
open BeamcProofs.Top.CutFollowedProg (runData calleeRow calleeRow_ok bifKeys_of keys_of)
open BeamcProofs.Top.F0.ComposeHop (idsF0)
open BeamcProofs.Top.F0.ComposeWitness (iF0 instanceOf_f0 loweredLive loweredLive_eq funcs_len3)
open BeamcProofs.Top.F0.CutSrcChecked
open BeamcProofs.Top.F0.RunData (stF0)

set_option maxRecDepth 100000

variable {World : Type}

/-- The sample's environment: its linked program, and its lowered program under the model's linkage. -/
noncomputable def envF0 (runtime : Runtime World) : CutEnv World := instEnv iF0 runtime loweredLive stF0

/-- The sample's whole program of the checker's data. -/
noncomputable def progF0 (runtime : Runtime World) (D : Nat → CutFnData) (W : Nat → SegCalls) : WProg World :=
  wprog (envF0 runtime) (lowOf stF0) none stF0.mach.functions.val.length D W (runData iF0.prog)

/-! ## The environment -/

theorem linked_f0 (runtime : Runtime World) : LinkedX86 (envF0 runtime) stF0.mach where
  arch := rfl
  funcs := instanceOf_f0.funcs
  frame := instanceOf_f0.frameSize
  mask := instanceOf_f0.savedCsrMask
  roots := instanceOf_f0.stackRoots
  xret := instanceOf_f0.xretNotEntry
  tbl := ⟨_, _, rfl⟩
  flags := fun _ => ⟨rfl, rfl⟩

/-- One atom table from the lowered program to the selected one. -/
theorem atoms_low : stF0.low.atom_table.val = stF0.mach.atom_table.val := by decide

theorem atoms_src : (ExtCtx.ofProgram (lowOf stF0)).names = stF0.mach.atom_table.val := by
  show stF0.optimized.atom_table.val = _
  decide

theorem atomNames_f0 : BeamcProofs.RouteB.E2.TermCmp.AtomNames (ExtCtx.ofProgram (lowOf stF0)).names iF0.prog := by
  rw [atoms_src]
  refine ⟨le_of_eq instanceOf_f0.atomCount.symm, fun k n hk => ?_⟩
  rw [instanceOf_f0.atomName, List.getD_eq_getElem?_getD, hk]
  rfl

theorem atomName_f0 (n : Nat) (s : String) (hs : (alloc.vec.Vec.deref stF0.low.atom_table).val[n]? = some s) :
    iF0.prog.atomName n = s := by
  rw [BeamcProofs.Ssa.deref_val, atoms_low] at hs
  rw [instanceOf_f0.atomName, List.getD_eq_getElem?_getD, hs, Option.getD_some]

/-! ## The source program -/

theorem not_erlang : stF0.mach.atom_table.val[31]? ≠ some "erlang" := by decide

/-- `progStat_of`'s `exports`: the sample exports functions of its own module, `f0`. -/
theorem exports_f0 {runtime : Runtime World} (names : runtime.atomNames = stF0.mach.atom_table.val) :
    ∀ m n a id cf pc, (programLink (lowOf stF0) none).exportId m n a = some id →
      (programLink (lowOf stF0) none).callee id = some (cf, pc) →
      loweredLive.exports m n a = .function pc ∧ runtime.isApply m n a = false := by
  intro m n a id cf pc hx hc
  have hm : m = 31 := by
    rcases BootEntry.f0_exportId_cases hx with h | h | h <;> exact h.1
  obtain ⟨hcf, -, -⟩ := programLink_callee_parts hc
  have hmod : cf.mod_atom.val = m := by
    rw [hm]
    rcases fn_cases hcf with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
  subst hmod
  refine ⟨BeamcProofs.Sim.F0.programExt_exports_callee loweredLive_eq hc hx, ?_⟩
  refine Runtime.isApply_false_of_names names fun h => ?_
  rw [hm] at h
  exact not_erlang h.1

/-! ## The witness -/

section
variable {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {runtime : Runtime World} {D : Nat → CutFnData}
  {W : Nat → SegCalls}

/-- `FnOwes` of each function. `dec`: DECIDE-SOUND (c), of any function (F-A's `justifiesFails_ok`). -/
theorem owes_f0
    (dec : ∀ (S : Nat → Prop) (f : ssa.SsaFunction) (Es : Env), (∀ n, Es.fresh n = none) →
      BeamcProofs.SsaSym.Ext.JustifiesFails Es (BeamcProofs.RouteB.Cut.Word.Ok S f Es))
    (A : ProgData stF0.low stF0.mach certs sigs (envF0 runtime) (lowOf stF0) none D W) (g : Nat)
    (hg : g < stF0.mach.functions.val.length) : FnOwes (envF0 runtime) (lowOf stF0) none g (D g) := by
  have row := row_of A hp_lowOf hg
  exact
    { ver := ver_f0 row
      fits := fits_of_accepts (A.acc g hg)
      ret := by
        show (D g).lf.ssa.ret_types.val = _
        rcases fn_cases row with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> rfl
      link := linkOk_inst instanceOf_f0.modAtom (A.acc g hg)
      lits := litFacts_inst
      stat := fun Es typed lits src => CutStatics.statics_of loweredLive_eq rfl idsF0 row (ver_f0 row)
        (CutStatics.rows_of_accepts (A.acc g hg)) (arms_f0 row) typed lits src (dec _ _ Es src.2) }

/-- **The static facts of a CUT build's whole program**, as `StepsOwed.steps_owed` and `StubRun.runsOwe_of` ask them. -/
structure Stats (P : WProg World) (row : MachEv.AbiRow) (ssigs : BeamcProofs.SsaSym.Sigs)
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop where
  prog : ProgStat P abiReal row ssigs
  callers : CallersStat P
  keys : Keys P unpackMfa exportOf
  bifKeys : BifKeys P
  raise : ∀ g, g < P.nfun → ∀ (ci : Usize) (j : Nat) (c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms),
    (P.W g).C ci j = some c → ∀ n : U32, c.op = .CallRt .Raise n →
      ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat) (l : U32), pcs.length ∈ P.ulens ∧
        P.prog.funcs[g]? = some ops ∧ PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (c.pos.val + 1) ∧
        ops[c.pos.val + 1]? = some (.Jmp l)
  move : ∀ g, g < P.nfun → MoveStat P g
  bifs : ∀ g, g < P.nfun → BifStat P g
  stub : ∀ g, g < P.nfun → StubStat P g
  seg : ∀ g, g < P.nfun → SegStat P g

/-- **They hold together** on the accepted sample, whatever data the checker's acceptance gives. -/
theorem stats_of_data {k : Usize}
    (h : certcheck_mach.path_check.check_program_cut stF0.low .LinuxX86_64 stF0.mach certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (dec : ∀ (S : Nat → Prop) (f : ssa.SsaFunction) (Es : Env), (∀ n, Es.fresh n = none) →
      BeamcProofs.SsaSym.Ext.JustifiesFails Es (BeamcProofs.RouteB.Cut.Word.Ok S f Es))
    (names : runtime.atomNames = stF0.mach.atom_table.val)
    (A : ProgData stF0.low stF0.mach certs sigs (envF0 runtime) (lowOf stF0) none D W) :
    Stats (progF0 runtime D W) calleeRow (sigsOf (lowOf stF0)) iF0.exportOf := by
  have L := linked_f0 runtime
  have st := progStruct_of_cut h
  have U := CutCallers.ulensOf_ok iF0.prog
  exact
    { prog := progStat_of (rd := runData iF0.prog) h L A hp_lowOf idsF0 wf_f0 (owes_f0 dec A)
        (exports_f0 names) calleeRow_ok
      callers := CutCallers.callersStat_of (rd := runData iF0.prog) h L A U
      keys := keys_of (rd := runData iF0.prog) L A (packedSem_inst iF0 runtime loweredLive stF0)
        unpackMfa_fields atomName_f0
      bifKeys := bifKeys_of (rd := runData iF0.prog) L A
        (instanceOf_f0.bifOfKey.trans (congrArg directBifKeyOf atoms_low.symm))
      raise := fun g hg ci j c hC n hop => CutCallers.raiseCode_of (rd := runData iF0.prog) h L A U hg hC hop
      move := fun g hg => MoveStatOf.moveStat_of (rd := runData iF0.prog) L A hg
      bifs := fun g hg => MoveStatOf.bifStat_of (rd := runData iF0.prog) A hg atomNames_f0
      stub := fun g hg => StubStatOf.stubStat_of (rd := runData iF0.prog) st L A hg
      seg := fun g hg => SegStatOf.segStat_of st L A hg }

end

/-- **R10 of the CUT build's static facts**: an accepted sample has a whole program with all of them. -/
theorem stats_f0 {certs : Slice certfmt.Cert} {k : Usize}
    (h : certcheck_mach.path_check.check_program_cut stF0.low .LinuxX86_64 stF0.mach certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (dec : ∀ (S : Nat → Prop) (f : ssa.SsaFunction) (Es : Env), (∀ n, Es.fresh n = none) →
      BeamcProofs.SsaSym.Ext.JustifiesFails Es (BeamcProofs.RouteB.Cut.Word.Ok S f Es)) :
    ∃ (P : WProg Unit) (exportOf : Nat → Nat → Nat → Option (BitVec 64)),
      P.prog.funcs = stF0.mach.functions.val.map (·.ops.val) ∧ P.nfun = 3 ∧
        Stats P calleeRow (sigsOf (lowOf stF0)) exportOf := by
  have names : ThunkReturnLive.runtimeLive.atomNames = stF0.mach.atom_table.val := ComposeWitness.atoms_eq
  obtain ⟨sigs, D, W, -, A⟩ := exists_data h (linked_f0 ThunkReturnLive.runtimeLive) (lowOf stF0) none
    (by rw [funcs_len3]; decide)
  exact ⟨progF0 ThunkReturnLive.runtimeLive D W, _, instanceOf_f0.funcs, funcs_len3,
    stats_of_data h dec names A⟩

end BeamcProofs.Top.F0.CutStats
