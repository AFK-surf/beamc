import BeamcProofs.RouteB.Checker.FollowStubCut
import BeamcProofs.RouteB.Checker.StubRun
import BeamcProofs.RouteB.E2.BifKey
import BeamcProofs.Top.ApplyLinkOf
import BeamcProofs.Top.AtomNamesOf
import BeamcProofs.Top.BifLinkOf
import BeamcProofs.Top.CutCallers
import BeamcProofs.Top.CutGuardX86
import BeamcProofs.Top.CutHeapAhead
import BeamcProofs.Top.CutMakeFun
import BeamcProofs.Top.CutRetTypes
import BeamcProofs.Top.CutRtOps
import BeamcProofs.Top.CutStatics
import BeamcProofs.Top.CutWholeBootOf
import BeamcProofs.Top.FunctionIds
import BeamcProofs.Top.GuardRunsCutX86
import BeamcProofs.Top.KeysOf
import BeamcProofs.Top.LitKindsCut
import BeamcProofs.Top.LitTables
import BeamcProofs.Top.MoveStatOf
import BeamcProofs.Top.PrimOfImage
import BeamcProofs.Top.SegStatOf
import BeamcProofs.Top.StubStatOf

/-!
# The followed whole program of a CUT build (CUT-HEAP-BUMP, CUT-SELHOP; LV)

`followedProg_of`: at every finished encoding of a certified CUT run on x86-64 there is a whole program `P` with
`CutHeapAhead.FollowedProg`, which is `CutHeapAhead.heapAheadX86_of_followed`'s premise `followed`. `P` is
`CutProg.wprog` of the data the accepted `check_program_cut` gives (`CutProg.exists_data`). It gives with it
what the guard takes of the same runs (`CutGuardX86.WalkAt`, CUT-P-GUARD): the walk's facts and the landing value.

At a finished encoding the only `CallRt` entries a `.rtcall` step calls, beside the collection points, are `MakeFun`,
`Send`, `ApplyMfa` and `Prim` (`RtOps.rt_owed`; `CutRtOps`). What the image says of a `MakeFun` call (`MakeFunOk`,
`MakeFunLinked`) is `CutMakeFun`'s, from the run's end (`hfin`, `linked`), the driver and the loaded lambda table. What it
says of a `Prim` call (`PrimOk`) is `CutPrim.primOk_wprog`'s, from the encoding (PRIM-OF-IMAGE,
`PrimOfImage.primsLinked_inst`), and of an `ApplyMfa` call (`ApplyOk`) `ApplyLinkOf`'s.

Proved here from the run: the static facts of every function (`ProgStat`, `MoveStat`, `StubStat`, `BifStat`, `SegStat`,
`CallersStat`), the resolver's and the builtins' keys (`KeysOf.keys_of`, P4; `bifKeys_of`), the propagation codes, and
what every run from a boot state owes (`StubRun.runsOwe_of`, `StepsOwed.steps_owed`).

Premises of the runtime and the loader (fields of `NativeModel.LoadsImage`): `loads`, `bifTable`, `interned`,
`arrivals`, `lambdas`. `litSees` and `litPtr` are the run's own literal facts (`litSeesOfRun_of_cut`,
`litPtrOfRun_of_cut`). R-RT-FETCH-APART (TCB-ORACLE), a law of the runtime stated at a process's pid, is not asked
of every process a boot state can have: `followedProg_of`'s `FollowedProg` is of the processes it holds at (`Pr`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutFollowedProg

open BeamcCore.Opt BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutChecked
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace (Call)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt programLink ExtCtx)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.CalleeRun (CalleeRow)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeBoot (BootX)
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.CutWholeRuns (edgeW)
open BeamcProofs.RouteB.Checker.FollowRun (Boot selfProg selfRun)
open BeamcProofs.RouteB.Checker.FollowStub (RunsOwe SoFar)
open BeamcProofs.RouteB.Checker.FollowStubCut (RunsOweCut runsOweCut_of)
open BeamcProofs.RouteB.Checker.GuardPreRun (BifKeys)
open BeamcProofs.RouteB.Checker.MakeFunPreRun (MakeFunLinked)
open BeamcProofs.RouteB.Checker.ResolverKey (Keys)
open BeamcProofs.RouteB.Checker.RtOutApplyMfa (ApplyOk)
open BeamcProofs.RouteB.Checker.RtOutMakeFun (MakeFunOk)
open BeamcProofs.RouteB.Checker.RtOutPrim (PrimOk)
open BeamcProofs.RouteB.Checker.RtOutRun (BifLink BifSync)
open BeamcProofs.RouteB.Checker.StackRun (StackR)
open BeamcProofs.RouteB.Checker.StepsOwedCut (steps_owed_cut)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (BifFirstExactN otpBifTableN_of_exact)
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym (Sigs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutProg BeamcProofs.Top.CutInst
open BeamcProofs.Top.CutGuardX86 (WalkAt)
open BeamcProofs.Top.CutHeapAhead (FollowedProg)

variable {World : Type}

/-! ## The parts of the program that are the run's -/

/-- The run data of the program: every propagation code's length, and no prophecy (a followed run has its own,
`FollowRun.selfProg`). -/
noncomputable def runData (prog : MachEv.Prog) : RunData where
  ulens := CutCallers.ulensOf prog
  cm := fun _ _ _ _ _ _ _ => none
  ma := fun _ _ _ _ _ => .none
  pw := fun _ _ _ _ _ _ => none

/-- The summary row of a compiled callee. -/
def calleeRow : MachEv.AbiRow where
  regsKept := []
  collects := true
  ctxWrites := fun _ => true
  writtenSlots := fun _ => []
  liveX := fun _ => 0
  mayExit := true
  mayExhaust := true
  resumes := .next
  sem := .yield

theorem calleeRow_ok : CalleeRow calleeRow := ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-! ## The keys -/

section Keys

variable {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World} {p : ssa.SsaProgram}
  {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData} {W : Nat → SegCalls}
  {rd : RunData}

theorem bif_ok : ∃ f, mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f ∧ f.val = 2 ^ 32 - 5 := by
  have h : ∃ f, mach_verify.segprod.THUNK_CALL_BIF_DIRECT = ok f := by
    unfold mach_verify.segprod.THUNK_CALL_BIF_DIRECT
    exact ⟨_, rfl⟩
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf, (CutCallNt.thunk_bifDirect hf).1⟩

/-- Every reserved thunk is one of the last five ids. -/
theorem reserved_high {n : Nat} {k : ThunkKind} (h : reservedThunk n = some k) : 2 ^ 32 - 5 ≤ n := by
  by_contra hlt
  unfold reservedThunk at h
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h
  cases h

/-- Only `CallBifDirect`'s id is its thunk's. -/
theorem reserved_bif_uniq {n : Nat} (h : reservedThunk n = some .bifDirect) : n = 2 ^ 32 - 5 := by
  by_contra hne
  unfold reservedThunk at h
  rw [if_neg hne] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h <;> cases h

/-- **`BifKeys` of an accepted program** (BIF-KEY); `keyed`: the machine's key table is at the lowered
program's atoms; `names`: these are the machine's atom names. -/
theorem bifKeys_of (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    (keyed : E.prog.bifOfKey = directBifKeyOf low.atom_table.val)
    (names : ∀ (i : Nat) (s : String), low.atom_table.val[i]? = some s → E.prog.atomName i = s) :
    BifKeys (wprog E p t mach'.functions.val.length D W rd) where
  uniq f h := by
    have h' := (CutPropCode.thunkOf_eq rd L f.val).symm.trans h
    obtain ⟨f', hf', e⟩ := bif_ok
    rw [hf', UScalar.eq_of_val_eq (e.trans (reserved_bif_uniq h').symm)]
  direct f h := (CutPropCode.thunkOf_eq rd L f.val).trans (CutCallNt.thunk_bifDirect h).2
  native f k h := by
    have := reserved_high ((CutPropCode.thunkOf_eq rd L f.val).symm.trans h)
    omega
  key g hg := by
    intro p0 ar ar' pos d o h a1 k m f n ha hk hd
    obtain ⟨a1', k', ha', hk', small⟩ := BeamcProofs.RouteB.E2.call_bif_direct_key h
    obtain rfl : a1' = a1 := Option.some.inj (ha'.symm.trans ha)
    obtain rfl : k' = k := Option.some.inj (Result.ok_injective (hk'.symm.trans hk))
    have e := BeamcProofs.RouteB.E2.direct_bif_fun_ok hd
    have ek : (UScalar.cast .U32 k' : U32).val = k'.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    have ea : (W g).atoms.val = low.atom_table.val := by rw [A.atoms g hg, BeamcProofs.Ssa.deref_val]
    rw [ek] at e
    show E.prog.bifOfKey k'.val = _
    rw [keyed, ← ea]
    exact e
  atoms g hg i s h := by
    have h : (W g).atoms.val[i]? = some s := h
    rw [A.atoms g hg, BeamcProofs.Ssa.deref_val] at h
    exact names i s h

end Keys

/-! ## What every run from the boot owes -/

section Owes

variable {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice certfmt.Cert} {k : Usize} {sigs : Slice (U32 × U32)} {E : CutEnv World} {p : ssa.SsaProgram}
  {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData} {W : Nat → SegCalls}
  {rd : RunData} {row : MachEv.AbiRow} {ssigs : Sigs} {cert : MachRel.Cert} {names : List String}

/-- **`RunsOweCut`** of an accepted program over any environment with the x86-64 instance's code, at the
processes where R-RT-FETCH-APART and explicit `Runtime.Sync` (with explicit `drainPrefix`) hold. -/
theorem owes_of_cut
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W) (U : CutCallers.UlensOk E.prog rd.ulens)
    (S : ∀ cm ma pw, ProgStat (withProph (wprog E p t mach'.functions.val.length D W rd) cm ma pw) abiReal row ssigs)
    (cmp : BeamcProofs.RouteB.E2.TermCmp.AtomNames E.names.names E.prog)
    (BK : BifKeys (wprog E p t mach'.functions.val.length D W rd))
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (K : Keys (wprog E p t mach'.functions.val.length D W rd) unpack exportOf)
    (BL : ∀ pid, E.runtime.F0FetchApart pid names →
      BifLink (wprog E p t mach'.functions.val.length D W rd) names pid)
    (BSync : ∀ pid, E.runtime.Sync pid (fun m f a => F0Commutes (names.getD m "") (names.getD f "") a) drainPrefix →
      BifSync (wprog E p t mach'.functions.val.length D W rd) names pid drainPrefix)
    (MF : MakeFunOk (wprog E p t mach'.functions.val.length D W rd) abiReal)
    (AL : ApplyOk (wprog E p t mach'.functions.val.length D W rd) exportOf)
    (PO : PrimOk (wprog E p t mach'.functions.val.length D W rd))
    (rt : ∀ g pc s sp, E.prog.opAt g pc = some (.CallRt s sp) →
      s = .Yield ∨ s = .GcAlloc ∨ s = .Raise ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun ∨
        s = .ApplyMfa ∨ s = .Prim ∨ s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul ∨ s = .Send ∨ s = .ApplyFun)
    (rf : ∀ g, g < mach'.functions.val.length →
      BeamcProofs.SsaSym.Ext.RawFlow (D g).lf.ssa) :
    ∀ s0 σ0, Boot (wprog E p t mach'.functions.val.length D W rd) abiReal cert s0 σ0 →
      E.runtime.F0FetchApart σ0.process.pid names →
      E.runtime.Sync σ0.process.pid (fun m f a => F0Commutes (names.getD m "") (names.getD f "") a) drainPrefix →
      RunsOweCut (wprog E p t mach'.functions.val.length D W rd) abiReal drainPrefix row σ0 s0 := by
  intro s0 σ0 b apart sync
  have st := progStruct_of_cut h
  obtain ⟨unpack', exportOf', htbl⟩ := L.tbl
  obtain ⟨dep, fl, cs⟩ := CodeStaticCut.codeStatic_of_cut (World := World) (unpack := unpack') (exportOf := exportOf') h
    L.funcs L.frame L.mask L.roots L.xret L.flags
  rw [← htbl] at cs
  have frame : ∀ g, g < mach'.functions.val.length → E.prog.frameSize g = (W g).mf.frame_size.val := fun g hg =>
    (StubStatOf.mfIn_of L A hg).frame
  have regs : ∀ g, g < mach'.functions.val.length → StubStays.RegsAre E.arch (W g).p0 := fun g hg => by
    rw [L.arch]
    exact StubStays.regsAre_x86 (StubStatOf.regs_of A hg)
  refine runsOweCut_of rfl b (S rd.cm rd.ma rd.pw) (fun g hg => MoveStatOf.moveStat_of L A hg) cs L.arch frame regs
    (fun g hg => CutFnStat.named_ne_none (A.acc g hg) E p t) (fun τ so => ?_) K rf
  exact steps_owed_cut (Reads.ofState s0.m) S b (fun g hg => MoveStatOf.moveStat_of L A hg)
    (fun g hg => StubStatOf.stubStat_of st L A hg) (fun g hg => MoveStatOf.bifStat_of A hg cmp)
    (fun g hg => SegStatOf.segStat_of st L A hg) cs L.arch frame
    (fun g hg ci m cl hC n hop => CutCallers.raiseCode_of h L A U hg hC hop) so
    (CutCallers.callersStat_of h L A U) (BL _ apart) (BSync _ sync) (BifLinkOf.sendCode_of h L A U) BK K AL MF PO
    (fun g hg => CutPropCode.codeFacts_of st L A hg) regs U rt

/-- **What the guard takes of a CUT run from a boot state** (`CutGuardX86.WalkAt`, CUT-P-GUARD): the walk's facts at the
running states, for every depth table with `CodeStatic`, and the landing value at every state. GUARD-PRE's runtime
entries: `RtOps.rtPre_of`. -/
theorem walk_of_cut {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (L : LinkedX86 E mach') (A : ProgData low mach' certs sigs E p t D W)
    (S : ∀ cm ma pw, ProgStat (withProph (wprog E p t mach'.functions.val.length D W rd) cm ma pw) abiReal row ssigs)
    (ulens : ∀ L ∈ rd.ulens, 0 < L) (hne : ∃ L, L ∈ rd.ulens)
    (hX : BootX (wprog E p t mach'.functions.val.length D W rd) abiReal cert)
    (hcert : ∀ g fc, cert.funcs g = some fc → g < mach'.functions.val.length)
    (BK : BifKeys (wprog E p t mach'.functions.val.length D W rd))
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (K : Keys (wprog E p t mach'.functions.val.length D W rd) unpack exportOf)
    (MF : MakeFunOk (wprog E p t mach'.functions.val.length D W rd) abiReal)
    (ML : MakeFunLinked (wprog E p t mach'.functions.val.length D W rd))
    (PO : PrimOk (wprog E p t mach'.functions.val.length D W rd))
    (rt : ∀ g pc s sp, E.prog.opAt g pc = some (.CallRt s sp) →
      s = .Yield ∨ s = .GcAlloc ∨ s = .Raise ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun ∨
        s = .ApplyMfa ∨ s = .Prim ∨ s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul ∨ s = .Send ∨ s = .ApplyFun)
    {s0 : MachEv.State World} {σ0 : FullMachine.State World}
    (b : Boot (wprog E p t mach'.functions.val.length D W rd) abiReal cert s0 σ0)
    (O : RunsOweCut (wprog E p t mach'.functions.val.length D W rd) abiReal drainPrefix row σ0 s0)
    (safeCut : ∀ τ : BeamcProofs.Top.Traj (edgeW (wprog E p t mach'.functions.val.length D W rd) abiReal) s0,
      BeamcProofs.RouteB.Checker.CutWholeSync.SafeFromWCut (selfProg τ) abiReal (selfRun τ) drainPrefix σ0) :
    (∀ dep fl, RunGuard.CodeStatic E.prog E.tbl dep fl →
      ∀ t, ReachFromM MachEv.Arch.x86 abiReal E.prog E.tbl E.runtime s0 t → t.outcome = .running →
        RunGuard.WalkFacts E.prog E.tbl dep t) ∧
    ∀ t, ReachFromM MachEv.Arch.x86 abiReal E.prog E.tbl E.runtime s0 t →
      MachEv.LandingVal MachEv.Arch.x86 abiReal E.prog t := by
  let P := wprog E p t mach'.functions.val.length D W rd
  have S0 : ProgStat P abiReal row ssigs := S rd.cm rd.ma rd.pw
  have x86 : P.arch = MachEv.Arch.x86 := L.arch
  have path : ∀ {k tr u}, RelSeg (MachEvStep MachEv.Arch.x86 abiReal E.prog E.tbl E.runtime) s0 k tr u →
      RelSeg (edgeW P abiReal) s0 k tr u := by
    intro k tr u h
    rw [← L.arch] at h
    exact h
  have pre := GuardPreRun.guardPre_of b S0 x86 K BK (RtOps.rtPre_of b S0 x86 MF ML PO rt)
  refine ⟨fun dep fl cs u hu run => ?_, fun u hu => ?_⟩
  · obtain ⟨k, tr, h⟩ := hu
    obtain ⟨τ, hl, rfl, -⟩ := exists_traj (path h)
    have hin : InLen τ.len k := fun n e => by rw [hl] at e; cases e; exact Nat.le_refl _
    have so : SoFar σ0 τ := FollowStubCut.soFar_all_cut (Reads.ofState s0.m) S ulens hne hX hcert b O safeCut τ
    have H := FollowStubCut.followedTo_of_cut_all (Reads.ofState s0.m) S ulens hne hX hcert b O safeCut τ hin run
    have runs : ∀ j, j ≤ k → (τ.st j).outcome = .running := by
      intro j hj
      rcases Nat.lt_or_ge j k with hlt | hge
      · exact WalkPos.running_of_step (τ := τ) (hin.le hlt)
      · obtain rfl : j = k := by omega
        exact run
    have G := fun g hg => MoveStatOf.moveStat_of L A hg
    have frame := fun g hg => (StubStatOf.mfIn_of L A hg).frame
    have stub := StubRun.stubStore_of S0 x86
    have R : StoreRun.RunHere P dep (τ.st k) :=
      StoreRun.runHere b S0 G cs x86 frame stub hin runs so H k (Nat.le_refl k)
    exact ⟨fun _ _ => StoreRun.store_run b S0 G cs x86 frame stub hin (Nat.le_refl k) runs so H R,
      pre τ k hin run so H⟩
  · obtain ⟨k, tr, h⟩ := hu
    obtain ⟨τ, hl, rfl, -⟩ := exists_traj (path h)
    have hin : InLen τ.len k := fun n e => by rw [hl] at e; cases e; exact Nat.le_refl _
    have F := FollowStubCut.follow_all_cut (Reads.ofState s0.m) S ulens hne hX hcert b O safeCut τ
    have hF := FollowStubCut.followedAt_all_cut (Reads.ofState s0.m) S ulens hne hX hcert b O safeCut τ
    have l : MachEv.LandingVal P.arch abiReal P.prog (τ.st k) := by
      intro w hw hp
      have hb : F.B k := by
        rw [hF.bounds]
        exact GuardLanding.b_returned (FollowCut.b_zero_cut hF) hin hw
      obtain ⟨_, _, σ, _, _, -, ⟨x, hx, -, -⟩, -⟩ := F.boundaries.settled k hb hin
      have hbase := FollowCut.relI_cut_to_base hx
      by_cases hxe : x = .exit
      · subst hxe
        have hx' : WExit (withProph P F.cm F.ma F.pw) abiReal
            (CutWholeRuns.runOn P abiReal τ F.cm F.ma F.pw F.B F.Cut F.E F.U) σ (k, 0) := hbase
        exact hx'.2.1 w hw hp
      · have hr : (τ.st k).outcome = .running :=
          (CutWhole.related_running (P := withProph P F.cm F.ma F.pw)
            (R := CutWholeRuns.runOn P abiReal τ F.cm F.ma F.pw F.B F.Cut F.E F.U)
            (fun ks σs σt h => (show StackR (selfProg τ) abiReal (selfRun τ) row ks σs σt from h).1)
            (fun _ _ _ _ h => by rw [S0.unw] at h; exact StackRun.unwW_running h) x σ (k, 0) hbase hxe).1
        rw [hw] at hr
        cases hr
    rw [L.arch] at l
    exact l

end Owes

/-! ## `FollowedProg` -/

/-- **The followed whole program of a CUT build** on x86-64, at every finished encoding, and what the guard takes of its
runs from a boot state: the premises `followed` of `CutHeapAhead.heapAheadX86_of_followed` and of
`CutWalkX86.walkX86_of_followed`. -/
theorem followedProg_of_cut {mode : U64} [CertMode mode] {raw : List (Slice Std.U8)} {wit : witness.ProgramWitness}
    {extra : Slice ssa.FuncId} {st : Stages} (cs : CompileSpec mode raw .LinuxX86_64 wit extra st)
    (cut : cutSwitch mode = true) {obj : Image} {bootRet : BitVec 64} {literals : ConstArea}
    {addrOf : String → Option (BitVec 64)} {final out : BeamcCore.Verify.encode.CompiledProgram}
    {w : BeamcCore.Verify.encode.EncodeWitness} {sites steps rets}
    (enc : EncodedRunX86 World obj st bootRet literals addrOf final out w sites steps rets)
    {link : BeamcProofs.Frontend.Linkage} {lowered : FullSsa.Program}
    (built : programExt (lowOf st) (linkExternal link) (some st.funIndex) = some lowered)
    (pos : 0 < st.mach.functions.val.length) {runtime : Runtime World}
    {drainPrefix : World → EntityId → List (Bool × FullVal) → World → Prop}
    (loads : link.names = obj.atoms)
    (bifTable : BifFirstExactN link link.names) (interned : RuntimeAtomsAgree link.names runtime)
    (arrivals : runtime.ArrivalsOk (MachEv.linkF0Adm link.names))
    (litSees : LitSeesOfRun st addrOf literals) (litPtr : LitPtrOfRun st addrOf)
    {Ends : Type} {ends : BeamcCore.Orch.PipelineEnds Ends} {eR e1 : Ends}
    {out0 : BeamcCore.Verify.encode.CompiledProgram}
    (hfin : BeamcCore.Orch.finish_checked ends eR st.mach .LinuxX86_64 true = ok (.Ok out0, e1))
    (linked : LinkedRowsChecked st.beam st.mach out0) (driver : DriverAgrees obj (Image.ofProgram out0))
    (lambdas : literals.lambda = obj.lambdaCode) :
    ∃ P row sigs, FollowedProg (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
      addrOf) runtime lowered (certCut st.low (lowOf st)) drainPrefix
      (fun process => runtime.F0FetchApart process.pid link.names ∧
        runtime.Sync process.pid (fun m f a => F0Commutes (link.names.getD m "") (link.names.getD f "") a) drainPrefix)
      P row sigs ∧
      ∀ s0 σ0, Boot P abiReal (certCut st.low (lowOf st)) s0 σ0 →
        runtime.F0FetchApart σ0.process.pid link.names →
        runtime.Sync σ0.process.pid (fun m f a => F0Commutes (link.names.getD m "") (link.names.getD f "") a) drainPrefix →
        (∀ τ : BeamcProofs.Top.Traj (edgeW P abiReal) s0,
          BeamcProofs.RouteB.Checker.CutWholeSync.SafeFromWCut (selfProg τ) abiReal (selfRun τ) drainPrefix σ0) →
        WalkAt (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf) runtime
          s0 := by
  have cert : certified mode = true := CertMode.certified
  obtain ⟨fi, h⟩ := CutGuardX86.check_of_compileSpec cs cert cut
  have L := linkedX86_inst enc runtime lowered
  have rt := CutRtOps.rt_op_of_linked L enc.target enc.layout
  obtain ⟨sigs, D, W, src, A⟩ := exists_data h L (lowOf st) (some st.funIndex) pos rt
  -- the instance's names and keys are the lowered program's
  have inst := instX86_vals (st := st) (img := Image.ofProgram final) (out := out) (w := w) (addrs := steps)
    (bootRet := bootRet) (literals := literals) (bifOfKey := directBifKey obj) (dataAddr := addrOf)
    (by funext k; unfold directBifKey; rw [atomsOf_layout enc.layout enc.agrees enc.atoms rfl])
  have eqs := atomsEq_of_compileSpec cs cert
  have lowNames : (alloc.vec.Vec.deref (lowOf st).atom_table).val = link.names := by
    have e0 : (alloc.vec.Vec.deref (lowOf st).atom_table).val = st.optimized.atom_table.val := by
      simp [alloc.vec.Vec.deref, lowOf, loweredProgram]
    rw [e0, atomsOf_layout enc.layout enc.agrees enc.atoms loads]
    exact (eqs.1.trans eqs.2.1).symm
  have cmp : BeamcProofs.RouteB.E2.TermCmp.AtomNames (ExtCtx.ofProgram (lowOf st)).names
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog := by
    have e : (ExtCtx.ofProgram (lowOf st)).names = st.mach.atom_table.val := by
      rw [eqs.1, eqs.2.1]
      rfl
    rw [e]
    refine ⟨Nat.le_refl _, fun k n hk => ?_⟩
    rw [inst.atomName, List.getD_eq_getElem?_getD, hk]
    rfl
  -- the static facts
  have ids : Opt.FullPassSound.Gvn.FunctionIds (lowOf st) := cs.functionIds
  have ver := fun g (hg : g < st.mach.functions.val.length) => ver_of_accepts cs cert (A.acc g hg)
  have fits := fun g (hg : g < st.mach.functions.val.length) => fits_of_accepts (A.acc g hg)
  have ret := fun g (hg : g < st.mach.functions.val.length) =>
    CutRetTypes.wprog_ret (rd := runData (instX86 st (Image.ofProgram final) out w steps bootRet literals
      (directBifKey obj) addrOf).prog) cs cert CertMode.lowerRt A (n := st.mach.functions.val.length) hg
  have owes : ∀ g, g < st.mach.functions.val.length → FnOwes (instEnv (instX86 st (Image.ofProgram final) out w steps
      bootRet literals (directBifKey obj) addrOf) runtime lowered st addrOf) (lowOf st) (some st.funIndex) g (D g) :=
    fun g hg =>
      { ver := ver g hg
        raw := CutStatics.rawFlow_of_accepts (A.acc g hg) (ver g hg)
        fits := fits g hg
        ret := ret g hg
        link := linkOk_inst (fun _ => rfl) (fun g _ _ ha => litAddr_syms ha g) (A.acc g hg)
        lits := litFacts_inst rfl litSees litPtr
          (fun _ hn => litTotal_of_cut cert cs h (LitTables.lower_literals cs.lowered) (some st.funIndex) hn)
          (by
            have e : (ExtCtx.ofProgram (lowOf st)).names = st.core.atom_table.val := by
              have e0 : (alloc.vec.Vec.deref (lowOf st).atom_table).val = st.optimized.atom_table.val := by
                simp [alloc.vec.Vec.deref, lowOf, loweredProgram]
              exact (show (ExtCtx.ofProgram (lowOf st)).names = (alloc.vec.Vec.deref (lowOf st).atom_table).val by
                simp [ExtCtx.ofProgram, alloc.vec.Vec.deref]).trans (e0.trans eqs.2.2)
            rw [e]
            obtain ⟨plan, prepared, -, -, atomTable, -⟩ :=
              BeamcProofs.Sim.BeamToSsa.LiftProgram.lift_program_tables cs.lifted
            rw [atomTable]
            exact (LiftErlangAtom.prepared_erlang prepared).1)
          (A.acc g hg) ((LitTables.lower_literals cs.lowered).trans (by simp [lowOf, loweredProgram]))
        takes := takes_inst (litKinds_of_cut h (LitTables.lower_literals cs.lowered)) litSees (A.acc g hg)
        stat := fun Es typed lits src => CutStatics.statics_of built rfl ids (row_of A hp_lowOf hg) (ver g hg)
          (CutStatics.rows_of_accepts (A.acc g hg))
          (CutStatics.rawFlow_of_accepts (A.acc g hg) (ver g hg)) typed lits src }
  have exports := exports_lowOf cs built ((RuntimeAtomsAgree.names interned).trans lowNames.symm)
  have stat := fun cm ma pw => progStat_of (rd := ⟨CutCallers.ulensOf (instX86 st (Image.ofProgram final) out w steps
    bootRet literals (directBifKey obj) addrOf).prog, cm, ma, pw⟩) h L A hp_lowOf ids (wfTyped_lowOf cs cert) owes
    exports calleeRow_ok
  have U := CutCallers.ulensOf_ok (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
    addrOf).prog
  have names := fun (i : Nat) (s : String) (hs : st.low.atom_table.val[i]? = some s) =>
    atomName_inst cs cert inst.atomName (by rw [BeamcProofs.Ssa.deref_val]; exact hs)
  have BK := bifKeys_of (rd := runData (instX86 st (Image.ofProgram final) out w steps bootRet literals
    (directBifKey obj) addrOf).prog) L A (inst.bifOfKey.trans (congrArg directBifKeyOf eqs.1)) names
  have K := KeysOf.keys_of (rd := runData (instX86 st (Image.ofProgram final) out w steps bootRet literals
    (directBifKey obj) addrOf).prog)
    (exportOf := (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).exportOf)
    A rfl names (CutGuardX86.xentries_inst cs cert cut enc)
    (CutGuardX86.xentry_of_funcAt cs cert cut)
  -- the `MakeFun` calls: an x-entry's symbol is its address in the run's own output
  have syms : ∀ g, g < st.mach.functions.val.length → ∀ (cg : Std.U32) (cf : BeamcCore.Verify.encode.CompiledFunc),
      out0.funcs.val[cg.val]? = some cf →
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog.consts g).syms
          (.XEntry cg) = BitVec.ofNat 64 cf.xentry.val := by
    intro g _ cg cf hcf
    obtain ⟨-, -, -, -, -, -, -, hfu, -⟩ := driver
    have hfunc : (obj.funcs[cg.val]?).map (·.1) = some cf.xentry.val := by
      rw [hfu]
      simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, hcf]
    exact (x86FuncAt_some (enc.progOf.funcAt _ _ hfunc)).2.symm
  have MF := CutMakeFun.makeFunOk_wprog (rd := runData (instX86 st (Image.ofProgram final) out w steps bootRet literals
    (directBifKey obj) addrOf).prog) (mabi := abiReal) cs hfin linked driver L.arch enc.progOf lambdas syms src A
  have ML := CutMakeFun.makeFunLinked_wprog (rd := runData (instX86 st (Image.ofProgram final) out w steps bootRet
    literals (directBifKey obj) addrOf).prog) cs hfin linked driver L.arch enc.progOf lambdas syms src A
  -- a dynamic apply's names and code
  have AL := ApplyLinkOf.applyLink_inst (rd := runData (instX86 st (Image.ofProgram final) out w steps bootRet literals
    (directBifKey obj) addrOf).prog) cs enc hfin linked driver lambdas built loads bifTable interned h A U
  have PO := CutPrim.primOk_wprog (rd := runData (instX86 st (Image.ofProgram final) out w steps bootRet literals
    (directBifKey obj) addrOf).prog) (progStruct_of_cut h) L A U (PrimOfImage.primsLinked_inst enc)
  have rt10 := rt
  have F : FollowedProg (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf)
      runtime lowered (certCut st.low (lowOf st)) drainPrefix
      (fun process => runtime.F0FetchApart process.pid link.names ∧
        runtime.Sync process.pid (fun m f a => F0Commutes (link.names.getD m "") (link.names.getD f "") a) drainPrefix)
      (wprog (instEnv (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf)
          runtime lowered st addrOf) (lowOf st) (some st.funIndex) st.mach.functions.val.length D W
        (runData (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog))
      calleeRow (BeamcProofs.SsaSym.sigsOf (lowOf st)) :=
    { arch := rfl
      prog := rfl
      tbl := rfl
      runtime := rfl
      code := rfl
      stat := stat
      ulens := CutCallers.ulensOf_pos _
      ulensNe := CutCallers.ulensOf_ne _
      bootX := CutWholeBootOf.bootX_cutCtxOf (wprog _ (lowOf st) (some st.funIndex) st.mach.functions.val.length D W
        (runData (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog))
        _ (lowOf st) (some st.funIndex) (fun _ _ => rfl) A.acc L.arch rfl rfl rfl rfl ver fits
        (fun g hg => CutStatics.rawFlow_of_accepts (A.acc g hg) (ver g hg))
      funcs := fun g fc hfc => by
        have hlt := CutWholeBootOf.certCut_lt hfc
        rw [(CutHeader.cut_header_of_cut h rfl).2.1] at hlt
        exact hlt
      owes := fun s0 σ0 b ⟨apart, sync⟩ =>
        owes_of_cut h L A U stat cmp BK K
          (fun pid apart =>
            BifLinkOf.bifLink_inst cs cert enc built loads (otpBifTableN_of_exact bifTable) interned
              apart h A U)
          (fun pid sync => BifLinkOf.bifSync_inst enc loads sync)
          MF (fun _ _ _ _ => AL) PO rt10
          (fun g hg => CutStatics.rawFlow_of_accepts (A.acc g hg) (ver g hg))
          s0 σ0 b apart sync }
  exact ⟨_, _, _, F, fun s0 σ0 b apart sync safeCut =>
    walk_of_cut (rd := runData (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
      addrOf).prog) L A stat F.ulens F.ulensNe F.bootX F.funcs BK K MF ML PO rt10 b
      (F.owes s0 σ0 b ⟨apart, sync⟩) safeCut⟩

end BeamcProofs.Top.CutFollowedProg
