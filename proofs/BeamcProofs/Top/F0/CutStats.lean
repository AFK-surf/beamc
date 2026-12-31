import BeamcProofs.Top.CutFollowedProg
import BeamcProofs.Top.F0.BootEntry
import BeamcProofs.Top.F0.ComposeHop
import BeamcProofs.Top.F0.CutSrcChecked
import BeamcProofs.Top.KeysOf

/-!
# The static facts of a CUT build's whole program hold together on the F0 sample (R10, x86-64)

`stats_f0`: from the checker's acceptance of the really compiled sample `stF0` (`CutAccepted.accepted_f0`) there is one
whole program `P` (`CutProg.wprog`, over the sample's linked program `iF0`) with, at once (`Stats`), every premise that
`StepsOwed.steps_owed`, `StubRun.runsOwe_of` and `CutFollowedProg.owes_of` take of the program and its runtime. So these
premises do not contradict one another, and the theorems that take them are not vacuous for that reason. `owes_of`
also takes `LinkedX86`, `ProgData`, `UlensOk` and `AtomNames`; they are no fields of `Stats`, the proof has them of the
same `P`. `stats_f0` also gives the conclusion of `owes_of` for `P` (`owes_of_data`), so Lean checks that its premises
are all there.

`Stats` leaves out what those theorems take of a run: the boot state (`Boot`), what the run did so far (`SoFar`) and `steps` of `runsOwe_of` (it is `steps_owed`'s conclusion). That `P` has a
boot state is not shown, so `owes_of_data` says what a run from one owes, not that there is a run.
The runtime is the model `ThunkReturnLive.runtimeLive`, whose world says only whether the exit signal has been
fetched, and whose builtins neither read nor change it; what the clause `F0FetchApart` asks of beamrt is not shown here. The whole program is taken without a function-value table (`none`),
where a finished build has the program's own; the sample makes no function value.

No fact is taken from the compiler's run (`F0-RUN-TRACE`): the linked program is `ComposeWitness.instanceOf_f0`, the
source functions' checks are evaluated (`CutSrcChecked`).

What the sample does not exercise. It has a tail call of the packed resolver and a cold stub for the yield, but no call
between compiled functions, no raise, no direct builtin call and no heap allocation: there `CallersStat.calls`,
`raise`, `BifKeys.key` and `StubStat.roomRegs` hold of no op. It has no `MakeFun` either, so `makeFun` holds of no call.
No op takes a literal's address (`noLit_f0`) and no literal has one here (`noAddr_f0`), so `FnOwes.takes` and `lits` hold
vacuously.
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
open BeamcProofs.RouteB.Checker.CutWholeBootRun (withProph)
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcStubRun (StubStat)
open BeamcProofs.RouteB.Checker.GuardPreRun (BifKeys)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.HopMachOf (SegStat)
open BeamcProofs.RouteB.Checker.ResolverKey (Keys)
open BeamcProofs.RouteB.Checker.RtOutMakeFun (MakeFunOk makeFunOk_of_none)
open BeamcProofs.RouteB.Checker.RtOutPrim (PrimOk)
open BeamcProofs.RouteB.Checker.RtOutRun (BifLink)
open BeamcProofs.RouteB.Checker.RunGuard (CodeStatic)
open BeamcProofs.RouteB.Checker.StubStays (RegsAre)
open BeamcProofs.RouteB.Checker.WholeStep (ProgStat)
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Sim.F0.WitnessStF0 (fnA fnB fnC)
open BeamcProofs.Spec FullMachine
open BeamcProofs.SsaSym (sigsOf)
open BeamcProofs.Top BeamcProofs.Top.General
open BeamcProofs.Top.CutCtxOf BeamcProofs.Top.CutProg BeamcProofs.Top.CutInst
open BeamcProofs.Top.CutFollowedProg (runData calleeRow calleeRow_ok bifKeys_of)
open BeamcProofs.Top.F0.ComposeHop (hexpF0 idsF0)
open BeamcProofs.Top.F0.ComposeWitness (iF0 instanceOf_f0 loweredLive loweredLive_eq funcs_len3)
open BeamcProofs.Top.F0.CutSrcChecked
open BeamcProofs.Top.F0.RunData (stF0)

set_option maxRecDepth 100000

variable {World : Type}

/-- The sample's environment: its linked program, and its lowered program under the model's linkage. -/
noncomputable def envF0 (runtime : Runtime World) : CutEnv World :=
  instEnv iF0 runtime loweredLive stF0 fun _ => none

/-- The sample's whole program of the checker's data. -/
noncomputable def progF0 (runtime : Runtime World) (D : Nat → CutFnData) (W : Nat → SegCalls) : WProg World :=
  wprog (envF0 runtime) (lowOf stF0) none stF0.mach.functions.val.length D W (runData iF0.prog)

/-! ## The environment -/

theorem linked_f0 (runtime : Runtime World) : LinkedX86 (envF0 runtime) stF0.mach where
  arch := rfl
  funcs := instanceOf_f0.funcs
  frame := instanceOf_f0.frameSize
  mask := instanceOf_f0.savedCsrMask
  nparams := fun _ => rfl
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

theorem atomName_f0 (n : Nat) (s : String) (hs : stF0.low.atom_table.val[n]? = some s) :
    iF0.prog.atomName n = s := by
  rw [atoms_low] at hs
  rw [instanceOf_f0.atomName, List.getD_eq_getElem?_getD, hs, Option.getD_some]

/-- Every address the program names a function at is that function's x-entry. -/
theorem codes_f0 (w : BitVec 64) (g : Nat) (hg : iF0.prog.funcAt w = some g) : RunFrames.XEntry iF0.prog w := by
  obtain ⟨_, -, entry⟩ := instanceOf_f0.entryAddr
  have lt : g < 3 := by
    rw [← funcs_len3]
    exact (entry w g hg).1
  have all : ∀ g < 3, iF0.prog.nparams g ≤ 256 := by decide
  exact ⟨g, hg, by rw [instanceOf_f0.funcs, List.length_map, funcs_len3]; exact lt, all g lt⟩

/-- Every export's address is the x-entry of a function of the program. -/
theorem entries_f0 (m f a : Nat) (w : BitVec 64) (h : iF0.exportOf m f a = some w) :
    RunFrames.XEntry iF0.prog w := by
  obtain ⟨g, hg⟩ := instanceOf_f0.exportEntry m f a w h
  exact codes_f0 w g hg

/-- The sample's table is the instance's, on x86-64. -/
theorem tbl_f0 (runtime : Runtime World) :
    (envF0 runtime).tbl = MachEv.abiTable MachEv.Arch.x86 reservedThunk unpackMfa iF0.exportOf := by
  have arch : iF0.arch = MachEv.Arch.x86 := instanceOf_f0.arch
  show MachEv.abiTable iF0.arch iF0.thunkOf iF0.unpack iF0.exportOf = _
  rw [arch, instanceOf_f0.thunkOf, instanceOf_f0.unpack]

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

/-- No op takes a literal's address. -/
theorem noLit_f0 : ∀ f ∈ stF0.mach.functions.val, ∀ op ∈ f.ops.val, LitLeaves.litLea op = false := by
  decide +kernel

/-- No literal has an address. -/
theorem noAddr_f0 (n : Nat) : litAddr stF0 (fun _ => none) n = none := by
  unfold litAddr
  split <;> rfl

/-- `FnOwes` of each function. -/
theorem owes_f0 (A : ProgData stF0.low stF0.mach certs sigs (envF0 runtime) (lowOf stF0) none D W) (g : Nat)
    (hg : g < stF0.mach.functions.val.length) : FnOwes (envF0 runtime) (lowOf stF0) none g (D g) := by
  have row := row_of A hp_lowOf hg
  have raw : BeamcProofs.SsaSym.Ext.RawFlow (D g).lf.ssa := by
    rcases fn_cases row with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;>
      exact BeamcProofs.SsaSym.Ext.rawFlow_noGet (by decide +kernel)
  exact
    { ver := ver_f0 row
      raw := raw
      fits := fits_of_accepts (A.acc g hg)
      ret := by
        show (D g).lf.ssa.ret_types.val = _
        rcases fn_cases row with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> rfl
      link := linkOk_inst instanceOf_f0.modAtom
        (fun _ n _ h => absurd ((noAddr_f0 n.val).symm.trans h) nofun) (A.acc g hg)
      lits :=
        { index := fun _ h => litAddr_lt (st := stF0) (dataAddr := fun _ => none) h
          repr := fun n _ _ h => absurd ((noAddr_f0 n.val).symm.trans h) nofun
          ptr := fun n _ h => absurd ((noAddr_f0 n.val).symm.trans h) nofun
          value := fun n h => by
            change (litAddr stF0 (fun _ => none) n.val).isSome = true at h
            rw [noAddr_f0] at h
            cases h
          litTuples := ⟨by change (ExtCtx.ofProgram (lowOf stF0)).names.Nodup; rw [atoms_src]; decide +kernel,
            fun litId elems hmem v hval =>
              collect_lit_tuples_sound (p := lowOf stF0) (t := none) (A.acc g hg).litTuples_eq litId elems hmem v hval⟩ }
      takes := fun n ht => absurd ht (LitLeaves.not_takesLit_of noLit_f0 (A.acc g hg).mf n)
      stat := fun Es typed lits src => CutStatics.statics_of loweredLive_eq rfl idsF0 row (ver_f0 row)
        (CutStatics.rows_of_accepts (A.acc g hg)) raw typed lits src }

/-- **The static facts of a CUT build's whole program**: what `StepsOwed.steps_owed`, `StubRun.runsOwe_of` and
`CutFollowedProg.owes_of` take of the program and its runtime, with `names` the linked atom names. -/
structure Stats (P : WProg World) (row : MachEv.AbiRow) (ssigs : BeamcProofs.SsaSym.Sigs)
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) (names : List String) : Prop where
  x86 : P.arch = MachEv.Arch.x86
  /-- Whatever the run's prophecies are. -/
  prog : ∀ cm ma pw, ProgStat (withProph P cm ma pw) abiReal row ssigs
  code : ∃ dep fl, CodeStatic P.prog P.tbl dep fl
  /-- `owes_of`'s and `walk_of`'s premise `rt`. The samples have no `ApplyMfa`, which the certified encoding admits too. -/
  rt : ∀ g pc s sp, P.prog.opAt g pc = some (.CallRt s sp) →
    s = .Yield ∨ s = .GcAlloc ∨ s = .Raise ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun ∨
      s = .Prim ∨ s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul ∨ s = .Send
  /-- What the image says of the `MakeFun` calls. The samples have none. -/
  makeFun : MakeFunOk P abiReal
  /-- What the image says of the `Prim` calls. The samples have none. -/
  prims : PrimOk P
  callers : CallersStat P
  keys : Keys P unpackMfa exportOf
  bifKeys : BifKeys P
  bifLink : ∀ pid, BifLink P names pid
  raise : ∀ g, g < P.nfun → ∀ (ci : Usize) (j : Nat) (c : Call (P.W g).mf (P.W g).sigs (P.W g).atoms),
    (P.W g).C ci j = some c → ∀ n : U32, c.op = .CallRt .Raise n →
      ∃ (ops : List beamc_core.mach.MachOp) (pcs : List Nat) (l : U32), pcs.length ∈ P.ulens ∧
        P.prog.funcs[g]? = some ops ∧ PropCode P.arch P.prog g ops pcs ∧ pcs[0]? = some (c.pos.val + 1) ∧
        ops[c.pos.val + 1]? = some (.Jmp l)
  frame : ∀ g, g < P.nfun → P.prog.frameSize g = (P.W g).mf.frame_size.val
  regs : ∀ g, g < P.nfun → RegsAre P.arch (P.W g).p0
  named : ∀ g, g < P.nfun → ∀ c (hc : c < (P.X g).cert.contracts.val.length), ∀ v,
    BeamcProofs.CertCheck.StartCoh.Named ((P.X g).cert.contracts.val[c]).mach_locs.val v →
      v ≠ BeamcCore.CertCheck.ssa_sym.sym.NONE.val
  move : ∀ g, g < P.nfun → MoveStat P g
  bifs : ∀ g, g < P.nfun → BifStat P g
  stub : ∀ g, g < P.nfun → StubStat P g
  seg : ∀ g, g < P.nfun → SegStat P g

/-- Whether an op is no call of a runtime entry the certified encoding refuses, and none of `ApplyMfa`. -/
def rtAdmitted : beamc_core.mach.MachOp → Bool
  | .CallRt s _ => match s with
    | .Yield => true
    | .GcAlloc => true
    | .Raise => true
    | .GrowStack => true
    | .BifCmp => true
    | .MakeFun => true
    | .Prim => true
    | .BifAdd => true
    | .BifSub => true
    | .Send => true
    | _ => false
  | _ => true

/-- `Stats.rt` of a program whose ops are all admitted. -/
theorem rt_of_all {prog : MachEv.Prog} (h : ∀ ops ∈ prog.funcs, ∀ op ∈ ops, rtAdmitted op = true) (g pc : Nat)
    (s : beamc_core.mach.RtSym) (sp : U32) (hop : prog.opAt g pc = some (.CallRt s sp)) :
    s = .Yield ∨ s = .GcAlloc ∨ s = .Raise ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun ∨
      s = .Prim ∨ s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul ∨ s = .Send := by
  have hop' : (prog.funcs[g]?).bind (·[pc]?) = some (.CallRt s sp) := hop
  obtain ⟨ops, hops, hk⟩ := Option.bind_eq_some_iff.mp hop'
  have ok := h ops (List.mem_of_getElem? hops) _ (List.mem_of_getElem? hk)
  cases s
  all_goals first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr (.inl rfl))
    | exact .inr (.inr (.inr (.inl rfl)))
    | exact .inr (.inr (.inr (.inr (.inl rfl))))
    | exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
    | exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))
    | simp [rtAdmitted] at ok

/-- Whether an op makes no closure. -/
def noMakeFun : beamc_core.mach.MachOp → Bool
  | .CallRt s _ => match s with
    | .MakeFun => false
    | _ => true
  | _ => true

/-- No `MakeFun` call in a program whose ops make no closure. -/
theorem no_makeFun {prog : MachEv.Prog} (h : ∀ ops ∈ prog.funcs, ∀ op ∈ ops, noMakeFun op = true) (g pc : Nat)
    (sp : U32) : prog.opAt g pc ≠ some (.CallRt .MakeFun sp) := by
  intro hop
  have hop' : (prog.funcs[g]?).bind (·[pc]?) = some (.CallRt .MakeFun sp) := hop
  obtain ⟨ops, hops, hk⟩ := Option.bind_eq_some_iff.mp hop'
  have ok := h ops (List.mem_of_getElem? hops) _ (List.mem_of_getElem? hk)
  simp [noMakeFun] at ok

/-- Whether an op calls no primitive. -/
def noPrim : beamc_core.mach.MachOp → Bool
  | .CallRt s _ => match s with
    | .Prim => false
    | _ => true
  | _ => true

/-- Whether an op is not a call to `THUNK_APPLY_MFA_PACKED`. -/
def noPacked : beamc_core.mach.MachOp → Bool
  | .CallFunc f _ => f != 4294967292#u32
  | _ => true

/-- No `THUNK_APPLY_MFA_PACKED` call in a program whose ops contain none. -/
theorem no_packed {prog : MachEv.Prog} (h : ∀ ops ∈ prog.funcs, ∀ op ∈ ops, noPacked op = true) (g pc : Nat)
    (n : U32) : prog.opAt g pc ≠ some (.CallFunc 4294967292#u32 n) := by
  intro hop
  have hop' : (prog.funcs[g]?).bind (·[pc]?) = some (.CallFunc 4294967292#u32 n) := hop
  obtain ⟨ops, hops, hk⟩ := Option.bind_eq_some_iff.mp hop'
  have ok := h ops (List.mem_of_getElem? hops) _ (List.mem_of_getElem? hk)
  simp [noPacked] at ok

/-- No `Prim` call in a program whose ops call no primitive. -/
theorem no_prim {prog : MachEv.Prog} (h : ∀ ops ∈ prog.funcs, ∀ op ∈ ops, noPrim op = true) (g pc : Nat)
    (sp : U32) : prog.opAt g pc ≠ some (.CallRt .Prim sp) := by
  intro hop
  have hop' : (prog.funcs[g]?).bind (·[pc]?) = some (.CallRt .Prim sp) := hop
  obtain ⟨ops, hops, hk⟩ := Option.bind_eq_some_iff.mp hop'
  have ok := h ops (List.mem_of_getElem? hops) _ (List.mem_of_getElem? hk)
  simp [noPrim] at ok

theorem rt_f0 : ∀ ops ∈ iF0.prog.funcs, ∀ op ∈ ops, rtAdmitted op = true := by
  rw [instanceOf_f0.funcs]
  decide +kernel

theorem noMakeFun_f0 : ∀ ops ∈ iF0.prog.funcs, ∀ op ∈ ops, noMakeFun op = true := by
  rw [instanceOf_f0.funcs]
  decide +kernel

theorem noPrim_f0 : ∀ ops ∈ iF0.prog.funcs, ∀ op ∈ ops, noPrim op = true := by
  rw [instanceOf_f0.funcs]
  decide +kernel

/-- Whether an op is not a `CallInd`. -/
def noCallInd : beamc_core.mach.MachOp → Bool
  | .CallInd _ _ => false
  | _ => true

theorem noCallInd_f0 : ∀ ops ∈ iF0.prog.funcs, ∀ op ∈ ops, noCallInd op = true := by
  rw [instanceOf_f0.funcs]
  decide +kernel

/-- **They hold together** on the accepted sample, whatever data the checker's acceptance gives. -/
theorem stats_of_data {k : Usize}
    (h : certcheck_mach.path_check.check_program_cut stF0.low .LinuxX86_64 stF0.mach certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (names : runtime.atomNames = stF0.mach.atom_table.val)
    (apart : ∀ pid, runtime.F0FetchApart pid stF0.mach.atom_table.val)
    (A : ProgData stF0.low stF0.mach certs sigs (envF0 runtime) (lowOf stF0) none D W) :
    Stats (progF0 runtime D W) calleeRow (sigsOf (lowOf stF0)) iF0.exportOf stF0.mach.atom_table.val := by
  have L := linked_f0 runtime
  have st := progStruct_of_cut h
  have U := CutCallers.ulensOf_ok iF0.prog
  obtain ⟨dep, fl, code⟩ := CodeStaticCut.codeStatic_of_cut (World := World) (unpack := unpackMfa)
    (exportOf := iF0.exportOf) h L.funcs L.frame L.mask L.roots L.xret L.flags
  rw [← tbl_f0 runtime] at code
  have prog := fun cm ma pw => progStat_of (rd := ⟨CutCallers.ulensOf iF0.prog, cm, ma, pw⟩) h L A hp_lowOf idsF0
    wf_f0 (owes_f0 A) (exports_f0 names) calleeRow_ok
  exact
    { x86 := L.arch
      prog := prog
      makeFun := makeFunOk_of_none (prog (runData iF0.prog).cm (runData iF0.prog).ma (runData iF0.prog).pw)
        (no_makeFun noMakeFun_f0)
      prims := CutPrim.primOk_of_none (prog (runData iF0.prog).cm (runData iF0.prog).ma (runData iF0.prog).pw)
        (no_prim noPrim_f0)
      code := ⟨dep, fl, code⟩
      rt := rt_of_all rt_f0
      callers := CutCallers.callersStat_of (rd := runData iF0.prog) h L A U
      keys := KeysOf.keys_of (rd := runData iF0.prog) A (tbl_f0 runtime) atomName_f0 entries_f0 codes_f0
      bifKeys := bifKeys_of (rd := runData iF0.prog) L A
        (instanceOf_f0.bifOfKey.trans (congrArg directBifKeyOf atoms_low.symm)) atomName_f0
      bifLink := fun pid => BifLinkOf.bifLink_of (rd := runData iF0.prog) h L A U instanceOf_f0.atomName hexpF0
        (f0ApplyFree_of_table instanceOf_f0.atomName names) (apart pid)
        instanceOf_f0.xretNe
      raise := fun g hg ci j c hC n hop => CutCallers.raiseCode_of (rd := runData iF0.prog) h L A U hg hC hop
      frame := fun g hg => (StubStatOf.mfIn_of L A hg).frame
      regs := fun g hg => by
        show RegsAre (envF0 runtime).arch (W g).p0
        rw [L.arch]
        exact StubStays.regsAre_x86 (StubStatOf.regs_of A hg)
      named := fun g hg => CutFnStat.named_ne_none (A.acc g hg) (envF0 runtime) (lowOf stF0) none
      move := fun g hg => MoveStatOf.moveStat_of (rd := runData iF0.prog) L A hg
      bifs := fun g hg => MoveStatOf.bifStat_of (rd := runData iF0.prog) A hg atomNames_f0
      stub := fun g hg => StubStatOf.stubStat_of (rd := runData iF0.prog) st L A hg
      seg := fun g hg => SegStatOf.segStat_of st L A hg }

/-- **`CutFollowedProg.owes_of` at the sample**: what every run from a boot state owes, from `Stats` and what the
proof has of the same program (the linked program, the checked data, the propagation codes' lengths, the atom names). -/
theorem owes_of_data {k : Usize}
    (h : certcheck_mach.path_check.check_program_cut stF0.low .LinuxX86_64 stF0.mach certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID))
    (names : runtime.atomNames = stF0.mach.atom_table.val)
    (apart : ∀ pid, runtime.F0FetchApart pid stF0.mach.atom_table.val)
    (A : ProgData stF0.low stF0.mach certs sigs (envF0 runtime) (lowOf stF0) none D W) (cert : MachRel.Cert)
    (s0 : MachEv.State World) (σ0 : FullMachine.State World)
    (b : FollowRun.Boot (progF0 runtime D W) abiReal cert s0 σ0) :
    FollowStub.RunsOwe (progF0 runtime D W) abiReal calleeRow σ0 s0 := by
  have S := stats_of_data h names apart A
  exact CutFollowedProg.owes_of (rd := runData iF0.prog) h (linked_f0 runtime) A (CutCallers.ulensOf_ok iF0.prog)
    S.prog atomNames_f0 S.bifKeys S.keys (fun pid _ => S.bifLink pid) S.makeFun
    (RtOutApplyMfa.applyOk_of_none
      (fun _ _ _ => ⟨fun h => by simpa using S.rt _ _ _ _ h, fun h => by simpa using S.rt _ _ _ _ h⟩)
      (fun g pc ⟨hg, ci, j, cl, f, n, op, imm, xs, roots, ws, _, hpos, hop, hf, hr, hopE⟩ => by
        have e := cl.eq
        rw [hr, hop] at e
        obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, hres, -⟩ :=
          BeamcProofs.RouteB.E2.one_op_applyMfaPacked_export_barrier hf e hopE
        obtain ⟨_, _, -, -, hci⟩ := BeamcProofs.RouteB.Checker.MacroWindow.resolver_ops hres
        have hfuncs : iF0.prog.funcs[g]? = some ((progF0 runtime D W).W g).mf.ops.val := by
          rw [instanceOf_f0.funcs, List.getElem?_map, (A.acc g hg).mf]
          exact congrArg (fun m => some m.ops.val) (A.mf g hg).symm
        have hbad := noCallInd_f0 _ (List.mem_of_getElem? hfuncs) _
          (List.mem_of_getElem? (by simpa [progF0, hpos] using hci))
        simp [noCallInd] at hbad)) S.prims
    (fun _ _ _ _ h => by rcases S.rt _ _ _ _ h with h | h | h | h | h | h | h | h | h | h | h <;> simp [h])
    (fun g hg => (owes_f0 A g hg).raw) s0 σ0 b
    (apart σ0.process.pid)

end

/-- **R10 of the CUT build's static facts**: an accepted sample has a whole program with all of them, and what
`owes_of` concludes from them. -/
theorem stats_f0 {certs : Slice certfmt.Cert} {k : Usize}
    (h : certcheck_mach.path_check.check_program_cut stF0.low .LinuxX86_64 stF0.mach certs =
      ok (k, BeamcCore.CertCheck.opt_verify.VALID)) :
    ∃ (P : WProg Bool) (exportOf : Nat → Nat → Nat → Option (BitVec 64)),
      P.prog.funcs = stF0.mach.functions.val.map (·.ops.val) ∧ P.nfun = 3 ∧
        Stats P calleeRow (sigsOf (lowOf stF0)) exportOf stF0.mach.atom_table.val ∧
        ∀ cert s0 σ0, FollowRun.Boot P abiReal cert s0 σ0 → FollowStub.RunsOwe P abiReal calleeRow σ0 s0 := by
  have names : ThunkReturnLive.runtimeLive.atomNames = stF0.mach.atom_table.val := ComposeWitness.atoms_eq
  have apart : ∀ pid, ThunkReturnLive.runtimeLive.F0FetchApart pid stF0.mach.atom_table.val := fun _ =>
    Runtime.fetchApart_of_same ThunkReturnLive.runtimeLive_bifStep_outcome (fun _ _ _ _ _ => rfl) fun _ _ => rfl
  obtain ⟨sigs, D, W, -, A⟩ := exists_data h (linked_f0 ThunkReturnLive.runtimeLive) (lowOf stF0) none
    (by rw [funcs_len3]; decide)
    (fun g pc s sp hop => by rcases rt_of_all rt_f0 g pc s sp hop with h | h | h | h | h | h | h | h | h | h | h <;> simp [h])
  exact ⟨progF0 ThunkReturnLive.runtimeLive D W, _, instanceOf_f0.funcs, funcs_len3,
    stats_of_data h names apart A, owes_of_data h names apart A⟩

end BeamcProofs.Top.F0.CutStats
