import BeamcProofs.CertCheck.CsrSiteMach
import BeamcProofs.RouteB.Checker.CalleeFrameCut
import BeamcProofs.Top.CodeStaticCut
import BeamcProofs.Top.CutFnStat
import BeamcProofs.Top.CutHeader
import BeamcProofs.Top.CutNparams

/-!
# The whole program of an accepted `check_program_cut` (WHOLE-STEP; LV)

`WholeStep.ProgStat` is what the assembled `StepW` and `StepL` ask of the program, its ABI table and its runtime.
`wprog` is the whole program they are about on x86-64: function `g` is `cutCtxOf` of the data `check_function_cut`
computed, its listed paths `pathsOf`, its segments and arm traces those of the acceptance, its call table the
producer's. `progStat_of` proves `ProgStat` of it, from:

* `exists_data`: an accepted `check_program_cut` has the data of every function and the producer's call tables
  (`ProgData`); the labels are below the label count and bound once by the structural checks (reason 54);
* `frameCert_of`: the frame facts of every function, from the structural checks (`StructProg`, `ShapeProg`);
* `callees_of`: a callee of the program link is a function of the program, with its entry cut, its entry's static
  facts and its signature.

* `enterable_of`: every function may be entered by its x-entry, its stub loading the function's parameters.

Named premises, by owner: `LinkedX86` (the linked program is the selected one, `Top/MachEvInst.lean` `InstanceOf`);
`FnOwes`, per function: `ver` / `fits` (the optimizer's checks),
`ret` (one returned term, WHOLE-STACK), `link` / `lits` / `stat` (the linked program's facts); `exports`
(EXPORTS-NOT-BUILTIN); `hp` (the program is the lowered `ssa`), `ids` (`FunctionIds`) and `wf` (each function well
typed), of the source program; `pos` of `exists_data` (the program has a function); `hr : CalleeRow row`, of the summary
row the caller names. `RunData` (`ulens`, `cm`, `ma`, `pw`) is any: the theorem that builds the run picks it, from the
run's own states, and nothing here depends on the choice.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.CutProg

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.StructProg (ProgStruct ProgIn)
open BeamcProofs.RouteB.Checker
open BeamcProofs.RouteB.Checker.Callee (FrameCert)
open BeamcProofs.RouteB.Checker.CalleeRun (CalleeRow)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.TailArm (EntryCut)
open BeamcProofs.RouteB.Checker.TailClause (Callees)
open BeamcProofs.RouteB.Checker.WholeStep (FnStat ProgStat)
open BeamcProofs.SsaSym (Env EnvTyped sigsOf valType valTypeCode)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.F0.AbiWitness (abiReal)
open BeamcProofs.Top
open BeamcProofs.Top.CutCalls
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutFnStat
open BeamcProofs.Top.General (baseOf_spec entryOf)

open private callee from BeamcProofs.Opt.Extracted.CoreToFullSsa

variable {World : Type}

/-! ## The program -/

/-- The segment a path starts in. -/
def segOf (X : CutCtx World) (p : CPath) : opt_verify.seg.Segment :=
  (X.segs.val[p.shape.startCut]?).getD ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩

/-- `tr` is an arm trace of path `p`. -/
def IsTrace (X : CutCtx World) (p : CPath) (tr : List (Nat × Nat)) : Prop :=
  (∃ arms, BeamcProofs.CertCheck.ArmsReach.ArmRun (segOf X p) 0 arms tr) ∧ p.shape.len = tr.length ∧
    ∀ j, p.choice j = BeamcProofs.CertCheck.CutShape.choiceAt tr j

open Classical in
/-- The arm trace of a listed path. -/
noncomputable def traceOf (X : CutCtx World) (p : CPath) : List (Nat × Nat) :=
  if h : ∃ tr, IsTrace X p tr then h.choose else []

/-- Every listed path has its trace. -/
theorem traceOf_spec {X : CutCtx World} {p : CPath} (hp : p ∈ pathsOf X) : IsTrace X p (traceOf X p) := by
  have h : ∃ tr, IsTrace X p tr := by
    obtain ⟨x, ci, hx, hs, tr, -, hrun, rfl⟩ := (pathsOf_spec X p).mp hp
    have e : segOf X (CutPathsOf.cpathOf X.f X.cert.cut X.segs.val[ci] (X.cert.cut.paths.val[x]) ci tr) =
        X.segs.val[ci] := by
      show (X.segs.val[ci]?).getD _ = _
      rw [List.getElem?_eq_getElem hs]
      rfl
    exact ⟨tr, ⟨_, by rw [e]; exact hrun⟩, rfl, fun _ => rfl⟩
  unfold traceOf
  rw [dif_pos h]
  exact h.choose_spec

open Classical in
/-- The entry cut of a function. -/
noncomputable def entryCutOf (X : CutCtx World) : Nat :=
  if h : ∃ e, EntryCut X e then h.choose else 0

theorem entryCutOf_spec {X : CutCtx World} (h : ∃ e, EntryCut X e) : EntryCut X (entryCutOf X) := by
  unfold entryCutOf
  rw [dif_pos h]
  exact h.choose_spec

/-- The parts of the whole program that are the run's: the lengths of the propagation codes and the walk prophecies
of each traversal. -/
structure RunData where
  ulens : List Nat
  cm : Nat → Nat → Usize → BeamcProofs.CertCheck.PendPin.PathCm
  ma : Nat → Nat → Usize → BeamcProofs.CertCheck.PendPin.PathMa
  pw : Nat → Nat → Usize → BeamcProofs.CertCheck.PendPin.PathRets

/-- `wprog` without its unwinding relation (which reads the rest of the program). -/
noncomputable def wprog0 (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) (n : Nat) (D : Nat → CutFnData)
    (W : Nat → SegCalls) (d : RunData) : WProg World where
  arch := E.arch
  prog := E.prog
  tbl := E.tbl
  runtime := E.runtime
  code := E.code
  nfun := n
  X g := cutCtxOf E p t g (D g)
  paths g := pathsOf (cutCtxOf E p t g (D g))
  entry g := entryCutOf (cutCtxOf E p t g (D g))
  seg g := segOf (cutCtxOf E p t g (D g))
  trace g := traceOf (cutCtxOf E p t g (D g))
  ulens := d.ulens
  unw _ _ _ _ := False
  cm := d.cm
  ma := d.ma
  pw := d.pw
  W := W

/-- **The whole program** of the accepted data `D` and the producer's call tables `W`. -/
noncomputable def wprog (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) (n : Nat) (D : Nat → CutFnData)
    (W : Nat → SegCalls) (d : RunData) : WProg World :=
  { wprog0 E p t n D W d with unw := CutUnwind.unwW (wprog0 E p t n D W d) abiReal }

section
variable {E : CutEnv World} {p : BeamcCore.Opt.ssa.SsaProgram}
  {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {n : Nat} {D : Nat → CutFnData}
  {W : Nat → SegCalls} {rd : RunData}

theorem wprog_shared : (wprog E p t n D W rd).Shared := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem wprog_trace : (wprog E p t n D W rd).TraceOk := by
  refine ⟨fun g q hq => traceOf_spec hq, fun g q q' _ _ e => ?_⟩
  show segOf _ q = segOf _ q'
  unfold segOf
  rw [e]

/-- `unwW` reads the program's machine, source and `ulens`, not its unwinding relation. -/
theorem wprog_unw : (wprog E p t n D W rd).unw = CutUnwind.unwW (wprog E p t n D W rd) abiReal := rfl

end

/-! ## The machine's facts on x86-64 -/

/-- The unwinding code's register facts. -/
theorem unwArch_x86 (prog : MachEv.Prog) : CutUnwind.UnwArch MachEv.Arch.x86 prog where
  retHeap := by simp [MachEv.Arch.x86]
  retSp := by simp [MachEv.Arch.x86]
  heapSp := by simp [MachEv.Arch.x86]
  retSaved g h := by
    have h1 := BeamcProofs.CertCheck.CsrSiteMach.savedCsrs_sub _ _ _ h
    simp [MachEv.Arch.x86] at h1
  heapSaved g h := by
    have h1 := BeamcProofs.CertCheck.CsrSiteMach.savedCsrs_sub _ _ _ h
    simp [MachEv.Arch.x86] at h1
  retLr := fun _ _ h => by simp [MachEv.Arch.x86] at h
  heapLr := fun _ _ h => by simp [MachEv.Arch.x86] at h
  retHavoc := by simp [MachEv.Arch.x86]
  heapHavoc := by simp [MachEv.Arch.x86]
  csrLr := fun _ _ h => by simp [MachEv.Arch.x86] at h

/-- The exception classes of the source are the runtime's words. -/
theorem exc_abiReal {cl : U64} {cls : ExcClass}
    (h : BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionClass cl = some cls) :
    abiReal.excClassOf (BitVec.ofNat 64 cl.val) = some cls := by
  unfold BeamcProofs.Opt.Extracted.CoreToFullSsa.exceptionClass at h
  split at h
  · rename_i e; cases h; rw [e]; rfl
  · rename_i e; cases h; rw [e]; rfl
  · rename_i e; cases h; rw [e]; rfl
  · cases h

/-- The resolver's reserved id is its thunk. -/
theorem thunk_packed {f : U32} (h : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f) :
    reservedThunk f.val = some .applyMfaPacked := by
  unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at h
  have hv := BeamcProofs.RouteB.E2.u32_max_sub h
  have h3 : (3#u32 : U32).val = 3 := rfl
  have e : f.val = 2 ^ 32 - 4 := by omega
  rw [e]
  rfl

/-- Only that id is the resolver's. -/
theorem packed_uniq {f : U32} (h : reservedThunk f.val = some .applyMfaPacked) :
    mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok f := by
  have hv : f.val = 2 ^ 32 - 4 := by
    unfold reservedThunk at h
    split at h
    · cases h
    split at h
    · assumption
    split at h
    · cases h
    split at h
    · cases h
    split at h <;> cases h
  obtain ⟨t, ht⟩ := BeamcProofs.RouteB.Checker.RetSiteOf.packed_ok
  have ht' := ht
  unfold mach_verify.segprod.THUNK_APPLY_MFA_PACKED at ht'
  have hv' := BeamcProofs.RouteB.E2.u32_max_sub ht'
  have h3 : (3#u32 : U32).val = 3 := rfl
  rw [ht, UScalar.eq_of_val_eq (show t.val = f.val by omega)]

/-- A function's own id is no thunk's. -/
theorem reserved_none {f : Nat} (h : f < 2 ^ 32 - 25) : reservedThunk f = none := by
  unfold reservedThunk
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-! ## The accepted program -/

/-- **The linked program is the selected one** on x86-64: `InstanceOf`'s fields the composition reads. -/
structure LinkedX86 (E : CutEnv World) (mach' : BeamcCore.Mach.mach.PhysMachProgram) : Prop where
  arch : E.arch = MachEv.Arch.x86
  funcs : E.prog.funcs = mach'.functions.val.map (·.ops.val)
  frame : ∀ g, E.prog.frameSize g = ((mach'.functions.val[g]?).map (·.frame_size.val)).getD 0
  mask : ∀ g, E.prog.savedCsrMask g = ((mach'.functions.val[g]?).map (·.saved_csr_mask.val)).getD 0
  /-- The parameters an x-entry stub loads. -/
  nparams : ∀ g, E.prog.nparams g = ((mach'.functions.val[g]?).map (·.nparams.val)).getD 0
  roots : ∀ g k, E.prog.stackRoots g k = machStackRoots MachEv.Arch.x86.csrs mach' g k
  xret : E.prog.funcAt E.prog.xret = none
  tbl : ∃ unpack exportOf, E.tbl = MachEv.abiTable MachEv.Arch.x86 reservedThunk unpack exportOf
  /-- x86-64's logic operations and shifts set the flags (`targetConsts`). -/
  flags : ∀ g, (E.prog.consts g).logicFlags = true ∧ (E.prog.consts g).shiftFlags = true

/-- **The data of an accepted program**: each function's, and the producer's call table of its segments. -/
structure ProgData (low : BeamcCore.Mach.lower_rt.LowProgram) (mach' : BeamcCore.Mach.mach.PhysMachProgram)
    (certs : Slice BeamcCore.Opt.certfmt.Cert) (sigs : Slice (U32 × U32)) (E : CutEnv World)
    (p : BeamcCore.Opt.ssa.SsaProgram) (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (D : Nat → CutFnData) (W : Nat → SegCalls) : Prop where
  nrets : BeamcProofs.RouteB.E2.NretsOf mach'.functions.val sigs.val
  acc : ∀ g, g < mach'.functions.val.length → (D g).Accepts low .LinuxX86_64 mach' certs sigs g
  mf : ∀ g, g < mach'.functions.val.length → (W g).mf = (D g).mf
  sigs : ∀ g, g < mach'.functions.val.length → (W g).sigs = sigs
  arF : ∀ g, g < mach'.functions.val.length → (W g).arF = (D g).arP
  dom : ∀ g, g < mach'.functions.val.length → ∀ ci k c, (W g).C ci k = some c → ci.val < (D g).segs.val.length
  calls : ∀ g, g < mach'.functions.val.length → CallsOf (cutCtxOf E p t g (D g)) .LinuxX86_64 (W g)
  cret : ∀ g, (W g).p0.ri.cret.val = MachEv.Arch.x86.retReg
  atoms : ∀ g, g < mach'.functions.val.length → (W g).atoms = alloc.vec.Vec.deref low.atom_table

section
variable {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
  {certs : Slice BeamcCore.Opt.certfmt.Cert} {k : Usize}

/-- The labels of a function the structural checks accept (reason 54) are below its label count and bound once. -/
theorem labels_of (st : ProgStruct low mach') {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hmf : mach'.functions.val[g]? = some mf) :
    LabelsBelow mf ∧ BeamcProofs.Sim.F0.LabelsUnique mf.ops.val := by
  obtain ⟨x, a⟩ := st.acc_some hmf
  refine ⟨fun j l hj => ?_, BeamcProofs.Sim.F0.Narrow.labelsUnique_of a.labels⟩
  have h1 := a.labels.complete l j hj
  have hj' := (List.getElem?_eq_some_iff.mp hj).1
  have hs := a.small
  by_contra hge
  have hnone : (x.label_at.val.map (·.val))[l.val]? = none :=
    List.getElem?_eq_none (by rw [List.length_map, a.nlabels]; omega)
  unfold BeamcProofs.Sim.F0.CertCheck.labelPos at h1
  rw [hnone] at h1
  simp only [Option.getD_none] at h1
  omega

theorem progIn_of {E : CutEnv World} (L : LinkedX86 E mach') : ProgIn mach' E.prog :=
  CodeStaticCut.progIn_of_fields L.funcs L.frame L.mask L.roots

/-- The code of a function is the selected one's. -/
theorem ops_of {E : CutEnv World} (L : LinkedX86 E mach') {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hmf : mach'.functions.val[g]? = some mf) : E.prog.funcs[g]? = some mf.ops.val := by
  rw [L.funcs, List.getElem?_map, hmf]
  rfl

/-- **The frame facts of every function** (`FrameCert`), from the structural checks. -/
theorem frameCert_of (st : ProgStruct low mach') {E : CutEnv World} (L : LinkedX86 E mach') :
    FrameCert MachEv.Arch.x86 E.prog where
  fits := st.frameFits (progIn_of L)
  frame8 g := by
    rcases st.frameAlign (progIn_of L) g with h | h <;> omega
  noSave0 := st.noSave0 (progIn_of L)
  slots := st.rootsInFrame (progIn_of L)
  regs := st.regs (progIn_of L)

/-- **An accepted program has its data.** -/
theorem exists_data (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) {E : CutEnv World} (L : LinkedX86 E mach') (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) (pos : 0 < mach'.functions.val.length)
    (rt : ∀ g pc s sp, E.prog.opAt g pc = some (.CallRt s sp) →
      s = .Yield ∨ s = .GcAlloc ∨ s = .Raise ∨ s = .GrowStack ∨ s = .BifCmp ∨ s = .MakeFun ∨
        s = .ApplyMfa ∨ s = .Prim ∨ s = .BifAdd ∨ s = .BifSub ∨ s = .BifMul ∨ s = .Send ∨ s = .ApplyFun) :
    ∃ (sigs : Slice (U32 × U32)) (D : Nat → CutFnData) (W : Nat → SegCalls),
      BeamcProofs.RouteB.E2.SigsOf low.functions.val sigs.val ∧ ProgData low mach' certs sigs E p t D W := by
  obtain ⟨sigs, ⟨hsigs, hnrets⟩, hall⟩ := accepts_of_checkProgramCut h
  have st := progStruct_of_cut h
  have one : ∀ g, g < mach'.functions.val.length → ∃ (d : CutFnData) (w : SegCalls),
      d.Accepts low .LinuxX86_64 mach' certs sigs g ∧ w.mf = d.mf ∧ w.sigs = sigs ∧ w.arF = d.arP ∧
      (∀ ci k c, w.C ci k = some c → ci.val < d.segs.val.length) ∧
      CallsOf (cutCtxOf E p t g d) .LinuxX86_64 w ∧ w.atoms = alloc.vec.Vec.deref low.atom_table := by
    intro g hg
    obtain ⟨d, hd⟩ := hall g hg
    obtain ⟨below, uniq⟩ := labels_of st hd.mf
    obtain ⟨w, h1, h2, ha, h3, h4, h5⟩ :=
      callsOf_accepts hd E p t (ops_of L hd.mf) below uniq
    exact ⟨d, w, hd, h1, h2, h3, h4, h5, ha⟩
  -- past the program, function 0's data
  have one' : ∀ g, ∃ (d : CutFnData) (w : SegCalls), w.p0.ri.cret.val = MachEv.Arch.x86.retReg ∧
      (g < mach'.functions.val.length → d.Accepts low .LinuxX86_64 mach' certs sigs g ∧ w.mf = d.mf ∧
        w.sigs = sigs ∧ w.arF = d.arP ∧ (∀ ci k c, w.C ci k = some c → ci.val < d.segs.val.length) ∧
        CallsOf (cutCtxOf E p t g d) .LinuxX86_64 w ∧ w.atoms = alloc.vec.Vec.deref low.atom_table) := by
    have cret : ∀ {g : Nat} {d : CutFnData} {w : SegCalls}, CallsOf (cutCtxOf E p t g d) .LinuxX86_64 w →
        w.p0.ri.cret.val = MachEv.Arch.x86.retReg := by
      intro g d w hW
      obtain ⟨ri, hri, hregs⟩ := hW.ri
      simp only [mach.reg_info, BeamcCore.Mach.mach.reg_info, Result.ok.injEq] at hri
      subst hri
      exact (BeamcProofs.CertCheck.BifCmpEff.x86_conv hregs).1
    intro g
    by_cases hg : g < mach'.functions.val.length
    · obtain ⟨d, w, h1⟩ := one g hg
      exact ⟨d, w, cret h1.2.2.2.2.2.1, fun _ => h1⟩
    · obtain ⟨d, w, h1⟩ := one 0 pos
      exact ⟨d, w, cret h1.2.2.2.2.2.1, fun h => absurd h hg⟩
  choose D W hc hD using one'
  exact ⟨sigs, D, W, hsigs, hnrets, fun g hg => (hD g hg).1, fun g hg => (hD g hg).2.1, fun g hg => (hD g hg).2.2.1,
    fun g hg => (hD g hg).2.2.2.1, fun g hg => (hD g hg).2.2.2.2.1, fun g hg => (hD g hg).2.2.2.2.2.1, hc,
    fun g hg => (hD g hg).2.2.2.2.2.2⟩

/-- The entry cut of an accepted function. -/
theorem entryCut_of {sigs : Slice (U32 × U32)} {g : Nat} {d : CutFnData}
    (hd : d.Accepts low .LinuxX86_64 mach' certs sigs g) (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) : ∃ e, EntryCut (cutCtxOf E p t g d) e := by
  obtain ⟨hf, e, he, hz, hb, hk, hok⟩ := BeamcProofs.CertCheck.BootAccept.checkMach_entry hd.listed
  exact ⟨e, hf, he, fun _ => hb, fun _ => hz, hk, fun _ => hok⟩

/-- The producer's label table of an accepted function, read at its entry segment's first call. -/
theorem lp_of {sigs : Slice (U32 × U32)} {g : Nat} {d : CutFnData}
    (hd : d.Accepts low .LinuxX86_64 mach' certs sigs g) {E : CutEnv World} {p : BeamcCore.Opt.ssa.SsaProgram}
    {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {w : SegCalls}
    (hW : CallsOf (cutCtxOf E p t g d) .LinuxX86_64 w) : LP w.mf w.p0.label_pos := by
  obtain ⟨-, hlen, -⟩ := checkMachListed_meta hd.listed
  obtain ⟨-, e, he, -⟩ := BeamcProofs.CertCheck.BootAccept.checkMach_entry hd.listed
  have h0 : (0#usize : Usize).val < (cutCtxOf E p t g d).segs.val.length := by
    show 0 < d.segs.val.length
    omega
  obtain ⟨_, -, hs⟩ := hW.start
  obtain ⟨_, _, c0, -, -, -, hc, -⟩ := hs 0#usize h0
  obtain ⟨h1, r⟩ := (hW.inv 0#usize h0).lp _ _ hc
  rw [← r.labelPos]
  exact h1

/-! ## `ProgStat` -/

/-- **What the composition still asks of each accepted function**, by row (see the file's header). -/
structure FnOwes (E : CutEnv World) (p : BeamcCore.Opt.ssa.SsaProgram)
    (t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable) (g : Nat) (d : CutFnData) : Prop where
  ver : BeamcProofs.Opt.Preserve.VerifiedFacts d.lf.ssa
  /-- EXC-RAW (`raw_flow_ok`). -/
  raw : BeamcProofs.SsaSym.Ext.RawFlow d.lf.ssa
  fits : BeamcProofs.Opt.FullPassSound.Gvn.instructionCount d.lf.ssa.blocks.val < 2 ^ 32
  /-- One returned term (WHOLE-STACK; `CutRetTypes.wprog_ret`, #2306). -/
  ret : (cutCtxOf E p t g d).f.ret_types.val = [.Term]
  link : (cutCtxOf E p t g d).LinkOk
  lits : (cutCtxOf E p t g d).LitFacts
  /-- LITS-IN's premise: every literal the code takes the address of has one. -/
  takes : ∀ n, BeamcProofs.RouteB.Checker.LitLeaves.TakesLit d.mf n → (E.litAddr n.val).isSome = true
  stat : ∀ Es : Env, EnvTyped (cutCtxOf E p t g d).f Es → Es.literal = (cutCtxOf E p t g d).link.literal →
    (cutCtxOf E p t g d).SrcNames Es → Statics (cutCtxOf E p t g d) Es

variable {sigs : Slice (U32 × U32)} {E : CutEnv World} {p : BeamcCore.Opt.ssa.SsaProgram}
  {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {D : Nat → CutFnData} {W : Nat → SegCalls}
  {rd : RunData}

/-- The program's function `g` is the lowered one. -/
theorem row_of (A : ProgData low mach' certs sigs E p t D W)
    (hp : p.functions.val = low.functions.val.map (·.ssa)) {g : Nat} (hg : g < mach'.functions.val.length) :
    p.functions.val[g]? = some (D g).lf.ssa := by
  rw [hp, List.getElem?_map, (A.acc g hg).lf]
  rfl

/-- The program link's callee of an id is the function at that index. -/
theorem callee_row {f : BeamcCore.Opt.ssa.FuncId} {cf : BeamcCore.Opt.ssa.SsaFunction} {pc : Nat}
    (h : (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p).callee f = some (cf, pc)) :
    p.functions.val[f.val]? = some cf := by
  have h : callee p f = some (cf, pc) := h
  unfold callee at h
  obtain ⟨g, hr, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h
  · obtain ⟨b, -, e⟩ := Option.bind_eq_some_iff.mp h
    have e : some (g, b) = some (cf, pc) := e
    cases e
    exact hr

/-- **A callee of the program link** is a function of the program: `Callees`. -/
theorem callees_of (len : low.functions.val.length = mach'.functions.val.length)
    (cnt : mach'.functions.val.length ≤ 2 ^ 32 - 25) (L : LinkedX86 E mach')
    (A : ProgData low mach' certs sigs E p t D W) (hp : p.functions.val = low.functions.val.map (·.ssa))
    (ids : Opt.FullPassSound.Gvn.FunctionIds p)
    (wf : ∀ (g : Nat) (f : BeamcCore.Opt.ssa.SsaFunction), p.functions.val[g]? = some f →
      BeamcProofs.SsaSym.WfTyped (sigsOf p) f)
    (owes : ∀ g, g < mach'.functions.val.length → FnOwes E p t g (D g))
    (exports : ∀ m n a id cf pc,
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink p t).exportId m n a = some id →
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink p t).callee id = some (cf, pc) →
      E.code.exports m n a = .function pc ∧ E.runtime.isApply m n a = false) (g : Nat) :
    Callees (wprog E p t mach'.functions.val.length D W rd) abiReal (sigsOf p) g where
  self := rfl
  fn f cf pc h := by
    have h : (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink (funIndex := none) p).callee f = some (cf, pc) := h
    have row := callee_row h
    have hlt : f.val < mach'.functions.val.length := by
      have h1 := (List.getElem?_eq_some_iff.mp row).1
      rw [hp, List.length_map, len] at h1
      exact h1
    have row' := row_of A hp hlt
    obtain rfl : cf = (D f.val).lf.ssa := Option.some.inj (row.symm.trans row')
    have hfe : (D f.val).lf.ssa.id = f := UScalar.eq_of_val_eq (ids _ _ row')
    have hb := (baseOf_spec ids row').1
    rw [hfe, h] at hb
    obtain ⟨unpack, exportOf, htbl⟩ := L.tbl
    have O := owes f.val hlt
    refine ⟨hlt, ?_, rfl, congrArg Prod.snd (Option.some.inj hb), entryCutOf_spec (entryCut_of (A.acc _ hlt) E p t),
      entryAbiCtx_cutCtxOf (A.acc _ hlt) E p t O.ver O.fits
        ((congrArg (·.cArgs) L.arch).trans (cArgs_archOf .LinuxX86_64)) O.raw,
      wf _ _ row', ?_, ?_⟩
    · show E.tbl.thunkOf f.val = none
      rw [htbl]
      exact reserved_none (by omega)
    · show (p.functions.val[f.val]?).map _ = _
      rw [row']
      rfl
    · show (p.functions.val[f.val]?).map _ = _
      rw [row']
      rfl
  export_ := exports

/-- **Every function of an accepted program may be entered by its x-entry**: its stub loads the function's parameters.
-/
theorem enterable_of (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach')
    (A : ProgData low mach' certs sigs E p t D W) (hp : p.functions.val = low.functions.val.map (·.ssa))
    (wf : ∀ (g : Nat) (f : BeamcCore.Opt.ssa.SsaFunction), p.functions.val[g]? = some f →
      BeamcProofs.SsaSym.WfTyped (sigsOf p) f) {g : Nat} (hg : g < mach'.functions.val.length)
    (O : FnOwes E p t g (D g)) :
    EnterArm.Enterable (wprog E p t mach'.functions.val.length D W rd) abiReal (sigsOf p) g := by
  have hd := A.acc g hg
  have ab := entryAbiCtx_cutCtxOf hd E p t O.ver O.fits
    ((congrArg (·.cArgs) L.arch).trans (cArgs_archOf .LinuxX86_64)) O.raw
  have ty : BeamcProofs.SsaSym.WfTyped (sigsOf p) (cutCtxOf E p t g (D g)).f := wf _ _ (row_of A hp hg)
  -- the entry block's parameters are the function's
  have len : (entryOf (D g).lf.ssa).length = (cutCtxOf E p t g (D g)).f.param_types.val.length := by
    obtain ⟨⟨blk, hblk, tys⟩, -⟩ := id ty
    obtain ⟨b0, hb0, hps⟩ := ab.block0
    rw [hblk] at hb0
    cases hb0
    rw [← tys.length_eq, hps]
    rfl
  have count : (D g).nparams.val = (cutCtxOf E p t g (D g)).f.param_types.val.length :=
    (entryOf_length hd.nparams).symm.trans len
  refine ⟨entryCutOf_spec (entryCut_of hd E p t), ab, ty, ?_, ?_⟩
  · obtain ⟨lf, mf, np, hlf, hmf, hnp, e⟩ := CutNparams.sameCount_of_cut h hg
    rw [hd.lf] at hlf
    cases hlf
    rw [hd.nparams] at hnp
    cases Result.ok_injective hnp
    refine (L.nparams g).trans ?_
    rw [hmf]
    exact e.trans count
  · have fit := cut_args_fit_le hd.fit
    rw [count] at fit
    show _ ≤ E.arch.cArgs.length + 16
    rw [(congrArg (·.cArgs) L.arch).trans (cArgs_archOf .LinuxX86_64)]
    exact fit

/-- **`ProgStat` of an accepted program** on x86-64. `row` is any summary row of a compiled callee. -/
theorem progStat_of (h : certcheck_mach.path_check.check_program_cut low .LinuxX86_64 mach' certs =
      ok (k, opt_verify.VALID)) (L : LinkedX86 E mach')
    (A : ProgData low mach' certs sigs E p t D W) (hp : p.functions.val = low.functions.val.map (·.ssa))
    (ids : Opt.FullPassSound.Gvn.FunctionIds p)
    (wf : ∀ (g : Nat) (f : BeamcCore.Opt.ssa.SsaFunction), p.functions.val[g]? = some f →
      BeamcProofs.SsaSym.WfTyped (sigsOf p) f)
    (owes : ∀ g, g < mach'.functions.val.length → FnOwes E p t g (D g))
    (exports : ∀ m n a id cf pc,
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink p t).exportId m n a = some id →
      (BeamcProofs.Opt.Extracted.CoreToFullSsa.programLink p t).callee id = some (cf, pc) →
      E.code.exports m n a = .function pc ∧ E.runtime.isApply m n a = false)
    {row : MachEv.AbiRow} (hr : CalleeRow row) :
    ProgStat (wprog E p t mach'.functions.val.length D W rd) abiReal row (sigsOf p) := by
  have st := progStruct_of_cut h
  obtain ⟨lt, len, -⟩ := CutHeader.cut_header_of_cut h rfl
  -- CUT-NRETS: the signature table's result counts are the selected functions', the header's check their sources'
  have tie : ∀ (f np nr : U32) rs, sigs.val[f.val]? = some (np, nr) → (sigsOf p).rets f = some rs →
      nr.val = rs.length := by
    intro f np nr rs h1 h2
    obtain ⟨mf, hmf, rfl⟩ := A.nrets f.val np nr h1
    obtain ⟨hlt, hm⟩ := List.getElem?_eq_some_iff.mp hmf
    have hl : f.val < low.functions.val.length := by omega
    have h2 : (p.functions.val[f.val]?).map (·.ret_types.val) = some rs := h2
    rw [hp, List.getElem?_map, List.getElem?_eq_getElem hl] at h2
    have h2 : (low.functions.val[f.val]).ssa.ret_types.val = rs := Option.some.inj h2
    rw [← h2, ← hm]
    exact CutHeader.cut_nrets_of_cut h rfl f.val hlt hl
  have cnt : mach'.functions.val.length ≤ 2 ^ 32 - 25 := by omega
  have fc := frameCert_of st L
  obtain ⟨unpack, exportOf, htbl⟩ := L.tbl
  have ha : (wprog E p t mach'.functions.val.length D W rd).arch = MachEv.Arch.x86 := L.arch
  have ht : (wprog E p t mach'.functions.val.length D W rd).tbl =
      MachEv.abiTable (wprog E p t mach'.functions.val.length D W rd).arch reservedThunk unpack exportOf := by
    rw [ha]
    exact htbl
  have code : ∀ g, g < mach'.functions.val.length →
      E.prog.funcs[g]? = some (W g).mf.ops.val := by
    intro g hg
    rw [A.mf g hg]
    exact ops_of L (A.acc g hg).mf
  have all : ∀ g ops, E.prog.funcs[g]? = some ops → g < mach'.functions.val.length := (progIn_of L).funcs
  have lab : ∀ g, g < mach'.functions.val.length →
      LabelsBelow (W g).mf ∧ BeamcProofs.Sim.F0.LabelsUnique (W g).mf.ops.val := by
    intro g hg
    rw [A.mf g hg]
    exact labels_of st (A.acc g hg).mf
  have csrs : ∀ r ∈ MachEv.Arch.x86.csrs, r ∈ ([3, 5, 12] : List Nat) ∧ r ≠ MachEv.Arch.x86.retReg := by
    intro r hr
    simp only [MachEv.Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    omega
  have hoff : ∀ i, i < 16 → abiReal.ctxOff (.xReg i) = BeamcProofs.CertCheck.CutArgLoc.ctxOffXRegs + 8 * i :=
    fun i _ => rfl
  exact {
    facts := fun g hg => CutNoTrap.fnFacts_of (A.acc g hg) E p t rfl rfl rfl (A.calls g hg)
      (code g hg) (owes g hg).link (owes g hg).lits (owes g hg).takes (owes g hg).stat
    fn := fun g hg => fnStat_of (A.acc g hg) E p t L.arch wf ids (row_of A hp hg) ha rfl rfl
      (fun q s hs => by
        show segOf _ q = s
        have hs' : (cutCtxOf E p t g (D g)).segs.val[q.shape.startCut]? = some s := hs
        unfold segOf
        rw [hs']
        rfl)
      (A.calls g hg) (A.arF g hg) (A.dom g hg) (code g hg) (lab g hg).1 (lab g hg).2
      ((L.mask g).trans (by rw [(A.acc g hg).mf]; rfl)) (owes g hg).link (owes g hg).lits (owes g hg).stat (owes g hg).ver.blocks
      (callees_of len cnt L A hp ids wf owes exports g)
      (fun f np nr rs h1 h2 => tie f np nr rs (by rw [← A.sigs g hg]; exact h1) h2)
    shared := wprog_shared
    trace := wprog_trace
    unw := wprog_unw
    arch := by rw [ha]; exact unwArch_x86 _
    prod := {
      ops := fun g ops hops => Option.some.inj (hops.symm.trans (code g (all g ops hops)))
      cret := fun g => by rw [ha]; exact A.cret g
      next := fun c hc => by
        rw [ht]
        rcases hc with rfl | rfl | rfl <;> rfl
      tramp := fun g ops hops =>
        let hg := all g ops hops
        ⟨lp_of (A.acc g hg) (A.calls g hg), (lab g hg).1, (lab g hg).2, fun r hr => by
          obtain ⟨ri, hri, hregs⟩ := (A.calls g hg).ri
          simp only [mach.reg_info, BeamcCore.Mach.mach.reg_info, Result.ok.injEq] at hri
          subst hri
          unfold mach_verify.segprod.regs_of at hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨v3, h3, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          obtain ⟨_, -, hregs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hregs
          have e := Result.ok_injective hregs
          rw [← e] at hr
          have hrets : v3.val = [0#u8, 2#u8, 1#u8, 6#u8, 7#u8, 8#u8] := by
            have := alloc.vec.Vec.from_slice_spec (by simp [beamc_core.mach.X86_REGS, beamc_core.mach.X86_RETS]) h3
            exact this
          have h0 : v3.val[0]? = some 0#u8 := by rw [hrets]; rfl
          rw [h0] at hr
          cases Option.some.inj hr
          rw [ha]; rfl⟩ }
    keep := by rw [ht]; exact MacroEnds.rowKeepsNoExit_abiTable
    exc := exc_abiReal
    exc0 := rfl
    thunk := fun f hf => by rw [ht]; exact thunk_packed hf
    uniq := fun f hf => packed_uniq (by rw [ht] at hf; exact hf)
    tbl := ⟨_, _, _, ht⟩
    ret := by
      refine ⟨hr, ?_, ?_, ?_, ?_, ?_, Pending.noRestart ht, ?_⟩ <;> rw [ha]
      · exact Callee.saveLayout_x86
      · exact fc
      · exact Callee.retKeeps_x86
      · simp [MachEv.Arch.x86]
      · simp [MachEv.Arch.x86]
      · exact csrs
    tail := by
      refine ⟨?_, ?_, ?_, ?_, hoff, ?_⟩ <;> rw [ha]
      · exact fc
      · exact CalleeRun.callKeeps_x86
      · simp [MachEv.Arch.x86]
      · intro r _; simp [MachEv.Arch.x86]
      · exact csrs
    call := by
      refine ⟨?_, ?_, ?_, ?_, ?_, hoff, ?_⟩
      · rw [ha]; exact Callee.saveLayout_x86
      · rw [ha]; exact fc
      · rw [ha]; exact CalleeRun.callKeeps_x86
      · rw [ha]; exact fun _ => rfl
      · rw [ha]
        intro r hr
        refine ⟨by simp [MachEv.Arch.x86], ?_, by simp [MachEv.Arch.x86]⟩
        simp only [MachEv.Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
        omega
      · exact Nat.le_refl 16
    xret := L.xret
    all := all
    enter := fun g hg => enterable_of h L A hp wf hg (owes g hg)
    xabi := ⟨Nat.le_refl 16, by
      rw [ha]
      intro r hr
      simp only [MachEv.Arch.x86, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
      omega⟩
    lp := fun g hg => lp_of (A.acc g hg) (A.calls g hg)
    below := fun g hg => (lab g hg).1
    rets := fun g hg => (owes g hg).ret
    traceNil := fun _ _ _ => rfl }

end

end BeamcProofs.Top.CutProg
