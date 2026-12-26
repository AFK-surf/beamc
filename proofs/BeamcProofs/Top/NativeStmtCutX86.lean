import BeamcProofs.Top.NativeStmtX86
import BeamcProofs.Top.CutStmt
import BeamcProofs.Top.CutNparams
import BeamcProofs.Top.LitKindsCut
import BeamcProofs.Top.LitTables
import BeamcProofs.Top.LitAddr
import BeamcProofs.Top.LitSees
import BeamcProofs.RouteB.Checker.CutGuardOf

/-!
# The x86-64 native hop on the CUT build (`CUT-NATIVE`, LV; rebased and wired by P2)

The CUT build (`cutMode`) does not run the strict linear checker, so the native hop's inputs that the
certified build reads off it come from elsewhere (`nativeMachEv_x86_enc` takes them as interfaces).

Proved here from the run's own check (`CompileSpec.cutChecked`, `check_program_cut`):

* `SelFactsX86.nparams`: at most 256 parameters (`CutNparams.nparams_le_max_of_compileSpec`);
* `LitKindsX86`: an accepted program names only literals of admitted kinds (`litKinds_of_cut`, `literal_lea_ok`
  under `CUT_LITERAL_LEA`);
* `LitSeesOfRun` and `LitPtrOfRun`: from the run's own literal checks and the loader's clauses, whatever literals the
  code names (`LitSees.litAt_of_spec`).

The premises:

* `sel : SelStructX86 st.mach`: the other structural facts, proved at every CUT run from the common
  structural check both modes call (`selStructX86_of_run`, `Top/SelStructCut.lean`). Its field `pinned` asks only that
  no local op write SP or `ctx` (`pinnedX86Cut`).
* `guard : GuardRunsX86 …`: the first hop's guard along the runs from every boot state
  (`CUT-P-GUARD`; K2's `CutGuard.GuardRuns`). It gives the boot guard `AheadX86`
  (`aheadX86_of_guardRuns`), what was `CUT-AHEAD`.
* `heapAhead : HeapAheadX86 …`: along every `MachEv` path from a boot state, each local step keeps the
  heap register or leaves it between `youngLo` and the `ctx` heap limit (`CUT-HEAP-BUMP`). A CUT program bumps the
  register after an inline allocation, which the cut checker accepts only within the room the heap
  check gave (`certcheck_mach::heap_bump_ok`).
* `litRun : LitSeesOfRun …`: the literals' values, which `composeCut_of` supplies by `litSeesOfRun_of_cut`.

The conclusion is under `GuardHopLC`, not the headline's `GuardLC`: `GuardLC` is false at the T8
call's `CallInd`, which the cut checker accepts. `thunks` has the certified theorem's text, but on a
CUT object it trusts runtime rows the strict route never reaches (measured: `tools/machev-probe/cutrt.md`).
-/

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Verify
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BootEntered
open BeamcProofs.Top

/-- `LitKindsX86` of a CUT run (`litKinds_of_cut` at `CompileSpec.cutChecked`). -/
theorem litKinds_of_cutRun {prod : Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    (run : CertifiedRunCut prod raw .LinuxX86_64 witness st img) : LitKindsX86 st := by
  obtain ⟨_, -, fi, code, h, hv⟩ := run.cutChecked
  have e : code = BeamcCore.CertCheck.opt_verify.VALID := by
    have e1 : code = BeamcCore.Orch.opt_verify.VALID := by simpa using hv
    rw [e1]
    first
    | rfl
    | (unfold BeamcCore.Orch.opt_verify.VALID BeamcCore.CertCheck.opt_verify.VALID <;> rfl)
  subst e
  obtain ⟨_, _, _, cs, -, -⟩ := run
  exact litKinds_of_cut h (LitTables.lower_literals cs.lowered)

section
variable {World : Type} {obj : Image} {model : NativeModel (X86StOf obj.text obj.relocs) World} {prod : Production}
  {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
  {literals : ConstArea}

/-- **`LitSeesOfRun` of a CUT run** (`LitSees.litSees_of_spec` at `cutMode`). -/
theorem litSeesOfRun_of_cut (run : CertifiedRunCut prod raw .LinuxX86_64 witness st img) (agrees : DriverAgrees obj img)
    (linkData : model.LinkData obj)
    (loaded : ∀ v, obj.litProg = some v → LitValue.LitAreaLoaded model.link v literals) :
    LitSeesOfRun st model.link.dataAddr literals := by
  obtain ⟨_, _, _, cs, -, finished⟩ := run
  exact LitSees.litSees_of_spec certified_cutMode cs finished agrees linkData loaded

/-- **`LitPtrOfRun` of a CUT run** (`LitSees.litAt_of_spec` at `cutMode`). -/
theorem litPtrOfRun_of_cut (run : CertifiedRunCut prod raw .LinuxX86_64 witness st img) (agrees : DriverAgrees obj img)
    (linkData : model.LinkData obj)
    (loaded : ∀ v, obj.litProg = some v → LitValue.LitAreaLoaded model.link v literals) :
    LitPtrOfRun st model.link.dataAddr := by
  obtain ⟨_, _, _, cs, -, finished⟩ := run
  rintro n a ⟨⟨g, f, k, d, hf, hop⟩, kinds⟩ ha
  obtain ⟨a', ha', ptr, -⟩ :=
    LitSees.litAt_of_spec certified_cutMode cs finished agrees linkData loaded g f hf k d n hop kinds
  rw [ha] at ha'
  cases ha'
  exact ptr

end

/-- **The selected program's facts of a CUT run**: the parameter count from `check_program_cut`, the
rest `SelStructX86`, which every CUT run gives (`selStructX86_of_run`, `Top/SelStructCut.lean`). -/
theorem selFactsX86_of_cut {prod : Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    (run : CertifiedRunCut prod raw .LinuxX86_64 witness st img) (sel : SelStructX86 st.mach) :
    SelFactsX86 st.mach := by
  obtain ⟨_, _, _, cs, -, -⟩ := run
  exact ⟨sel, CutNparams.nparams_le_max_of_compileSpec cs certified_cutMode cutSwitch_cutMode⟩

/-- **The guard along the runs from every boot state** of an exported call of the selected program
whose source is safe, at every finished encoding (`EncodedRunX86`; `CUT-P-GUARD`): K2's `GuardRuns` at `instX86`, over
the object's stack-map rows. `Pr`: the processes it is asked of, as in `HeapAheadX86`. -/
def GuardRunsX86 {World : Type} (obj : Image)
    (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (st : Stages) (bootRet : BitVec 64) (literals : ConstArea) (Pr : Process World → Prop) : Prop :=
  ∀ (final out : encode.CompiledProgram) (w : encode.EncodeWitness) sites steps rets,
    EncodedRunX86 World obj st bootRet literals model.link.dataAddr final out w sites steps rets →
    ∀ call process s0 (lowered : FullSsa.Program) point, Pr process →
      Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
        (linkExternal model.link) (some st.funIndex) = some lowered →
      call.entry lowered = some point →
      SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      MachBoot (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
        model.link.dataAddr) st call process s0 →
      RouteB.Checker.CutGuard.GuardRuns Arch.x86 Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
          model.link.dataAddr).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
          model.link.dataAddr).tbl World)
        (objRows Arch.x86 obj) model.runtime s0

/-- Fewer processes ask less. -/
theorem GuardRunsX86.mono {World : Type} {obj : Image} {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {st : Stages} {bootRet : BitVec 64} {literals : ConstArea} {Pr Pr' : Process World → Prop}
    (h : GuardRunsX86 obj model st bootRet literals Pr) (fewer : ∀ process, Pr' process → Pr process) :
    GuardRunsX86 obj model st bootRet literals Pr' :=
  fun final out w sites steps rets enc call process s0 lowered point pr =>
    h final out w sites steps rets enc call process s0 lowered point (fewer process pr)

/-- **The boot guard from the guard along the runs** (`CUT-AHEAD`): a state a `MachEv` path from the
boot state ends in is reachable from it. -/
theorem aheadX86_of_guardRuns {World : Type} {obj : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {st : Stages} {bootRet : BitVec 64} {literals : ConstArea} {Pr : Process World → Prop}
    (guard : GuardRunsX86 obj model st bootRet literals Pr) :
    AheadX86 obj model st bootRet literals Pr :=
  fun final out w sites steps rets enc call process s0 lowered point pr built entered safe boot k tr
      m' path =>
    (guard final out w sites steps rets enc call process s0 lowered point pr built entered safe boot m'
      ⟨k, tr, path⟩).1.1

/-- **The x86-64 native hop from a CUT run** (`CUT-NATIVE`), given the selected program's structural
facts (proved at every CUT run), the guard and the heap register's bound along its runs (named premises,
see the module doc). It hands out its instance, `instX86` at the validated encoding. -/
theorem nativeMachEv_x86_cut {World : Type} {obj : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World} {prod : Production}
    {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages}
    {img : Image} {funs : FunSignatures} {bootRet : BitVec 64} {literals : ConstArea}
    (run : CertifiedRunCut prod raw .LinuxX86_64 witness st img)
    (sel : SelStructX86 st.mach) {Pr : Process World → Prop}
    (guard : GuardRunsX86 obj model st bootRet literals Pr) (heapAhead : HeapAheadX86 obj model st bootRet literals Pr)
    (booted : ∀ call process native, model.boot obj call process native → Pr process)
    (agrees : DriverAgrees obj img)
    (boots : model.BootsAtExports (x86RedsBackend obj.text).pc x86BootRet funs bootRet
      (fun _ args process s =>
        BootEnteredX86 Sim.F0.AbiWitness.abiReal literals args process s)
      obj.text.length)
    (marks : model.MarksRuntime x86View (RelocAtX86 obj.relocs) Arch.x86 Sim.F0.AbiWitness.abiReal
      literals obj.text.length bootRet.toNat)
    (thunks : ∀ (prog : Prog) (tbl : AbiTable World), ProgOfImage Arch.x86 obj literals bootRet prog tbl →
      ThunkReturnX86 obj.text obj.relocs model.link.dataAddr model.abi model.runtime (x86RedsBackend obj.text)
        obj.redsSites Sim.F0.AbiWitness.abiReal prog tbl OpFactsX86Cert.x86CalleeSym x86Scratch
        (objRows Arch.x86 obj))
    (litRun : LitSeesOfRun st model.link.dataAddr literals)
    (arr : model.runtime.ArrivalsOk (BeamcProofs.Sim.MachEv.linkF0Adm model.link.names)) :
    ∃ (final out : encode.CompiledProgram) (w : encode.EncodeWitness), ∃ sites steps rets,
      EncodedRunX86 World obj st bootRet literals model.link.dataAddr final out w sites steps rets ∧
      NativeMachEvConclFor (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model
        .LinuxX86_64 st img obj bootRet literals
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr)
        (fun i => GuardHopLC i.arch i.abi i.prog (i.tbl World) (objRows i.arch obj))
        (StartX86 (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr)
          model.runtime literals bootRet) :=
  nativeMachEv_x86_enc certified_cutMode run (selFactsX86_of_cut run sel) (litKinds_of_cutRun run)
    (aheadX86_of_guardRuns guard) heapAhead booted agrees boots marks thunks
    litRun arr

end BeamcProofs.Top.General
