import BeamcProofs.Top.ComposeX86Narrow
import BeamcProofs.Top.NativeStmtCutX86
import BeamcProofs.Top.SelStructCut

/-!
# `Stmt.composeCut` from its named rows (`CUT-COMPOSE`, LV; rebased and wired by P2)

`Stmt.composeCut` (`Top/CutStmt.lean`) is `Stmt.compose` at a CUT run: the backend composes into a
native simulation. As on the certified build (`compose_all` / `compose_x86_first`), it is two hops:

* **the native hop** (`CUT-NATIVE`): `nativeMachEv_x86_cut`, from the selected program's structural
  facts (proved: `selStructX86_of_run`, and `CutNparams` for the parameter count), the guard along
  the runs from a boot state (`hguard`: `CUT-P-GUARD`, which gives `CUT-AHEAD`) and the heap
  register's bound along them (`hheap`: `CUT-HEAP-BUMP`);
* **the selection hop** (`CUT-SELHOP`): `MachSimAtBootOf` at every finished encoding of a CUT run (`SelHopX86`: the
  native hop's instance is `instX86` at one), for the processes the model boots, under the first hop's guard
  `GuardHopLC` (`GuardLC` is false at the `CallInd` of a T8 call, which the cut checker accepts). On the certified
  build it is `machSimAtBoot_glc` (F0); on the CUT build it is Route B's whole-program composition from
  `CompileSpec.cutChecked` (`CutSelHop.selHopX86_cut`).

`composeCut_of` proves `Stmt.composeCut` from these three premises, each once a named row of
`scoreboard/CUT_COMPOSE_PREMISES.jsonl`. All three are proved at every CUT run (`CutHeapRow.lean`, `CutSelHop.lean`),
so `Stmt.composeCut` is (`composeCut_all`, `CutSelHop.lean`). Each may use
`FetchCommuteAtBoot model` (R-RT-FETCH-COMMUTE at the pid of each process the model boots), a premise of
`Stmt.composeCut`.
-/

namespace BeamcProofs.Top.ComposeX86

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top BeamcProofs.Top.General

/-- **`CUT-SELHOP`**: the selection hop at every finished encoding (`EncodedRunX86`), as `GuardRunsX86` and
`HeapAheadX86` are asked: the native hop's instance is `instX86` at one (`nativeMachEv_x86_cut`). `Pr`: the
processes it is asked of. -/
def SelHopX86 {World : Type} (obj : Image) (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (st : Stages) (bootRet : BitVec 64) (literals : ConstArea) (lowered : FullSsa.Program)
    (Pr : Process World → Prop) : Prop :=
  ∀ (final out : BeamcCore.Verify.encode.CompiledProgram) (w : BeamcCore.Verify.encode.EncodeWitness)
    sites steps rets, EncodedRunX86 World obj st bootRet literals model.link.dataAddr final out w sites steps rets →
    MachSimAtBootOf (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
        model.link.dataAddr)
      (GuardHopLC Arch.x86 Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
          model.link.dataAddr).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj)
          model.link.dataAddr).tbl World)
        (objRows Arch.x86 obj)) st model.runtime lowered Pr

/-- **`Stmt.composeCut` from its named rows** (see the module doc). -/
theorem composeCut_of
    (hguard : ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
      (model : NativeModel (X86StOf obj.text obj.relocs) World)
      (funs : FunSignatures) (bootRet : BitVec 64) (literals : ConstArea),
      CertifiedRunCut prod raw .LinuxX86_64 witness st img →
      LoadsImageX86 model funs bootRet literals → DriverAgrees obj img → model.Coherent →
      FetchCommuteAtBoot model →
      GuardRunsX86 obj model st bootRet literals fun process => ∃ call native, model.boot obj call process native)
    (hheap : ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
      (model : NativeModel (X86StOf obj.text obj.relocs) World)
      (funs : FunSignatures) (bootRet : BitVec 64) (literals : ConstArea),
      CertifiedRunCut prod raw .LinuxX86_64 witness st img →
      LoadsImageX86 model funs bootRet literals → DriverAgrees obj img → model.Coherent →
      FetchCommuteAtBoot model →
      HeapAheadX86 obj model st bootRet literals fun process => ∃ call native, model.boot obj call process native)
    (hselhop : ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
      (model : NativeModel (X86StOf obj.text obj.relocs) World)
      (funs : FunSignatures) (bootRet : BitVec 64) (literals : ConstArea),
      CertifiedRunCut prod raw .LinuxX86_64 witness st img →
      ∀ (parts : BackendParts (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text)
        model x86Block st img obj (linkExternal model.link)),
      LoadsImageX86 model funs bootRet literals → DriverAgrees obj img → model.Coherent →
      FetchCommuteAtBoot model →
      SelHopX86 obj model st bootRet literals parts.lowered fun process =>
        ∃ call native, model.boot obj call process native) :
    Stmt.composeCut := by
  intro World prod raw witness st img obj model funs bootRet literals run parts env agrees coherent law
  obtain ⟨final, out, w, sites, steps, rets, enc, -, -, -, progOf, -, outer, boot, -, local_, -⟩ :=
    nativeMachEv_x86_cut run (selStructX86_of_run run)
      (hguard World prod raw witness st img obj model funs bootRet literals run env agrees coherent law)
      (hheap World prod raw witness st img obj model funs bootRet literals run env agrees coherent law)
      (fun call _ native b => ⟨call, native, b⟩)
      agrees env.booting env.marks env.thunkReturn
      (litSeesOfRun_of_cut run agrees env.linkData env.litLoaded) env.arrivals
  exact backendSim_of_hops _ outer
    (fun call process native booted point entry safe =>
      boot call process native booted parts.lowered point parts.lowLinks entry safe)
    local_
    (hselhop World prod raw witness st img obj model funs bootRet literals run parts env agrees
      coherent law final out w sites steps rets enc)
    (fun call _ native b => ⟨call, native, b⟩)
    (by
      rw [BeamcProofs.Sim.MachEv.Prog.f0Adm_eq_link (names := model.link.names)
        (fun n => by rw [env.loads]; exact progOf.atomName n)]
      exact env.arrivals)

end BeamcProofs.Top.ComposeX86
