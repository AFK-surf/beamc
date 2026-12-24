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
* **the selection hop** (`CUT-SELHOP`): `MachSimAtBootOf` at every instance of a CUT run, for the processes
  the model boots, under the first hop's guard `GuardHopLC` (`GuardLC` is false at the `CallInd` of a T8 call, which the cut
  checker accepts). On the certified build it is `machSimAtBoot_glc` (F0); on the CUT build it is
  Route B's whole-program composition from `CompileSpec.cutChecked`.

`composeCut_of` proves `Stmt.composeCut` from these three premises, each a named row of
`scoreboard/CUT_COMPOSE_PREMISES.jsonl`. None is proved for every CUT run yet. Each may use
`FetchCommuteAtBoot model` (R-RT-FETCH-COMMUTE at the pid of each process the model boots), a premise of
`Stmt.composeCut`.
-/

namespace BeamcProofs.Top.ComposeX86

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top BeamcProofs.Top.General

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
      ∀ i : MachEvInst, InstanceOf .LinuxX86_64 st img i → i.prog.entryRet = bootRet →
        ProgOfImage i.arch obj literals bootRet i.prog (i.tbl World) → LitSees st i.prog →
        MachSimAtBootOf i (GuardHopLC i.arch i.abi i.prog (i.tbl World) (objRows i.arch obj)) st
          model.runtime parts.lowered fun process => ∃ call native, model.boot obj call process native) :
    Stmt.composeCut := by
  intro World prod raw witness st img obj model funs bootRet literals run parts env agrees coherent law
  obtain ⟨i, inst, ret, -, progOf, litSees, outer, boot, local_⟩ :=
    nativeMachEv_x86_cut run (selStructX86_of_run run)
      (hguard World prod raw witness st img obj model funs bootRet literals run env agrees coherent law)
      (hheap World prod raw witness st img obj model funs bootRet literals run env agrees coherent law)
      (fun call _ native b => ⟨call, native, b⟩)
      agrees env.booting env.marks env.thunkReturn env.arrivals
  exact backendSim_of_hops i outer
    (fun call process native booted point entry safe =>
      boot call process native booted parts.lowered point parts.lowLinks entry safe)
    local_
    (hselhop World prod raw witness st img obj model funs bootRet literals run parts env agrees
      coherent law i inst ret progOf litSees)
    (fun call _ native b => ⟨call, native, b⟩)
    (by
      rw [BeamcProofs.Sim.MachEv.Prog.f0Adm_eq_link (names := model.link.names)
        (fun n => by rw [env.loads]; exact progOf.atomName n)]
      exact env.arrivals)

end BeamcProofs.Top.ComposeX86
