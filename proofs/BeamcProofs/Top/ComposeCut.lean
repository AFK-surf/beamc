import BeamcProofs.Top.ComposeX86Narrow
import BeamcProofs.Top.NativeStmtCutX86

/-!
# `Stmt.composeCut` from its named rows (`CUT-COMPOSE`, LV; rebased and wired by P2)

`Stmt.composeCut` (`Top/CutStmt.lean`) is `Stmt.compose` at a CUT run: the backend composes into a
native simulation. As on the certified build (`compose_all` / `compose_x86_first`), it is two hops:

* **the native hop** (`CUT-NATIVE`): `nativeMachEv_x86_cut`, from the selected program's structural
  facts (`hsel`: `CUT-STRUCT-UNCHECKED`, `CUT-HEAP-BUMP`; the parameter count is proved, `CutNparams`)
  and the guard along the runs from a boot state (`hguard`: `CUT-P-GUARD`, which gives `CUT-AHEAD`);
* **the selection hop** (`CUT-SELHOP`): `MachSimAtBoot` at every instance of a CUT run, under the
  first hop's guard `GuardHopLC` (`GuardLC` is false at the `CallInd` of a T8 call, which the cut
  checker accepts). On the certified build it is `machSimAtBoot_glc` (F0); on the CUT build it is
  Route B's whole-program composition from `CompileSpec.cutChecked`.

`composeCut_of` proves `Stmt.composeCut` from these three premises, each a named row of
`scoreboard/CUT_COMPOSE_PREMISES.jsonl`. `hsel` quantifies over every CUT run, and `SelStructX86.pinned`
is false for a run containing a function that bumps the heap register (they occur on hello88): so
**`composeCut_of` cannot be applied until `CUT-HEAP-BUMP` relaxes that field**.
-/

namespace BeamcProofs.Top.ComposeX86

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top BeamcProofs.Top.General

/-- **`Stmt.composeCut` from its three named rows** (see the module doc). -/
theorem composeCut_of
    (hsel : ∀ (prod : Production) (raw : List (Slice Std.U8))
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
      CertifiedRunCut prod raw .LinuxX86_64 witness st img → SelStructX86 st.mach)
    (hguard : ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
      (model : NativeModel (X86StOf obj.text obj.relocs) World)
      (funs : FunSignatures) (bootRet : BitVec 64) (literals : Mem),
      CertifiedRunCut prod raw .LinuxX86_64 witness st img →
      LoadsImageX86 model funs bootRet literals → DriverAgrees obj img → model.Coherent →
      GuardRunsX86 obj model st bootRet literals)
    (hselhop : ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
      (model : NativeModel (X86StOf obj.text obj.relocs) World)
      (funs : FunSignatures) (bootRet : BitVec 64) (literals : Mem),
      CertifiedRunCut prod raw .LinuxX86_64 witness st img →
      ∀ (parts : BackendParts (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text)
        model x86Block st img obj (linkExternal model.link)),
      LoadsImageX86 model funs bootRet literals → DriverAgrees obj img → model.Coherent →
      ∀ i : MachEvInst, InstanceOf .LinuxX86_64 st img i → i.prog.entryRet = bootRet →
        ProgOfImage i.arch obj literals bootRet i.prog (i.tbl World) → LitSees st i.prog →
        MachSimAtBoot i (GuardHopLC i.arch i.abi i.prog (i.tbl World) (objRows i.arch obj)) st
          model.runtime parts.lowered) :
    Stmt.composeCut := by
  intro World prod raw witness st img obj model funs bootRet literals run parts env agrees coherent
  obtain ⟨i, inst, ret, -, progOf, litSees, outer, boot, local_⟩ :=
    nativeMachEv_x86_cut run (hsel prod raw witness st img run)
      (hguard World prod raw witness st img obj model funs bootRet literals run env agrees coherent)
      agrees env.booting env.marks env.thunkReturn env.arrivals
  exact backendSim_of_hops i outer
    (fun call process native booted point entry safe =>
      boot call process native booted parts.lowered point parts.lowLinks entry safe)
    local_
    (hselhop World prod raw witness st img obj model funs bootRet literals run parts env agrees
      coherent i inst ret progOf litSees)
    (by
      rw [BeamcProofs.Sim.MachEv.Prog.f0Adm_eq_link (names := model.link.names)
        (fun n => by rw [env.loads]; exact progOf.atomName n)]
      exact env.arrivals)

end BeamcProofs.Top.ComposeX86
