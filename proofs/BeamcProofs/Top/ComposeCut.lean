import BeamcProofs.Top.ComposeX86Narrow
import BeamcProofs.Top.NativeStmtCutX86

/-!
# `Stmt.composeCut` from its named rows (`CUT-COMPOSE`, LV; Draft)

`Stmt.composeCut` (#1923) is `Stmt.compose` at a CUT run: the backend composes into a native
simulation. As on the certified build (`compose_all` / `compose_x86_first`), it is the two hops:

* **the native hop** (`CUT-NATIVE`, #1931): `nativeMachEv_x86_cut`, from the selected program's
  structural facts (`hsel`: `CUT-STRUCT-UNCHECKED`, `CUT-HEAP-BUMP`, `CUT-NPARAMS`) and the boot guard
  (`hahead`: `CUT-AHEAD`);
* **the selection hop** (`CUT-SELHOP`, LV): `MachSimAtBoot` at every instance of a CUT run, under the
  first hop's guard `GuardLC`. On the certified build it is `machSimAtBoot_glc` (F0); on the CUT build
  it is Route B: #1663's `machSim_cut_run_of` from `CompileSpec.cutChecked` and `CutPremises`, over the
  whole-program instance (each function's `cutChecked X_f`, `X_f` built from `cert.funcs f`,
  `BOOT-FCLINK`; its boot G7's `bootAt_cut`).

`composeCut_of` proves `Stmt.composeCut` from these three premises. `hsel` quantifies over every CUT
run, and as written today `SelFactsX86` is false for a run containing a function that bumps the heap
register or one with 7 or more parameters (both occur on hello88): so **`composeCut_of` cannot be
applied until `CUT-HEAP-BUMP` and `CUT-NPARAMS` relax `SelFactsX86`**. Each premise is a named row of
`SCOPE-CUTSWITCH` (`scoreboard/SCOPE_VERIFY.jsonl`, `RouteB/Checker/RULES.md`), and this theorem is not
Ready while any is open. `CUT-SELHOP` is stated here as `compose_x86_first`'s `mach` input, which
#1663's line supplies once it is on the same base as `Top/`.
-/

namespace BeamcProofs.Top.ComposeX86

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top BeamcProofs.Top.General

/-- **`Stmt.composeCut` from its three named rows** (Draft; see the module doc). -/
theorem composeCut_of
    (hsel : ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image),
      CertifiedRunCut prod raw .LinuxX86_64 witness st img → SelFactsX86 st.mach)
    (hahead : ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
      (model : NativeModel (x86LTSR obj.text obj.relocs).St World)
      (funs : FunSignatures) (bootRet : BitVec 64) (literals : Mem),
      CertifiedRunCut prod raw .LinuxX86_64 witness st img →
      LoadsImageX86 model funs bootRet literals → DriverAgrees obj img →
      AheadX86 obj model st bootRet literals)
    (hselhop : ∀ (World : Type) (prod : Production) (raw : List (Slice Std.U8))
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img obj : Image)
      (model : NativeModel (x86LTSR obj.text obj.relocs).St World)
      (funs : FunSignatures) (bootRet : BitVec 64) (literals : Mem),
      CertifiedRunCut prod raw .LinuxX86_64 witness st img →
      ∀ (parts : BackendParts (x86LTSR obj.text obj.relocs) (x86RedsBackend obj.text) model x86Block
        st img obj (linkExternal model.link)),
      LoadsImageX86 model funs bootRet literals → DriverAgrees obj img → model.Coherent →
      ∀ i : MachEvInst, InstanceOf .LinuxX86_64 st img i → i.prog.entryRet = bootRet →
        ProgOfImage i.arch obj literals bootRet i.prog (i.tbl World) →
        MachSimAtBoot i (GuardLC i.arch i.abi i.prog (i.tbl World) (objRows i.arch obj)) st
          model.runtime parts.lowered) :
    Stmt.composeCut := by
  intro World prod raw witness st img obj model funs bootRet literals run parts env agrees coherent
  obtain ⟨i, inst, ret, -, progOf, outer, boot, local_⟩ :=
    nativeMachEv_x86_cut run (hsel World prod raw witness st img run)
      (hahead World prod raw witness st img obj model funs bootRet literals run env agrees)
      agrees env.booting env.marks env.loads env.otpBifTableN env.thunkReturn
  exact backendSim_of_hops i outer
    (fun call process native booted point entry safe =>
      boot call process native booted parts.lowered point parts.lowLinks entry safe)
    local_
    (hselhop World prod raw witness st img obj model funs bootRet literals run parts env agrees
      coherent i inst ret progOf)

end BeamcProofs.Top.ComposeX86
