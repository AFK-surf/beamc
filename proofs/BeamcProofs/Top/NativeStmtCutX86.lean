import BeamcProofs.Top.NativeStmtX86
import BeamcProofs.Top.CutStmt

/-!
# The x86-64 native hop on the CUT build (`CUT-NATIVE`, LV)

The CUT build (`cutMode`) does not run the strict linear checker, so the native hop's inputs that the
certified build reads off it come from elsewhere: `nativeMachEv_x86_sel` takes them as two
interfaces, and here they are the hop's premises:

* `sf : SelFactsX86 st.mach`: the selected program's structural facts (`CUT-STRUCT-UNCHECKED`, V1b:
  the common structural check `check_func_struct` both modes call, `CUT_STRUCT` = 74; until its
  Lean side `selFactsX86_of_struct` lands, a named premise; `nparams` also carries `CUT-NPARAMS`,
  extra parameters in ctx x words); `pinned` asks only that no local op write SP or `ctx`
  (`pinnedX86Cut`; the cut form of `PINNED-SAFE` V1b plans, `CUT-STRUCT-UNCHECKED`);
* `ahead : AheadX86 …`: the boot guard (`CUT-AHEAD`: Route B's boot relation `bootAt_cut`, kept along
  steps, with `GuardOb`);
* `heapAhead : HeapAheadX86 …` (`CUT-HEAP-BUMP`, P3): along every `MachEv` path from a boot state,
  each local step keeps the heap register at most the `ctx` heap limit (`HeapRegOk`): a CUT program
  bumps the register after an inline allocation, which the cut checker accepts only within the room
  the heap check gave (`certcheck_mach::heap_bump_ok`); supplier Route B, like `ahead`.

As written today `sf.nparams` (parameter count at most the argument registers) is **false for real
CUT programs** with 7 or more parameters (271 of the 2,499 CUT-accepted functions on hello88). For
those programs `nativeMachEv_x86_cut` is **vacuous**; the field is to be relaxed (`CUT-NPARAMS`), not
proved; the named items, owners and times are in `SCOPE_VERIFY.jsonl`'s `SCOPE-CUTSWITCH` row
(`CUT-NATIVE`). `thunks` has the certified theorem's text, but on a CUT object it trusts runtime rows
the strict route never reaches (`CUT-RT-EVIDENCE`).

None of `sf`, `ahead`, `heapAhead` is proved for the CUT build yet; the certified build's
`nativeMachEv_x86` gives all three from its strict check and is unchanged in meaning.
-/

namespace BeamcProofs.Top.General

open Aeneas Aeneas.Std Result
open BeamcCore.Mach BeamcCore.Verify
open beamc_core BeamcProofs BeamcProofs.X86 BeamcProofs.Spec BeamcProofs.Spec.Mach
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.BootEntered
open BeamcProofs.Top

/-- **The x86-64 native hop from a CUT run** (`CUT-NATIVE`), given the selected program's structural
facts and the boot guard (named premises, see the module doc). -/
theorem nativeMachEv_x86_cut {World : Type} {obj : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World} {prod : Production}
    {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages}
    {img : Image} {funs : FunSignatures} {bootRet : BitVec 64} {literals : Mem}
    (run : CertifiedRunCut prod raw .LinuxX86_64 witness st img)
    (sf : SelFactsX86 st.mach) (ahead : AheadX86 obj model st bootRet literals)
    (heapAhead : HeapAheadX86 obj model st bootRet literals)
    (agrees : DriverAgrees obj img)
    (boots : model.BootsAtExports (x86RedsBackend obj.text).pc x86BootRet funs bootRet
      (fun _ args process s =>
        BootEnteredX86 Sim.F0.AbiWitness.abiReal literals args process s)
      obj.text.length)
    (marks : model.MarksRuntime x86View (RelocAtX86 obj.relocs) Arch.x86 Sim.F0.AbiWitness.abiReal
      literals obj.text.length bootRet.toNat)
    (loads : model.link.names = obj.atoms)
    (bifTable : Sim.BeamToSsa.LiftVisibleExports.OtpBifTableN model.link model.link.names)
    (interned : model.InternedAtomsAgree)
    (thunks : ∀ (prog : Prog) (tbl : AbiTable World), ProgOfImage Arch.x86 obj literals bootRet prog tbl →
      ThunkReturnX86 obj.text obj.relocs model.link.dataAddr model.abi model.runtime (x86RedsBackend obj.text)
        obj.redsSites Sim.F0.AbiWitness.abiReal prog tbl OpFactsX86Cert.x86CalleeSym x86Scratch
        (objRows Arch.x86 obj)) :
    NativeMachEvConcl (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model .LinuxX86_64
      st img obj bootRet literals :=
  nativeMachEv_x86_sel certified_cutMode run sf ahead heapAhead agrees boots marks loads bifTable interned thunks

end BeamcProofs.Top.General
