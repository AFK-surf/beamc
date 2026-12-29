import BeamcProofs.RouteB.Checker.ResolverKey
import BeamcProofs.Top.CutProg

/-!
# `Keys` of an accepted program (MACRO-FACTS, P4)

`ResolverKey.Keys` is what `RunsOwe.xret` asks of the program: what the packed resolver's row reads, and whose names the
producer's atoms are. `keys_of` has it of `CutProg.wprog` of an accepted `check_program_cut` on x86-64:

* `sem` and `unpack`: the linked table is the instance's (`tbl`), whose packed row decodes with `unpackMfa`;
* `uniq`: `reservedThunk` gives the resolver one id (`CutProg.packed_uniq`);
* `terms` and `entries`: the same table's row of `CallRt ApplyMfa`, and that its exports are x-entries (`entries`);
* `atoms`: the producer read the lowered program's atom table (`ProgData.atoms`), whose names are the linked program's
  (`names`).

`keys_of_compileSpec` has both premises of the run: one atom table from the lowered program to the selected one
(`atomsEq_of_compileSpec`), and `InstanceOf`'s fields of the instance the environment is of.
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.Top.KeysOf

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk (SegCalls)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.ResolverKey (Keys)
open BeamcProofs.RouteB.Checker
open BeamcProofs.Sim
open BeamcProofs.Top
open BeamcProofs.Top.CutCtxOf
open BeamcProofs.Top.CutProg

variable {World : Type} {certs : Slice BeamcCore.Opt.certfmt.Cert} {sigs : Slice (U32 × U32)} {E : CutEnv World}
  {p : BeamcCore.Opt.ssa.SsaProgram} {t : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable}
  {D : Nat → CutFnData} {W : Nat → SegCalls} {rd : RunData}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)}

/-- **`Keys` of an accepted program**, linked with the instance's table and the lowered program's atom names. -/
theorem keys_of {low : BeamcCore.Mach.lower_rt.LowProgram} {mach' : BeamcCore.Mach.mach.PhysMachProgram}
    (A : ProgData low mach' certs sigs E p t D W)
    (tbl : E.tbl = MachEv.abiTable MachEv.Arch.x86 reservedThunk unpackMfa exportOf)
    (names : ∀ (i : Nat) (s : String), low.atom_table.val[i]? = some s → E.prog.atomName i = s)
    (entries : ∀ m f a w, exportOf m f a = some w → RunFrames.XEntry E.prog w)
    (codes : ∀ w g, E.prog.funcAt w = some g → RunFrames.XEntry E.prog w) :
    Keys (wprog E p t mach'.functions.val.length D W rd) unpackMfa exportOf where
  sem := by
    show (E.tbl.row _).sem = _
    rw [tbl]
    rfl
  unpack _ := rfl
  atoms g hg i s h := by
    have h : (W g).atoms.val[i]? = some s := h
    rw [A.atoms g hg, BeamcProofs.Ssa.deref_val] at h
    exact names i s h
  uniq f h := by
    have h : E.tbl.thunkOf f.val = some .applyMfaPacked := h
    rw [tbl] at h
    exact packed_uniq h
  terms := by
    show (E.tbl.row _).sem = _
    rw [tbl]
    rfl
  fun_ := by
    show (E.tbl.row _).sem = _
    rw [tbl]
    rfl
  entries := entries
  codes := codes

/-- **`Keys` at an instance of a certified run.** -/
theorem keys_of_compileSpec {mode : U64} {raw : List (Slice U8)} {wit : BeamcCore.Opt.witness.ProgramWitness}
    {extra : Slice BeamcCore.Opt.ssa.FuncId} {st : Stages}
    (cs : CompileSpec mode raw .LinuxX86_64 wit extra st) (cert : certified mode = true) {img : Image} {i : MachEvInst}
    (inst : InstanceOf .LinuxX86_64 st img i) (prog : E.prog = i.prog) (tbl : E.tbl = i.tbl World)
    (A : ProgData st.low st.mach certs sigs E p t D W)
    (entries : ∀ m f a w, i.exportOf m f a = some w → RunFrames.XEntry i.prog w)
    (codes : ∀ w g, i.prog.funcAt w = some g → RunFrames.XEntry i.prog w) :
    Keys (wprog E p t st.mach.functions.val.length D W rd) unpackMfa i.exportOf := by
  refine keys_of A ?_ (fun n s h => ?_) (by rw [prog]; exact entries) (by rw [prog]; exact codes)
  · have ha : i.arch = MachEv.Arch.x86 := inst.arch
    rw [tbl]
    show MachEv.abiTable i.arch i.thunkOf i.unpack i.exportOf = _
    rw [ha, inst.thunkOf, inst.unpack]
  · rw [← (General.atomsEq_of_compileSpec cs cert).1] at h
    rw [prog, inst.atomName, List.getD_eq_getElem?_getD, h, Option.getD_some]

end BeamcProofs.Top.KeysOf
