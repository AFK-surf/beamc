import BeamcProofs.Top.NativeInstX86
import BeamcProofs.Top.NativeFirstHopX86
import BeamcProofs.Top.NativeXRetFactsX86
import BeamcProofs.Top.CertifiedSame
import BeamcProofs.Top.OrchAtoms
import BeamcProofs.Top.ProgCheckedRun
import BeamcProofs.Top.EntryLink
import BeamcProofs.Top.FunctionIds
import BeamcProofs.Sim.F0.NarrowAhead
import BeamcProofs.Sim.F0.CertBridgeAssemble
import BeamcProofs.Top.ProgOfImage
import BeamcProofs.Top.LitSeesRun
import BeamcProofs.Sim.F0.Moves

/-!
# `nativeMachEv_x86`'s `ahead` input at `instX86` (P1, chain A)

`ahead_instX86`: from a boot state of an exported call (`MachBoot`) whose source is safe from the
call's initial state, every `MachEv` path of `instX86` ends guarded (`X86Ahead`), for every
certified x86-64 run whose encoding the certified validator accepted. It is V2's
`guardAhead_of_call` (`Sim/F0/NarrowAhead.lean`) at the instance, with:

* `archOk` / `real`: `archOk_x86`, x86-64;
* `xretNotEntry` / `xretNe`: the validator (`XRetFactsX86.xret_facts`, V1b `entry_points`);
* `chk`: P1's `progChecked_of_compileSpec` (#1404) at `certOf`, `instX86` having the run's value
  fields by definition (`instX86_vals`);
* `terms`: E1's `entryParamsTerm_of_strict` (code 67, #1449) through `entryTerm_of_compileSpec` /
  `certOf_entryParamsTerm`;
* `entryLink`: G4-try's `entryLink_of_compileSpec` (#1445), its `ids` E1's
  `CompileSpec.functionIds` (#1453), `selId` P2's `selId_of_compileSpec`, `exportArity` E1's
  `exportArity_of_strict` (code 68, #1449); a function an export resolves to is selected
  (`machFuncOfExport_lt`), so it has a certificate (`certOf_at`);
* `table` (`progChecked_of_compileSpec`'s BIF-table input): the loader's `R-RT-BIFTABLE` clause over
  the runtime's own names (`bifTable`, L1's `LoadsImage.bifTable`), moved to the program's atom
  table by `loads` (`LoadsImage.loads`), `DriverAgrees` and `IMAGE-ATOMS` (`atomsOf_layout`);
* `init` / `argsRepr` / `world` / `mailbox`: the boot (`MachBoot`).

No named premise: `ExitStacktraceErased` went with ERASED-STRIP (P2, #1468).
-/

namespace BeamcProofs.Top.General

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std Result
open BeamcCore.Opt BeamcCore.Mach BeamcCore.Verify
open beamc_core BeamcProofs BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.CertCheck
open BeamcProofs.Top
open BeamcProofs.Opt.Extracted.CoreToFullSsa (programExt)
open BeamcProofs.Sim.BeamToSsa.LiftVisibleExports (OtpBifTableN)

/-- `instX86` has the value fields of a run's instance, by definition. -/
theorem instX86_vals {st : Stages} {img out w addrs bootRet literals bifOfKey}
    (bk : bifOfKey = directBifKeyOf st.mach.atom_table.val) :
    InstVals .LinuxX86_64 st (instX86 st img out w addrs bootRet literals bifOfKey dataAddr) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    bk⟩

/-- A function an export resolves to is a selected function. -/
theorem machFuncOfExport_lt {mach : mach.PhysMachProgram} {m f a g : Nat}
    (h : machFuncOfExport mach m f a = some g) : g < mach.functions.val.length := by
  unfold machFuncOfExport at h
  cases hf : mach.exports.val.find? (fun e => e.1.val == m && e.2.1.val == f && e.2.2.1.val == a) with
  | none => rw [hf] at h; cases h
  | some e =>
    rw [hf] at h
    exact (List.findIdx?_eq_some_iff_getElem.mp h).1

/-- **The runtime's names are the Mach program's atom table** at a certified encoding the object
agrees with: the loader registers the object's table (`loads`), the object's is the image's
(`DriverAgrees`), the image's is the validated program's (`hatoms`), which the validator checked
against the Mach program's (`IMAGE-ATOMS`, `check_atoms_sound`). -/
theorem atomsOf_layout {obj : Image} {names : List String} {mach : mach.PhysMachProgram}
    {final out : encode.CompiledProgram} {w : encode.EncodeWitness} {x}
    (hv : encode.verify.verify_encoded_layout_certified mach out w = ok (.Ok x))
    (agrees : DriverAgrees obj (Image.ofProgram final)) (hatoms : final.atom_table = out.atom_table)
    (loads : names = obj.atoms) : names = mach.atom_table.val := by
  obtain ⟨a, b, e, hm⟩ := Orch.verify_encoded_layout_meta mach out w x (certified_layout_same _ _ _ _ hv)
  have hout := EncodeVerify.Atoms.check_atoms_sound mach out (Orch.meta_check_atoms mach out a b e hm)
  obtain ⟨-, -, -, hobj, -⟩ := agrees
  rw [loads, hobj, ← hout, ← hatoms]
  simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram]

/-- **`nativeMachEv_x86`'s `ahead` input at `instX86`** for a certified x86-64 run (`cs`) whose encoding `out` / `w`
the certified validator accepted (`hv`) and whose image `final` the object agrees with, loaded
by a runtime whose BIF table is `R-RT-BIFTABLE` over its own names: exactly the `ahead` field of
`nativeMachEv_x86`. -/
theorem ahead_instX86 {World : Type} {obj : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness}
    {extra : Slice ssa.FuncId} {st : Stages} {final out : encode.CompiledProgram}
    {w : encode.EncodeWitness} {sites steps rets} {bootRet : BitVec 64} {literals : ConstArea}
    (cs : CompileSpec certifiedMode raw .LinuxX86_64 witness extra st)
    (hv : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (sites, steps, rets)))
    (agrees : DriverAgrees obj (Image.ofProgram final)) (hatoms : final.atom_table = out.atom_table)
    (loads : model.link.names = obj.atoms)
    (bifTable : OtpBifTableN model.link model.link.names)
    (interned : model.InternedAtomsAgree)
    (litSees : LitSees st
      (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog)
    (arr : model.runtime.ArrivalsOk (BeamcProofs.Sim.MachEv.linkF0Adm model.link.names)) :
    ∀ call process s0 (lowered : FullSsa.Program) point,
      Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
        (linkExternal model.link) (some st.funIndex) = some lowered →
      call.entry lowered = some point →
      SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      MachBoot (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr) st call
        process s0 →
      X86Ahead Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).tbl World)
        model.runtime s0 := by
  intro call process s0 lowered point built entered safe boot
  have cert := certified_certifiedMode
  have linear := cutSwitch_certifiedMode
  have inst := instX86_vals (st := st) (img := Image.ofProgram final) (out := out) (w := w)
    (addrs := steps) (bootRet := bootRet) (literals := literals) (bifOfKey := directBifKey obj) (dataAddr := model.link.dataAddr)
    (by funext k; unfold directBifKey; rw [atomsOf_layout hv agrees hatoms rfl])
  have mirror := strictMirror_of_compileSpec cs cert linear inst
  obtain ⟨_mc, -, strict⟩ := cs.strictChecked cert linear
  -- the BIF table over the lowered program's atoms
  have names := atomsOf_layout hv agrees hatoms loads
  have atoms := atomsEq_of_compileSpec cs cert
  have lowNames : (alloc.vec.Vec.deref (lowOf st).atom_table).val = model.link.names := by
    have e0 : (alloc.vec.Vec.deref (lowOf st).atom_table).val = st.optimized.atom_table.val := by
      simp [alloc.vec.Vec.deref, lowOf, loweredProgram]
    rw [e0, names]; exact (atoms.1.trans atoms.2.1).symm
  have table : OtpBifTableN model.link (alloc.vec.Vec.deref (lowOf st).atom_table).val := by
    rw [lowNames]; exact bifTable
  -- R2c-b: the source unwraps `erlang:apply/2,3` by the runtime's names, which are the loaded
  -- table (`interned.names`); no F0 builtin and no program export is apply there
  have applyFree := f0ApplyFree_of_names inst ((BeamcProofs.Spec.RuntimeAtomsAgree.names interned).trans names)
  have exportsFree := exportsApplyFree_of_compileSpec cs cert built
    ((BeamcProofs.Spec.RuntimeAtomsAgree.names interned).trans lowNames.symm)
  have chk := progChecked_of_compileSpec cs cert linear inst built table litSees
  have terms := certOf_entryParamsTerm mirror (lowOf st)
    (entryTerm_of_compileSpec cs cert linear (fun h _ hg => CertBridge.entryParamsTerm_of_strict h hg))
  obtain ⟨g, hg, init⟩ := boot.init
  have hlt := machFuncOfExport_lt hg
  have entryLink : ∃ fc, (certOf mirror (lowOf st)).funcs s0.func = some fc ∧
      point = ⟨fc.modAtom, fc.base⟩ ∧ call.args.length = fc.entry.length := by
    rw [init.1]
    exact ⟨_, certOf_at mirror (lowOf st) hlt,
      entryLink_of_compileSpec cs mirror cs.functionIds (selId_of_compileSpec cs cert linear)
        (CertBridge.exportArity_of_strict strict) ⟨_, built⟩ entered hg (certOf_at mirror (lowOf st) hlt)⟩
  have hxr := XRetFactsX86.xret_facts (certified_layout_same _ _ _ _ hv) st.mach.functions.val.length
  exact fun k tr m' path => GuardHop.of_guard
    (Narrow.guardAhead_of_call archOk_x86 (Or.inl rfl) hxr.1 built chk terms hxr.2 applyFree exportsFree entered
      (by rw [BeamcProofs.Sim.MachEv.Prog.f0Adm_eq_link (names := model.link.names) (fun n => by rw [names]; rfl)]; exact arr)
      safe init entryLink boot.argsRepr boot.world boot.mailbox k tr m' path)

/-- **What a finished x86-64 run gives of its encoding**: the layout `out` / `w` / `steps` the certified
validator accepted, the finished image `final` it was written from, the object `obj` and the boot landing
`bootRet`. The guard premises below (`AheadX86`, `GuardRunsX86`, `HeapAheadX86`) are asked at such an
encoding only; `nativeMachEv_x86_sel` builds it from `finish_checked_ok`, the object's agreement and
the boot. Without `target`, `text`, `stackMaps`, `landing` and `progOf` they would be asked of an image
unrelated to the validated encoding, whose stack-map rows say nothing of the instance (K2 12-23). -/
structure EncodedRunX86 (World : Type) (obj : Image) (st : Stages) (bootRet : BitVec 64) (literals : ConstArea)
    (addrOf : String → Option (BitVec 64)) (final out : encode.CompiledProgram)
    (w : encode.EncodeWitness) (sites : alloc.vec.Vec (Std.U32 × Std.U32))
    (steps : alloc.vec.Vec (alloc.vec.Vec Std.U32))
    (rets : alloc.vec.Vec (alloc.vec.Vec (Std.U32 × Bool))) : Prop where
  layout : encode.verify.verify_encoded_layout_certified st.mach out w = ok (.Ok (sites, steps, rets))
  agrees : DriverAgrees obj (Image.ofProgram final)
  target : out.target = BeamcCore.Opt.Target.LinuxX86_64
  text : final.text = out.text
  stackMaps : final.stack_maps = out.stack_maps
  atoms : final.atom_table = out.atom_table
  /-- The boot landing is past the object's text (`BootsAtExports`). -/
  landing : obj.text.length < bootRet.toNat
  progOf : ProgOfImage Arch.x86 obj literals bootRet
    (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).prog
    ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) addrOf).tbl World)
  /-- Every export of the finished image is the x-entry of a selected function (`FinishExports.exports_of_finish`). -/
  exports : ∀ m f a e, (Image.ofProgram final).entries m f a = some e →
    ∃ g, x86FuncAt out st.mach.functions.val.length (BitVec.ofNat 64 e) = some g
  /-- The finished image has `out`'s symbols, and its `.rodata` is `out`'s with the reflection table linked in at the
  export table (`finish_checked_full`): the tables behind the export header read the same (PRIM-OF-IMAGE). -/
  link : final.symbols = out.symbols ∧ ∃ (off : Std.Usize) (tail : Slice Std.U8) (lf : Bool),
    encode.verify.export_table_offset
      { out with reds_sites := sites, step_addrs := steps, safepoint_rets := rets } = ok (some off) ∧
    BeamcCore.Attach.module_reflection.link_reflection out.rodata off tail lf = ok (.Ok (), final.rodata)

/-- **The native hop's boot guard** (`X86Ahead` at every boot state of an exported call of the
selected program, at every finished encoding, `EncodedRunX86`): what `nativeMachEv_x86_sel` takes. On the certified
build `aheadX86_of_compileSpec` gives it (F0's `progChecked`, through the strict check); on the CUT
build `aheadX86_of_guardRuns` (`NativeStmtCutX86`), from the guard along the run (`GuardRuns`,
`CUT-P-GUARD`). `Pr`: the processes it is asked of, as in `HeapAheadX86` below; the certified build has it for all. -/
def AheadX86 {World : Type} (obj : Image) (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (st : Stages) (bootRet : BitVec 64) (literals : ConstArea) (Pr : Process World → Prop) : Prop :=
  ∀ (final out : encode.CompiledProgram) (w : encode.EncodeWitness) sites steps rets,
    EncodedRunX86 World obj st bootRet literals model.link.dataAddr final out w sites steps rets →
    ∀ call process s0 (lowered : FullSsa.Program) point, Pr process →
      Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
        (linkExternal model.link) (some st.funIndex) = some lowered →
      call.entry lowered = some point →
      SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      MachBoot (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr) st call
        process s0 →
      X86Ahead Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).tbl World)
        model.runtime s0

/-- Fewer processes ask less. -/
theorem AheadX86.mono {World : Type} {obj : Image} {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {st : Stages} {bootRet : BitVec 64} {literals : ConstArea} {Pr Pr' : Process World → Prop}
    (h : AheadX86 obj model st bootRet literals Pr) (fewer : ∀ process, Pr' process → Pr process) :
    AheadX86 obj model st bootRet literals Pr' :=
  fun final out w sites steps rets enc call process s0 lowered point pr =>
    h final out w sites steps rets enc call process s0 lowered point (fewer process pr)

/-- **`CUT-HEAP-BUMP`, the run's half**: from every boot state of every finished encoding (`EncodedRunX86`), every `MachEv` path
ends where each local step keeps the heap register between `youngLo` and the heap limit (`X86HeapAhead`). The
certified build gets it from `PINNED-SAFE` (the register is never written,
`heapAheadX86_of_compileSpec`); a CUT build from the heap check's room (`heap_bump_ok`, Route B).
`Pr`: the processes it is asked of. The native hop needs only those the model boots; a law of the runtime stated at
the calling process's pid (R-RT-FETCH-COMMUTE) is a premise at these, not at every pid. The certified build has it for
all. -/
def HeapAheadX86 {World : Type} (obj : Image) (model : NativeModel (X86StOf obj.text obj.relocs) World)
    (st : Stages) (bootRet : BitVec 64) (literals : ConstArea) (Pr : Process World → Prop) : Prop :=
  ∀ (final out : encode.CompiledProgram) (w : encode.EncodeWitness) sites steps rets,
    EncodedRunX86 World obj st bootRet literals model.link.dataAddr final out w sites steps rets →
    ∀ call process s0 (lowered : FullSsa.Program) point, Pr process →
      Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
        (linkExternal model.link) (some st.funIndex) = some lowered →
      call.entry lowered = some point →
      SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      MachBoot (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr) st call
        process s0 →
      X86HeapAhead Sim.F0.AbiWitness.abiReal
        (instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).prog
        ((instX86 st (Image.ofProgram final) out w steps bootRet literals (directBifKey obj) model.link.dataAddr).tbl World)
        model.runtime s0

/-- Fewer processes ask less. -/
theorem HeapAheadX86.mono {World : Type} {obj : Image} {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {st : Stages} {bootRet : BitVec 64} {literals : ConstArea} {Pr Pr' : Process World → Prop}
    (h : HeapAheadX86 obj model st bootRet literals Pr) (fewer : ∀ process, Pr' process → Pr process) :
    HeapAheadX86 obj model st bootRet literals Pr' :=
  fun final out w sites steps rets enc call process s0 lowered point pr =>
    h final out w sites steps rets enc call process s0 lowered point (fewer process pr)

/-- The certified build's boot guard (`ahead_instX86` at every finished encoding, `EncodedRunX86`). -/
theorem aheadX86_of_compileSpec {World : Type} {obj : Image}
    {model : NativeModel (X86StOf obj.text obj.relocs) World}
    {raw : List (Slice Std.U8)} {witness : BeamcCore.Opt.witness.ProgramWitness}
    {extra : Slice ssa.FuncId} {st : Stages} {bootRet : BitVec 64} {literals : ConstArea}
    (cs : CompileSpec certifiedMode raw .LinuxX86_64 witness extra st)
    (loads : model.link.names = obj.atoms)
    (bifTable : OtpBifTableN model.link model.link.names)
    (interned : model.InternedAtomsAgree) (kinds : LitKindsX86 st)
    (litRun : LitSeesOfRun st model.link.dataAddr literals)
    (arr : model.runtime.ArrivalsOk (BeamcProofs.Sim.MachEv.linkF0Adm model.link.names)) :
    AheadX86 obj model st bootRet literals fun _ => True :=
  fun _ _ _ _ _ _ enc call process s0 lowered point _ =>
    ahead_instX86 cs enc.layout enc.agrees enc.atoms loads bifTable interned (litSees_instX86 kinds litRun) arr
      call process s0 lowered point

end BeamcProofs.Top.General
