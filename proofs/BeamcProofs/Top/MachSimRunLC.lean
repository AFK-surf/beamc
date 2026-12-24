import BeamcProofs.Sim.F0.NarrowGLC
import BeamcProofs.Top.MachSimNarrow
import BeamcProofs.Top.MachSimBoot
import BeamcProofs.Top.NativeFinish
import BeamcProofs.Top.CertifiedSame
import BeamcProofs.EncodeVerifyRows
import BeamcProofs.Top.CertifiedRtCalls

/-!
# The second hop's guard in K2's instance: `GuardLC` over the object's rows (G4-try)

`machSim_live_glc`: in an instance of a certified x86-64 run that is a program the object
describes (`ProgOfImage`, which `NativeMachEvConcl` gives with the instance), the narrow live hop
from every boot state of a certified function, whose related states satisfy K2's first-hop guard
`GuardLC i.arch i.abi i.prog (i.tbl W) (objRows i.arch obj)`. It has the shape of LV's `live`
(`machSimAtBoot_of_live`), with the object-level facts outside:

* `RowsAgree` from `ProgOfImage` (`rowsAgree_of_progOfImage`: `walked`, `stackRoots`, `frameSize`);
* `entryNoRow`: the boot landing has no row (V5's `stackMapOf_in_text`, `text.length < bootRet`);
* `inFrame` (`inFrame_of_run`: V2's function-level `roots_in_frame`, #1521);
* `entryNoRow` (`entryNoRow_of_run`);
* `noCmp` (`certified_noCmp`: E1's CERT-RT-RELOCS and no defined thunk names, #1500/#1519/#1528);
* `safepointOf` (`safepointOf_machStackRoots`) (a call with stack roots has a safepoint: `machStackRoots`
  skipping `NO_SAFEPOINT`, K2).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.Top.General

open BeamcCore.Opt BeamcCore.Mach
open BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.MachRel
open BeamcProofs.Sim.F0 BeamcProofs.Sim.F0.Narrow
open BeamcProofs.Top

/-- **The object's rows agree with a program it describes** at the return points the collector
walks (`ProgOfImage`'s `walked`, `stackRoots`, `frameSize`). -/
theorem rowsAgree_of_progOfImage {W : Type} {arch : Arch} {obj : Image} {literals : ConstArea}
    {bootRet : BitVec 64} {prog : Prog} {tbl : AbiTable W}
    (h : ProgOfImage arch obj literals bootRet prog tbl) : RowsAgree prog tbl (objRows arch obj) := by
  intro g k l' safe notCmp roots
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp (h.walked g k safe notCmp)
  obtain ⟨l, hl, perm⟩ := h.stackRoots g k e safe he
  rw [roots] at hl
  cases hl
  refine ⟨stackMapRoots arch e, ?_, perm⟩
  show (obj.stackMap (prog.retAddr g (k + 1)).toNat).map _ = _
  rw [he, ← h.frameSize g k e safe he]
  rfl

/-- **The boot landing has no stack-map row**, at an encoding the validator accepts whose text and
rows the object has: its return points lie at or below the text's end (V5's `stackMapOf_in_text`),
and the landing lies past the object's text. -/
theorem entryNoRow_of_layout {prog : mach.PhysMachProgram} {out final : BeamcCore.Verify.encode.CompiledProgram}
    {w : BeamcCore.Verify.encode.EncodeWitness} {sites steps rets} {obj : Image} {arch : Arch} {bootRet : BitVec 64}
    (hv : BeamcCore.Verify.encode.verify.verify_encoded_layout prog out w =
      Result.ok (.Ok (sites, steps, rets)))
    (htext : final.text = out.text) (hsm : final.stack_maps = out.stack_maps)
    (agrees : DriverAgrees obj (Image.ofProgram final)) (lt : obj.text.length < bootRet.toNat) :
    objRows arch obj bootRet.toNat = none := by
  obtain ⟨⟨pad, hpad⟩, hsmap, -⟩ := agrees
  unfold objRows
  rw [hsmap]
  cases h : (Image.ofProgram final).stackMap bootRet.toNat with
  | none => rfl
  | some e =>
    exfalso
    have hs : BeamcProofs.EncodeVerify.stackMapOf out bootRet.toNat ≠ none := by
      change final.stack_maps.val.find? (fun e => e.pc_offset.val == bootRet.toNat) = some e at h
      unfold BeamcProofs.EncodeVerify.stackMapOf
      rw [← hsm, h]
      simp
    have inText := BeamcProofs.EncodeVerify.Rows.stackMapOf_in_text prog out w sites steps rets
      hv _ hs
    have tl : (Image.ofProgram final).text.length = out.text.val.length := by
      simp [Image.ofProgram, Image.ofCompiled, CompiledTables.ofProgram, htext]
    rw [hpad, List.length_append] at lt
    omega

/-- **The boot landing has no stack-map row** (K2's `entryNoRow`) in a certified run
(`BootsAtExports`' strict `text.length < bootRet`). -/
theorem entryNoRow_of_run {prod : Production} {raw : List (Slice Std.U8)} {target : Target}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img obj : Image}
    {arch : Arch} {bootRet : BitVec 64}
    (run : CertifiedRun prod raw target witness st img) (agrees : DriverAgrees obj img)
    (lt : obj.text.length < bootRet.toNat) : objRows arch obj bootRet.toNat = none := by
  obtain ⟨eR, -, e1, -, -, final, hfin, rfl, -⟩ := run
  rw [certified_certifiedMode] at hfin
  obtain ⟨out, w, sites, steps, rets, hv, -, htext, -, -, -, -, -, -, hsm, -, -⟩ :=
    finish_checked_ok prod.ends eR st.mach target true final e1 hfin
  simp only [ite_true] at hv
  exact entryNoRow_of_layout (certified_layout_same _ _ _ _ hv) htext hsm agrees lt

/-- **The StackMap slots of every function lie in its frame** (`RootsInFrame`), for an instance
of a certified run: V2's function-level `roots_in_frame` (`FuncChecked.rootsInFrame`) over the
run's `ProgChecked` for the selected functions; past them a function has no stack roots. -/
theorem inFrame_of_run {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {prod : Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img : Image}
    {i : MachEvInst} {link : Frontend.Linkage} {lowered : FullSsa.Program}
    (run : CertifiedRun prod raw .LinuxX86_64 witness st img)
    (inst : InstanceOf .LinuxX86_64 st img i)
    (built : Opt.Extracted.CoreToFullSsa.programExt (lowOf st) (linkExternal link) funIndex = some lowered)
    (table : BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.OtpBifTableN link st.core.atom_table.val)
    (litSees : LitSees st i.prog) :
    ∀ g, RootsInFrame i.arch i.prog g := by
  obtain ⟨_, _, _, cs, _, _⟩ := run
  have cert := certified_certifiedMode
  have linear := cutSwitch_certifiedMode
  have vals := inst.vals
  have atoms := atomsEq_of_compileSpec cs cert
  have table' : BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.OtpBifTableN link
      (alloc.vec.Vec.deref (lowOf st).atom_table).val := by
    have e0 : (alloc.vec.Vec.deref (lowOf st).atom_table).val = st.optimized.atom_table.val := by
      simp [alloc.vec.Vec.deref, lowOf, loweredProgram]
    rw [e0, atoms.2.2]
    exact table
  have pc := progChecked_of_compileSpec cs cert linear vals built table' litSees
  rw [← inst.arch] at pc
  intro g
  by_cases hg : g < i.prog.funcs.length
  · obtain ⟨fc, hfc⟩ := pc.total g hg
    exact (pc.funcs g fc hfc).rootsInFrame
  · intro p rs hp
    rw [inst.stackRoots] at hp
    have : st.mach.functions.val[g]? = none := by
      rw [inst.funcs, List.length_map] at hg
      exact List.getElem?_eq_none (by omega)
    simp [machStackRoots, this] at hp

/-- **A call with stack roots has a safepoint** (`machStackRoots` skips `NO_SAFEPOINT`): in an
instance of a run, op `k` of `g` is a call whose safepoint is not `NO_SAFEPOINT` when its return
point has stack roots. -/
theorem safepointOf_machStackRoots {W : Type} {target : Target} {st : Stages} {img : Image}
    {i : MachEvInst} (inst : InstanceOf target st img i) :
    ∀ g k, (i.prog.stackRoots g (k + 1)).isSome →
      (∃ c, (i.tbl W).calleeAt i.prog g k = some c) → SafepointCallAt i.prog g k := by
  intro g k h _
  rw [inst.stackRoots] at h
  unfold machStackRoots at h
  cases hf : st.mach.functions.val[g]? with
  | none => simp [hf] at h
  | some f =>
    have hop : ∀ op, f.ops.val[k]? = some op → i.prog.opAt g k = some op := by
      intro op hk
      show (i.prog.funcs[g]?).bind (·[k]?) = _
      rw [inst.funcs, List.getElem?_map, hf]
      exact hk
    simp only [hf, Option.bind_eq_bind, Option.bind_some, callSafepoint] at h
    cases hk : f.ops.val[k]? with
    | none => simp [hk] at h
    | some op =>
      rw [hk] at h
      cases op <;> simp at h
      · rename_i fn sp
        exact .inl ⟨fn, sp, hop _ hk, fun e => by simp [noSafepoint, e] at h⟩
      · rename_i sym sp
        exact .inr (.inr ⟨sym, sp, hop _ hk, fun e => by simp [noSafepoint, e] at h⟩)
      · rename_i r sp
        exact .inr (.inl ⟨r, sp, hop _ hk, fun e => by simp [noSafepoint, e] at h⟩)

/-- **The second hop with K2's first-hop guard** (x86-64), in LV's `live` shape: for every
certificate the narrow check accepts and every boot state of a certified function, the live hop
whose related states satisfy `GuardLC` over the object's rows. -/
theorem machSim_live_glc {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {W : Type} {st : Stages} {img obj : Image} {literals : ConstArea}
    {bootRet : BitVec 64} {i : MachEvInst} {runtime : Runtime W} {lowered : FullSsa.Program}
    (inst : InstanceOf .LinuxX86_64 st img i)
    (pio : ProgOfImage i.arch obj literals bootRet i.prog (i.tbl W))
    (entryRet : i.prog.entryRet = bootRet)
    (entryNoRow : objRows i.arch obj bootRet.toNat = none)
    (linked : ∃ e, Opt.Extracted.CoreToFullSsa.programExt (lowOf st) e funIndex = some lowered)
    (applyFree : Sim.F0.F0ApplyFree runtime i.prog)
    (exportsFree : Sim.F0.ExportsApplyFree runtime lowered)
    (noCmp : ∀ g k, (i.tbl W).calleeAt i.prog g k ≠ some (.rt .BifCmp))
    (inFrame : ∀ g, RootsInFrame i.arch i.prog g)
    (safepointOf : ∀ g k, (i.prog.stackRoots g (k + 1)).isSome →
      (∃ c, (i.tbl W).calleeAt i.prog g k = some c) → SafepointCallAt i.prog g k) :
    ∀ cert, Checked W i.arch i.abi i.prog cert (lowOf st) funIndex lowered i.thunkOf i.unpack i.exportOf →
    ∀ (s0 : MachEv.State W) f fc (process : Process W) args,
      Init i.arch i.abi i.prog f s0 → cert.funcs s0.func = some fc →
      BootOk i.arch i.abi i.prog runtime s0 fc process args → runtime.ArrivalsOk i.prog.f0Adm →
      SafeFrom (FullSsa.step runtime lowered) (State.initial ⟨fc.modAtom, fc.base⟩ process args) →
      ∃ hop : RankedSimulationRel
          (MachEvStep i.arch i.abi i.prog (i.tbl W) runtime)
          (MachEv.Ends i.arch i.abi i.prog (i.tbl W))
          (stepEdge (resumeStep (FullSsa.step runtime lowered)))
          (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime lowered)))),
        hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
        (∀ {m s owed}, hop.related m s owed →
          GuardLC i.arch i.abi i.prog (i.tbl W) (objRows i.arch obj) m) ∧
        ∀ {m s owed}, hop.related m s owed →
          (¬ ∃ trace m', MachEvStep i.arch i.abi i.prog (i.tbl W) runtime m trace m') →
          (¬ ∃ last final, MachEv.Ends i.arch i.abi i.prog (i.tbl W) m last final) →
          ¬ MidStop i.arch i.abi i.prog (i.tbl W) m →
          ∃ n trace s', Opt.FullPassSound.Segment (resumeStep (FullSsa.step runtime lowered))
            s n trace s' ∧ FullSsa.step runtime lowered s' = .stuck := by
  intro cert chk s0 f fc process args init hfc boot one safe
  have agree := rowsAgree_of_progOfImage pio
  have noRow : objRows i.arch obj i.prog.entryRet.toNat = none := by rw [entryRet]; exact entryNoRow
  have traces : TraceReprTotal AbiWitness.abiReal := fun _ _ _ => ⟨.nil, rfl⟩
  have xne := inst.xretNotEntry
  have xn0 := inst.xretNe
  have harch : i.arch = Arch.x86 := inst.arch
  have habi : i.abi = AbiWitness.abiReal := inst.abi
  clear pio entryRet entryNoRow
  rcases i with ⟨arch, abi⟩
  simp only at harch habi
  subst harch habi
  exact machSim_narrow_live_glc (archOk_of (.inl rfl)) AbiWitness.abiOk_real xne chk
    xn0 linked applyFree exportsFree traces agree noRow noCmp inFrame safepointOf init hfc boot one safe


/-- **`MachSimAtBoot` with K2's first-hop guard** (x86-64): `compose_x86_first`'s `mach` for an
instance the object describes, from LV's boot bridge (`machBoot_wiring`, `machSimAtBoot_of_live`)
and `machSim_live_glc`. -/
theorem machSimAtBoot_glc {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {W : Type} {prod : Production} {raw : List (Slice Std.U8)}
    {witness : BeamcCore.Opt.witness.ProgramWitness} {st : Stages} {img obj : Image}
    {i : MachEvInst} {link : Frontend.Linkage} {lowered : FullSsa.Program} {runtime : Runtime W}
    {literals : ConstArea} {bootRet : BitVec 64}
    (run : CertifiedRun prod raw .LinuxX86_64 witness st img)
    (inst : InstanceOf .LinuxX86_64 st img i)
    (built : Opt.Extracted.CoreToFullSsa.programExt (lowOf st) (linkExternal link) funIndex = some lowered)
    (table : BeamcProofs.Sim.BeamToSsa.LiftVisibleExports.OtpBifTableN link st.core.atom_table.val)
    (litSees : LitSees st i.prog)
    (pio : ProgOfImage i.arch obj literals bootRet i.prog (i.tbl W))
    (entryRet : i.prog.entryRet = bootRet)
    (entryNoRow : objRows i.arch obj bootRet.toNat = none)
    (applyFree : Sim.F0.F0ApplyFree runtime i.prog)
    (exportsFree : Sim.F0.ExportsApplyFree runtime lowered) :
    ComposeX86.MachSimAtBoot i (GuardLC i.arch i.abi i.prog (i.tbl W) (objRows i.arch obj)) st
      runtime lowered := by
  obtain ⟨cert, chk, wiring⟩ := machBoot_wiring (W := W) run inst built table litSees
  refine machSimAtBoot_of_live wiring ?_
  intro s0 f init fc hfc process args boot one safe
  exact machSim_live_glc inst pio entryRet entryNoRow ⟨_, built⟩ applyFree exportsFree (certified_noCmp run inst)
    (inFrame_of_run run inst built table litSees) (safepointOf_machStackRoots inst) cert chk
    s0 f fc process args init hfc boot one safe

end BeamcProofs.Top.General
