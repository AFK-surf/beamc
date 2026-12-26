import BeamcProofs.Top.General
import BeamcProofs.Sim.MachEvLanding
import BeamcProofs.Top.ProgOfImage
import BeamcProofs.Top.NativeOpFactsX86Cert
import BeamcProofs.Top.MachEvInst
import BeamcProofs.Top.MarksRuntime
import BeamcProofs.Top.Boot
import BeamcProofs.Sim.MachToIsa.BootEntered
import BeamcProofs.Refine.EndsUpTo
import BeamcProofs.Sim.BeamToSsa.LiftVisibleExports

/-!
# `Stmt.nativeMachEv`: native ⇒ `MachEv` for every certified run (workflow A, SHAPE-2; owner K2)

The general form of the F0 first hop (`Top/F0/Compose.lean`: `FirstHop`, `BootStart`,
`FirstHopLocal`). For every certified run on x86-64 or AArch64, under fixed premises only, there
is a `MachEv` instance of the run (`InstanceOf`, `Top/MachEvInst.lean`, shared with V2's
`Stmt.machSim` and V5's composition) and a ranked simulation of the native run by `MachEvStep` in
that instance, with

* **boot**: every booted native state is related to a `MachBoot` state (the split point with
  `machSim`; no `Cert`);
* **local progress**: a related target state moves on, ends, or fail-stops whenever the `MachEv`
  state does, the middle terminals being `MidStop` (`Halts`, `StackExit` or `Killed`);
* ends compared **up to exit stack traces** (`EndsUpTo`, lead ruling 12-11 (b)).

Premises, none per program:
* `CertifiedRun` (the extracted stages' `Ok`s) and `DriverAgrees obj img` (V5);
* `model.Coherent`;
* `model.BootsAtExports` with `BootEnteredX86` / `BootEnteredA64` as the entry-state reading (G1,
  `META-LOAD`, #1210). Its parameters are the object and the runtime only: `bootRet` (beamrt's
  landing, `R-RT-BOOT-RET`), `funs` (any), and `literals`, the object's loaded constant area;
* `model.MarksRuntime` (V5, `META-RT`, fixed premise, R16 witness below) on the same `literals`
  and `bootRet`.

`literals` is a parameter, not a field of `obj`, because `Image` does not carry the constant area
yet (`INST-LITERALS`: closes when `Image` gets it as `IMAGE-DATA`, like `Image.atoms`; then
`literals := obj.literals`). Both clauses and the conclusion (`i.prog.literals = literals`) read
the same `literals`, so no proof can pick one per clause.

Instance fields still pinned by property only, values by the proof (rows owned by K2):
`INST-BIFKEY` (`prog.bifOfKey`: the `direct_bif::call_key` registry), `INST-CONSTS-LAYOUT`
(`prog.consts g`'s `prims` / `syms`: descriptor and symbol addresses), `INST-XRET`
(`prog.xret`).

The proof (12-15 12:00) uses `EncodeVerify.EncodedFacts` (V1b, #1278: steps at `stepAddr`, P-B2
rows at the return addresses, `RedsSites`) to build `i.prog.retAddr` / `funcAt` / `entryRet`
from the encoder's validated layout and discharge `InstanceOf`'s layout properties.

Satisfiability (R16–R18):
* R16: the premises hold together, with no program: `DriverAgrees.refl`, `model.Coherent` and
  `MarksRuntime` on V5's witness model (`feat/v5-marks-runtime`), `BootsAtExports` from an
  `ExportBoot` whose `entered` is `BootEnteredX86` (B3's `BootEnteredCore` witness);
  `CertifiedRun` on the F0 run (`Top/F0/RunData.lean`).
* R17: `InstanceOf .LinuxX86_64 stF0 imgF0 instF0` from `Sim/F0/WitnessStF0.lean`'s
  `progS` / `thunkOfS` / `unpackS` / `exportOfS`.
* R18: on F0 the conclusion is the existing first hop (`firstHopObjF0`, `wip/k2-b4-live`).
-/

namespace BeamcProofs.Top.General

variable {dataAddr : String → Option (BitVec 64)}

open Aeneas Aeneas.Std
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Top

/-- A ranked simulation under a stronger guard: the relation, rank and lag are unchanged. -/
def rankedSim_guardMono {T M : Type} {edge : T → Trace → T → Prop} {ends : T → Trace → Final → Prop}
    {midEdge : M → Trace → M → Prop} {midEnds : M → Trace → Final → Prop} {guard guard' : M → Prop}
    (sim : RankedSimulationRel edge ends midEdge midEnds guard) (h : ∀ {m}, guard' m → guard m) :
    RankedSimulationRel edge ends midEdge midEnds guard' where
  related := sim.related
  Rank := sim.Rank
  lt := sim.lt
  wf := sim.wf
  trans := sim.trans
  total := sim.total
  rank := sim.rank
  continuing := fun r g => sim.continuing r (h g)
  finished := fun r g => sim.finished r (h g)
  realize := fun r g => sim.realize r (h g)

/-- The ranked simulation of the native run by `MachEvStep` in instance `i`, under a guard `G`. -/
abbrev NativeHopAt {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (obj : Image) (i : MachEvInst) (G : MachEv.State World → Prop) :=
  RankedSimulationRel (NativeEdge isa reds model obj) (EventFinal model.abi)
    (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime)
    (EndsUpTo (Ends i.arch i.abi i.prog (i.tbl World)))
    G

/-- **The conclusion** for one run, under a guard `G i` on the instance's states: an instance of the
run with the boot landing `bootRet`, and a simulation in it with the boot and local-progress clauses.
`ComposeX86.backendSim_of_hops` composes it with a second hop whose related states satisfy `G i`: the
headline takes `GuardLC` (`NativeMachEvConcl`), a CUT run `GuardHopLC`, which holds at a `CallInd`
(CUT-CALLXRET-PLAN). -/
def NativeMachEvConclAt {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (target : BeamcCore.Opt.Target) (st : Stages)
    (img obj : Image) (bootRet : BitVec 64) (literals : ConstArea)
    (G : MachEvInst → MachEv.State World → Prop) : Prop :=
  ∃ (i : MachEvInst), InstanceOf target st img i ∧ i.prog.entryRet = bootRet ∧
    i.prog.literals = literals ∧
    -- the instance is a program the object describes (`ProgOfImage`: its return points' rows are
    -- the object's, what the second hop's collector walk `GuardLC` reads)
    ProgOfImage i.arch obj literals bootRet i.prog (i.tbl World) ∧
    -- what a literal's `LeaSym` loads represents the literal (LIT-VALUE-FROM-VERIFY (1), read by
    -- the second hop's `ConstLiteral` rows)
    LitSees st i.prog ∧
  ∃ outer : NativeHopAt isa reds model obj i (G i),
    -- boot
    (∀ call process native, model.boot obj call process native →
      ∀ (lowered : FullSsa.Program) point,
        Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
          (linkExternal model.link) (some st.funIndex) = some lowered →
        call.entry lowered = some point →
        SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      ∃ s0, outer.related native s0 [] ∧ MachBoot i st call process s0) ∧
    -- local progress
    (∀ {t m owed}, outer.related t m owed →
      G i m →
      -- no `fault` ahead (F0's `NoFaultAhead`)
      (∀ k tr m', RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) m k tr m' →
        m'.outcome ≠ .fault) →
      ((∃ trace m', MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime m trace m') ∨
        (∃ last final, Ends i.arch i.abi i.prog (i.tbl World) m last final) ∨
        -- the middle terminals (F0's `MidStop`)
        Halts i.arch i.abi i.prog (i.tbl World) m ∨
        (∃ trace, StackExit i.arch i.abi i.prog (i.tbl World) m trace) ∨
        (∃ trace, MachEv.Killed i.arch i.abi i.prog (i.tbl World) m trace)) →
      (∃ events t', NativeEdge isa reds model obj t events t') ∨
        (∃ last final, EventFinal model.abi t last final) ∨ model.abi.failStopAt t.cpu ∨
          ∃ e, model.abi.envEndAt t.cpu t.world e) ∧
    -- the worlds agree: a related native state is in the machine state's world
    (∀ {t m owed}, outer.related t m owed → t.world = m.proc.world)

/-- `NativeMachEvConclAt` with its instance named: what `NativeMachEvConclAt` says of some instance, said of
`i`, and the same of the other starts `Start` (`BOOT-CLOSURE`: a process that starts at a local fun, which no
exported call names). The x86-64 hop proves it at the instance of the validated encoding (`nativeMachEv_x86_enc`), which the CUT build's
second hop is asked at (`SelHopX86`). -/
def NativeMachEvConclFor {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (target : BeamcCore.Opt.Target) (st : Stages)
    (img obj : Image) (bootRet : BitVec 64) (literals : ConstArea)
    (i : MachEvInst) (G : MachEvInst → MachEv.State World → Prop)
    (Start : Nat → List FullVal → Process World → EventState isa.St World → Prop) : Prop :=
  InstanceOf target st img i ∧ i.prog.entryRet = bootRet ∧
    i.prog.literals = literals ∧
    -- the instance is a program the object describes (`ProgOfImage`: its return points' rows are
    -- the object's, what the second hop's collector walk `GuardLC` reads)
    ProgOfImage i.arch obj literals bootRet i.prog (i.tbl World) ∧
    -- what a literal's `LeaSym` loads represents the literal (LIT-VALUE-FROM-VERIFY (1), read by
    -- the second hop's `ConstLiteral` rows)
    LitSees st i.prog ∧
  ∃ outer : NativeHopAt isa reds model obj i (G i),
    -- boot
    (∀ call process native, model.boot obj call process native →
      ∀ (lowered : FullSsa.Program) point,
        Opt.Extracted.CoreToFullSsa.programExt (loweredProgram st.optimized st.low)
          (linkExternal model.link) (some st.funIndex) = some lowered →
        call.entry lowered = some point →
        SafeFrom (FullSsa.step model.runtime lowered) (State.initial point process call.args) →
      ∃ s0, outer.related native s0 [] ∧ MachBoot i st call process s0) ∧
    -- any other start of the runtime (`Start g args process native`: the native state enters function `g`)
    (∀ g args process native, Start g args process native →
      ∃ s0, outer.related native s0 [] ∧ MachBootAt i g args process s0) ∧
    -- local progress
    (∀ {t m owed}, outer.related t m owed →
      G i m →
      -- no `fault` ahead (F0's `NoFaultAhead`)
      (∀ k tr m', RelSeg (MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime) m k tr m' →
        m'.outcome ≠ .fault) →
      ((∃ trace m', MachEvStep i.arch i.abi i.prog (i.tbl World) model.runtime m trace m') ∨
        (∃ last final, Ends i.arch i.abi i.prog (i.tbl World) m last final) ∨
        -- the middle terminals (F0's `MidStop`)
        Halts i.arch i.abi i.prog (i.tbl World) m ∨
        (∃ trace, StackExit i.arch i.abi i.prog (i.tbl World) m trace) ∨
        (∃ trace, MachEv.Killed i.arch i.abi i.prog (i.tbl World) m trace)) →
      (∃ events t', NativeEdge isa reds model obj t events t') ∨
        (∃ last final, EventFinal model.abi t last final) ∨ model.abi.failStopAt t.cpu ∨
          ∃ e, model.abi.envEndAt t.cpu t.world e) ∧
    -- the worlds agree: a related native state is in the machine state's world
    (∀ {t m owed}, outer.related t m owed → t.world = m.proc.world)

theorem NativeMachEvConclFor.at {World : Type} {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {target : BeamcCore.Opt.Target} {st : Stages}
    {img obj : Image} {bootRet : BitVec 64} {literals : ConstArea} {i : MachEvInst}
    {G : MachEvInst → MachEv.State World → Prop}
    {Start : Nat → List FullVal → Process World → EventState isa.St World → Prop}
    (h : NativeMachEvConclFor isa reds model target st img obj bootRet literals i G Start) :
    NativeMachEvConclAt isa reds model target st img obj bootRet literals G :=
  let ⟨inst, ret, lits, progOf, sees, outer, boot, _, progress, worlds⟩ := h
  ⟨i, inst, ret, lits, progOf, sees, outer, boot, progress, worlds⟩

/-- The conclusion under a guard gives it under a stronger one: the instance, the relation and the
boot clause are the same. -/
theorem NativeMachEvConclAt.mono {World : Type} {isa : Spec.Mach.LTS} {reds : RedsBackend isa.St}
    {model : NativeModel isa.St World} {target : BeamcCore.Opt.Target} {st : Stages}
    {img obj : Image} {bootRet : BitVec 64} {literals : ConstArea}
    {G G' : MachEvInst → MachEv.State World → Prop}
    (h : NativeMachEvConclAt isa reds model target st img obj bootRet literals G)
    (weaker : ∀ i m, G' i m → G i m) :
    NativeMachEvConclAt isa reds model target st img obj bootRet literals G' := by
  obtain ⟨i, inst, ret, lits, progOf, sees, outer, boot, progress, worlds⟩ := h
  exact ⟨i, inst, ret, lits, progOf, sees, rankedSim_guardMono outer (fun h => weaker i _ h), boot,
    fun rel g => progress rel (weaker i _ g), fun rel => worlds rel⟩

/-- **The headline's conclusion**: the guard is `GuardLC` over the object's stack-map rows. -/
def NativeMachEvConcl {World : Type} (isa : Spec.Mach.LTS) (reds : RedsBackend isa.St)
    (model : NativeModel isa.St World) (target : BeamcCore.Opt.Target) (st : Stages)
    (img obj : Image) (bootRet : BitVec 64) (literals : ConstArea) : Prop :=
  NativeMachEvConclAt isa reds model target st img obj bootRet literals
    (fun i => GuardLC i.arch i.abi i.prog (i.tbl World) (objRows i.arch obj))

/-- **`Stmt.nativeMachEv`.** x86-64 (the AArch64 half of the headline is `certifiedX86Only_all`'s);
premises program-independent only. -/
def Stmt.nativeMachEv : Prop :=
  ∀ (World : Type) (obj : Image) (model : NativeModel (X86StOf obj.text obj.relocs) World)
      (prod : Production) (raw : List (Slice Std.U8))
      (witness : BeamcCore.Opt.witness.ProgramWitness) (st : Stages) (img : Image)
      (funs : FunSignatures) (bootRet : BitVec 64) (literals : ConstArea),
    CertifiedRun prod raw .LinuxX86_64 witness st img → DriverAgrees obj img → model.Coherent →
    model.BootsAtExports (x86RedsBackend obj.text).pc x86BootRet funs bootRet
      (fun _ args process s =>
        BootEntered.BootEnteredX86 Sim.F0.AbiWitness.abiReal literals args process s)
      obj.text.length →
    model.MarksRuntime x86View (RelocAtX86 obj.relocs) Arch.x86 Sim.F0.AbiWitness.abiReal
      literals obj.text.length bootRet.toNat →
    -- the runtime's atoms are the object's (`LoadsImage.loads`, META-LOAD) and its BIF table agrees
    -- with the compiler's BIF-first reading on them (`R-RT-BIFTABLE`, `LoadsImage.bifTable`)
    model.link.names = obj.atoms →
    Sim.BeamToSsa.LiftVisibleExports.OtpBifTableN model.link model.link.names →
    -- beamrt interns after the loader's table and reads names through it (`LoadsImage.interned`,
    -- META-RT; the headline's `interned`): the source unwraps `erlang:apply/2,3` by these names
    model.InternedAtomsAgree →
    -- THUNK-RETURN (META-RT): for every program the object describes (`ProgOfImage`)
    (∀ (prog : Prog) (tbl : AbiTable World), ProgOfImage Arch.x86 obj literals bootRet prog tbl →
      ThunkReturnX86 obj.text obj.relocs model.link.dataAddr model.abi model.runtime (x86RedsBackend obj.text)
        obj.redsSites Sim.F0.AbiWitness.abiReal prog tbl OpFactsX86Cert.x86CalleeSym x86Scratch (objRows Arch.x86 obj)) →
    -- LIT-VALUE-FROM-VERIFY (1) on the headline (`litSeesOfRun_all`, B3's `litSees_of_run`)
    LitSeesOfRun st model.link.dataAddr literals →
    -- SIGNAL-FETCH-COMMUTE, message half (named premise): the admitted BIFs commute with early
    -- fetches (`FETCH-LOCAL`, per admitted row). Messages and exits may arrive; a fetched exit
    -- ends the process inside the call (the per-row exit clause; `NO-EXIT-SIGNAL` lifted, #1947).
    model.runtime.ArrivalsOk (BeamcProofs.Sim.MachEv.linkF0Adm model.link.names) →
    NativeMachEvConcl (x86LTSR obj.text obj.relocs model.link.dataAddr) (x86RedsBackend obj.text) model .LinuxX86_64
      st img obj bootRet literals

end BeamcProofs.Top.General
