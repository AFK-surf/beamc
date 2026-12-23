/-
# `machSim`, narrow: the MachEv → lowered FullSsa hop for every strictly checked program

The closure path of the selection segment (V2, 12-12): the certified build accepts a function only
on `check_func_cert`'s verdict (`mach_verify/cert.rs`), whose rows are exactly F0's
(`RowCert`: line, const, reds_check, jump, return, raise, tail_mfa) plus local tail calls
(`TailRowCert`); it rejects every non-tail call (`ret_op_at = NONE`, `loc_across = []`). So the
narrow `machSim` is `f0_hopT` (tails on) for a general program: no new simulation, only the
premises `HopOkT True` assembled for the certified run.

* The program: any `Prog` (K2's `InstanceOf` fixes it from the certified run: `Top/MachEvInst.lean`);
  the only layout fact the hop reads beyond `Checked` is `xretNotEntry` (`beamc_xret` is not an
  x-entry, `ProgOk.xret`).
* `Checked`: what the certified build's strict gate gives, field by field the premises of
  `HopOkT` that depend on the program. Its sources: P2's `checkFunc_sound` / `checkFunc_wf` (rows,
  entries, the decidable fields of `Cert.WellFormed`, labels, `FrameFits`), the placement lemma
  (P1, `Placed`), V2's `strictChecked` (#1273: every function passed `check_func_cert`), and the
  tail rows' link facts.
* `hopOkT_of_checked` / `machSim_narrow` / `machSim_narrow_live`: the assembly, the hop, and the
  hop with liveness (`MidStop`: `Halts` or `StackExit` are the permitted middle terminals; K2).

Named premises that stay premises: `TraceReprTotal`
(R-RT-Raise, liveness only), `xretNe` (the image's `beamc_xret` offset is not 0). `ApplyMfaPacked`
resolves an F0 builtin to its BIF branch first (`RowSem.applyMfa`, #1320), so no premise on the
builtins' exports is needed.
-/
import BeamcProofs.Sim.F0.Hop
import BeamcProofs.Sim.F0.AbiWitness
import BeamcProofs.Sim.F0.HeapFacts

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.Narrow

open beamc_core BeamcProofs.Spec FullMachine FullSsa BeamcProofs.Top
open BeamcCore.Opt
open MachEv MachRel BeamcProofs.Sim.F0

variable {W : Type}

/-! ## What the strict gate gives -/

/-- **The program-dependent premises of the hop** (`HopOkT True` but the model clauses), as the
certified build's strict gate gives them. -/
structure Checked (W : Type) (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert)
    (p : ssa.SsaProgram) (funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable)
    (code : FullSsa.Program) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop where
  /-- P2 `checkFunc_wf` (decidable fields) and P1's placement lemma (`Placed`). -/
  certWf : Cert.WellFormed arch prog p funIndex code cert
  /-- P2 `checkFunc_sound` (the entry template). -/
  entries : ∀ g fc, cert.funcs g = some fc →
    EntryCert arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) g fc
  /-- P2 `checkFunc_sound` (`RowCert ∨ LocalTail`), with the tail rows' link facts. -/
  rows : F0RowsT True arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) unpack p code
    cert
  /-- P2 (`cert.rs`: labels bound once). -/
  labels : ∀ (g : Nat) (ops : List mach.MachOp), prog.funcs[g]? = some ops → LabelsUnique ops
  /-- P2 `checkFunc_wf` (`feat/p2-cert-framefits`). -/
  fits : prog.FrameFits arch
  /-- `CERT-TERM-COVER` (`checkFunc_cover`): every row of a certified function, its terminator rows
  included, is a certified boundary (`check_row` rejects `op_at = NONE`) or the row of a `Branch`,
  which the comparison's row before it covers (`branch_row`). Not in
  `FuncCert.WellFormed`, so the pinned hand witnesses keep their certificates' fields (lead 12-17
  03:35, option (B)); consumer V5's `BifKeysF0.f0Builtin_of_hasKey`. -/
  certCover : ∀ g fc, cert.funcs g = some fc → ∀ pc, fc.RowAt pc → (fc.opAt pc).isSome ∨
    ∃ c yes ys no ns, fc.TermAt pc (.Branch c yes ys no ns)
  /-- No dense jump-table dispatch (MACHEV-JUMP-TABLE): the strict check refuses a function with
  jump tables (`certify`), and the program's tables are the selected program's
  (`InstanceOf.denseTables`). -/
  noDense : ∀ f pc, prog.denseAt f pc = none

/-- **The hop's premises for a strictly checked program.** -/
theorem hopOkT_of_checked {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
    {p : ssa.SsaProgram} {code : FullSsa.Program} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (xretNotEntry : prog.funcAt prog.xret = none)
    (chk : Checked W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (xretNe : prog.xret ≠ 0)
    (linked : ∃ e, BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt p e funIndex = some code) :
    HopOkT True W arch abi prog cert p funIndex code thunkOf unpack exportOf where
  archOk := archOk
  abiOk := abiOk
  hv := f0_hv
  functional := f0_functional
  notNonValue := f0_notNonValue
  pok := ⟨chk.labels, xretNotEntry, chk.noDense⟩
  fits := chk.fits
  certWf := chk.certWf
  entries := chk.entries
  xretNe := xretNe
  rows := chk.rows
  linked := fun _ => linked

/-- `FrameEnterTotal` on the two native targets, from `FrameFits`. -/
theorem frameEnterTotal_of {arch : Arch} {prog : Prog} (real : arch = Arch.x86 ∨ arch = Arch.a64)
    (fits : prog.FrameFits arch) : FrameEnterTotal arch prog := by
  rcases real with rfl | rfl
  · exact frameEnterTotal_x86 fits
  · exact frameEnterTotal_a64 fits

/-- **`machSim`, narrow.** For a strictly checked program, from every boot state a ranked
simulation of `MachEv` into the resumed lowered program, related at the boot state and the initial
source state with nothing owed, whose related states satisfy the call-site guard (`f0_hopT`'s
conclusion, the second hop of `BackendSim.simulates`). -/
theorem machSim_narrow {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
    {p : ssa.SsaProgram} {code : FullSsa.Program} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {runtime : Runtime W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (real : arch = Arch.x86 ∨ arch = Arch.a64)
    (xretNotEntry : prog.funcAt prog.xret = none)
    (chk : Checked W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (xretNe : prog.xret ≠ 0)
    (linked : ∃ e, BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt p e funIndex = some code)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      ∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m :=
  f0_hopT (hopOkT_of_checked archOk abiOk xretNotEntry chk xretNe linked) applyFree exportsFree
    (frameEnterTotal_of real chk.fits) init hfc boot one safe

/-- **`machSim`, narrow, with liveness** (`f0_hop_liveT`): the hop of `machSim_narrow`, whose
related states each take a step, end, or are at a permitted middle terminal (`MidStop`: a
runtime fail-stop `Halts` or the stack-reservation exit `StackExit`); otherwise the lowered
program gets stuck, which `SafeFrom` excludes. -/
theorem machSim_narrow_live {funIndex : Option BeamcProofs.Opt.Extracted.CoreToFullSsa.FunIndexTable} {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
    {p : ssa.SsaProgram} {code : FullSsa.Program} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {runtime : Runtime W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (real : arch = Arch.x86 ∨ arch = Arch.a64)
    (xretNotEntry : prog.funcAt prog.xret = none)
    (chk : Checked W arch abi prog cert p funIndex code thunkOf unpack exportOf)
    (xretNe : prog.xret ≠ 0)
    (linked : ∃ e, BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt p e funIndex = some code)
    (applyFree : F0ApplyFree runtime prog) (exportsFree : ExportsApplyFree runtime code)
    (traces : TraceReprTotal abi)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog runtime s0 fc process args)
    (one : runtime.ArrivalsOk prog.f0Adm)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (EndsUpTo (stepEnds (resumeStep (FullSsa.step runtime code)))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      (∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m) ∧
      ∀ {m s owed}, hop.related m s owed →
        (¬ ∃ trace m', MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf)
          runtime m trace m') →
        (¬ ∃ last final, MachEv.Ends arch abi prog
          (abiTable (W := W) arch thunkOf unpack exportOf) m last final) →
        ¬ MidStop arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m →
        ∃ n trace s', BeamcProofs.Opt.FullPassSound.Segment (resumeStep (FullSsa.step runtime code))
          s n trace s' ∧ FullSsa.step runtime code s' = .stuck :=
  f0_hop_liveT (hopOkT_of_checked archOk abiOk xretNotEntry chk xretNe linked) applyFree exportsFree
    traces (frameEnterTotal_of real chk.fits) init hfc boot one safe

/-- **No x-entry ahead** (`machSim_no_xentry`, V5): along every `MachEv` path from a state the hop
relates, no reachable running state is at a `CallInd`, and a `TailJmpInd` there holds
`beamc_xret`, which is no function's entry. So no `callInd` edge and no `tailInd` edge to a
function is ever taken. From the hop's guard (`MachEv.Guard`'s `NoIndirect`, K2 #1361) at every
state the path reaches (`RankedSimulationRel.replay`) and `funcAt xret = none`. -/
theorem machSim_no_xentry {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {S : Type} {srcEdge : S → Trace → S → Prop}
    {srcEnds : S → Trace → Final → Prop}
    (hop : RankedSimulationRel (MachEvStep arch abi prog tbl runtime) (MachEv.Ends arch abi prog tbl)
      srcEdge srcEnds)
    (hopGuard : ∀ {m s owed}, hop.related m s owed → MachEv.Guard arch abi prog tbl m)
    (xretNotEntry : prog.funcAt prog.xret = none)
    {m : MachEv.State W} {s : S} {owed : Trace} (related : hop.related m s owed)
    {k : Nat} {trace : Trace} {m' : MachEv.State W}
    (path : RelSeg (MachEvStep arch abi prog tbl runtime) m k trace m')
    (running : m'.outcome = .running) :
    (∀ r n, prog.opAt m'.func m'.m.pc ≠ some (.CallInd r n)) ∧
      ∀ r, prog.opAt m'.func m'.m.pc = some (.TailJmpInd r) →
        prog.funcAt (m'.m.regs r.val) = none := by
  obtain ⟨_, _, _, _, _, related', _, _⟩ := hop.replay path related
  obtain ⟨-, -, -, -, noInd⟩ := hopGuard related'
  obtain ⟨noCall, tail, -⟩ := noInd running
  exact ⟨noCall, fun r h => by rw [tail r h]; exact xretNotEntry⟩

/-- The edge form: from a reachable state no `MachEv` step is a `callInd` or a `tailInd` to a
function (both need the op and, for `tailInd`, `funcAt` of the register to be some function). -/
theorem machSim_no_xentry_edge {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
    {runtime : Runtime W} {S : Type} {srcEdge : S → Trace → S → Prop}
    {srcEnds : S → Trace → Final → Prop}
    (hop : RankedSimulationRel (MachEvStep arch abi prog tbl runtime) (MachEv.Ends arch abi prog tbl)
      srcEdge srcEnds)
    (hopGuard : ∀ {m s owed}, hop.related m s owed → MachEv.Guard arch abi prog tbl m)
    (xretNotEntry : prog.funcAt prog.xret = none)
    {m : MachEv.State W} {s : S} {owed : Trace} (related : hop.related m s owed)
    {k : Nat} {trace : Trace} {m' : MachEv.State W}
    (path : RelSeg (MachEvStep arch abi prog tbl runtime) m k trace m') :
    (¬ ∃ r sp, m'.outcome = .running ∧ prog.opAt m'.func m'.m.pc = some (.CallInd r sp)) ∧
      ¬ ∃ r f, m'.outcome = .running ∧ prog.opAt m'.func m'.m.pc = some (.TailJmpInd r) ∧
        prog.funcAt (m'.m.regs r.val) = some f := by
  refine ⟨fun ⟨r, sp, run, h⟩ => ?_, fun ⟨r, f, run, h, hf⟩ => ?_⟩
  · exact (machSim_no_xentry hop hopGuard xretNotEntry related path run).1 r sp h
  · have := (machSim_no_xentry hop hopGuard xretNotEntry related path run).2 r h
    rw [this] at hf
    cases hf

end BeamcProofs.Sim.F0.Narrow
