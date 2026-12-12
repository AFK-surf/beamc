/-
# `machSim`, narrow: the MachEv → lowered FullSsa hop for every strictly checked program

The closure path of the selection segment (V2, 12-12): the certified build accepts a function only
on `check_func_cert`'s verdict (`mach_verify/cert.rs`), whose rows are exactly F0's
(`RowCert`: line, const, reds_check, jump, return, raise, tail_mfa) plus local tail calls
(`TailRowCert`); it rejects every non-tail call (`ret_op_at = NONE`, `loc_across = []`). So the
narrow `machSim` is `f0_hopT` (tails on) for a general program: no new simulation, only the
premises `HopOkT True` assembled for the certified run.

* `progOf`: the `Prog` of a selected program (`progS` of `WitnessStF0` for any program). Read from
  the selection: the ops, `frameSize`, `savedCsrMask`, `modAtom`, `stackRoots` (the roots of the
  safepoint each `CallFunc` / `CallRt` names) and `atomName`. Parameters: `xret` (the
  `beamc_xret` symbol, from the image), `retAddr` / `entryRet` (the layout and META-RT: the hop
  holds for every value, `MachRel.ras` only compares them). Modelled, as in F0 (`F0-PROG-FUNCAT`):
  `consts`, `literals`, `funcAt` (constantly `none`: the narrow rows make no indirect call into
  compiled code, so `ProgOk.xret` holds) and `bifOfKey` (no direct BIF call).
* `Checked`: what the certified build's strict gate gives, field by field the premises of
  `HopOkT` that depend on the program. Its sources: P2's `checkFunc_sound` / `checkFunc_wf` (rows,
  entries, the decidable fields of `Cert.WellFormed`, labels, `FrameFits`), the placement lemma
  (P1, `Placed`), V2's `strictChecked` (#1273: every function passed `check_func_cert`), and the
  tail rows' link facts.
* `hopOkT_of_checked` / `machSim_narrow`: the assembly, and the hop.

Named premises that stay premises: `ExitStacktraceErased` (temporary, as F0), `bifOnly`
(`F0ApplyBifOnly`: the builtins a `tail_mfa` row may call have no compiled export; a model clause,
V2's narrow closure table), `xretNe` (the image's `beamc_xret` offset is not 0).
-/
import BeamcProofs.Sim.F0.Hop
import BeamcProofs.Sim.F0.AbiWitness
import BeamcProofs.Sim.F0.HeapFacts
import BeamcCore.Mach.Types

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0.Narrow

open beamc_core BeamcProofs.Spec FullMachine FullSsa BeamcProofs.Top
open BeamcCore.Opt
open MachEv MachRel BeamcProofs.Sim.F0

variable {W : Type}

/-! ## The `Prog` of a selected program -/

/-- A `StackMap` root's location (`GcLocKind`): a register or a frame slot; the saved-CSR mask is
metadata, not a location. -/
def flocOf (r : beamc_core.abi.StackMapRoot) : Option FLoc :=
  match r.loc_kind with
  | .StackSlot => some (.slot r.reg_or_slot.val.toNat)
  | .PhysReg => some (.reg r.reg_or_slot.val.toNat)
  | .SavedCsrMask => none

/-- The safepoint the call op before op `k` names (`none` when op `k - 1` is not a call). -/
def callSafepoint (f : BeamcCore.Mach.mach.PhysMachFunction) : Nat → Option Std.U32
  | 0 => none
  | k + 1 => match f.ops.val[k]? with
    | some (.CallFunc _ sp) => some sp
    | some (.CallRt _ sp) => some sp
    | _ => none

/-- The `StackMap` row of the call returning to op `k` of function `g`. -/
def stackRootsOf (mfs : List BeamcCore.Mach.mach.PhysMachFunction) (g k : Nat) :
    Option (List FLoc) := do
  let f ← mfs[g]?
  let sp ← callSafepoint f k
  let row ← f.safepoints.val[sp.val]?
  some (row.roots.val.filterMap flocOf)

/-- **The `Prog` of a selected program** `mfs` with atom table `atoms`. -/
def progOf (mfs : List BeamcCore.Mach.mach.PhysMachFunction) (atoms : List String)
    (xret : BitVec 64) (retAddr : Nat → Nat → BitVec 64) (entryRet : BitVec 64) : Prog where
  funcs := mfs.map (·.ops.val)
  consts _ := {}
  savedCsrMask g := ((mfs[g]?).map (·.saved_csr_mask.val)).getD 0
  frameSize g := ((mfs[g]?).map (·.frame_size.val)).getD 0
  funcAt _ := none
  xret := xret
  retAddr := retAddr
  entryRet := entryRet
  literals _ := none
  stackRoots := stackRootsOf mfs
  modAtom g := ((mfs[g]?).map (·.mod_atom.val)).getD 0
  bifOfKey _ := none
  atomName n := atoms.getD n ""

/-- `ProgOk` of `progOf`: the labels from the checker, `xret` because `funcAt` is empty. -/
theorem progOk_progOf {mfs : List BeamcCore.Mach.mach.PhysMachFunction} {atoms : List String}
    {xret : BitVec 64} {retAddr : Nat → Nat → BitVec 64} {entryRet : BitVec 64}
    (labels : ∀ (g : Nat) (ops : List mach.MachOp),
      (progOf mfs atoms xret retAddr entryRet).funcs[g]? = some ops → LabelsUnique ops) :
    ProgOk (progOf mfs atoms xret retAddr entryRet) :=
  ⟨labels, rfl⟩

/-! ## What the strict gate gives -/

/-- **The program-dependent premises of the hop** (`HopOkT True` but the model clauses), as the
certified build's strict gate gives them. -/
structure Checked (W : Type) (arch : Arch) (abi : Abi) (prog : Prog) (cert : Cert)
    (p : ssa.SsaProgram) (code : FullSsa.Program) (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop where
  /-- P2 `checkFunc_wf` (decidable fields) and P1's placement lemma (`Placed`). -/
  certWf : Cert.WellFormed arch prog p code cert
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

/-- **The hop's premises for a strictly checked program.** -/
theorem hopOkT_of_checked {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
    {p : ssa.SsaProgram} {code : FullSsa.Program} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (funcAt : ∀ a, prog.funcAt a = none)
    (chk : Checked W arch abi prog cert p code thunkOf unpack exportOf)
    (bifOnly : F0ApplyBifOnly prog exportOf) (xretNe : prog.xret ≠ 0)
    (linked : ∃ e, BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt p e = some code) :
    HopOkT True W arch abi prog cert p code thunkOf unpack exportOf where
  archOk := archOk
  abiOk := abiOk
  hv := f0_hv
  functional := f0_functional
  notNonValue := f0_notNonValue
  pok := ⟨chk.labels, funcAt _⟩
  fits := chk.fits
  certWf := chk.certWf
  entries := chk.entries
  bifOnly := bifOnly
  xretNe := xretNe
  rows := chk.rows
  linked := fun _ => linked

/-- **`machSim`, narrow.** For a strictly checked program, from every boot state a ranked
simulation of `MachEv` into the resumed lowered program, related at the boot state and the initial
source state with nothing owed, whose related states satisfy the call-site guard (`f0_hopT`'s
conclusion, the second hop of `BackendSim.simulates`). -/
theorem machSim_narrow {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert}
    {p : ssa.SsaProgram} {code : FullSsa.Program} {thunkOf : Nat → Option ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {runtime : Runtime W}
    (archOk : ArchOk arch) (abiOk : AbiOk abi) (funcAt : ∀ a, prog.funcAt a = none)
    (chk : Checked W arch abi prog cert p code thunkOf unpack exportOf)
    (bifOnly : F0ApplyBifOnly prog exportOf) (xretNe : prog.xret ≠ 0)
    (linked : ∃ e, BeamcProofs.Opt.Extracted.CoreToFullSsa.programExt p e = some code)
    (erased : ExitStacktraceErased abi)
    {s0 : MachEv.State W} {f : Nat} (init : Init arch abi prog f s0) {fc : FuncCert}
    (hfc : cert.funcs s0.func = some fc) {process : Process W} {args : List FullVal}
    (boot : BootOk arch abi prog s0 fc process args)
    (safe : SafeFrom (FullSsa.step runtime code)
      (State.initial ⟨fc.modAtom, fc.base⟩ process args)) :
    ∃ hop : RankedSimulationRel
        (MachEvStep arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) runtime)
        (MachEv.Ends arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf))
        (stepEdge (resumeStep (FullSsa.step runtime code)))
        (stepEnds (resumeStep (FullSsa.step runtime code))),
      hop.related s0 (State.initial ⟨fc.modAtom, fc.base⟩ process args) [] ∧
      ∀ {m s owed}, hop.related m s owed →
        MachEv.Guard arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m :=
  f0_hopT (hopOkT_of_checked archOk abiOk funcAt chk bifOnly xretNe linked) erased init hfc boot
    safe

/-- `progOf`'s `funcAt` is empty. -/
theorem progOf_funcAt {mfs : List BeamcCore.Mach.mach.PhysMachFunction} {atoms : List String}
    {xret : BitVec 64} {retAddr : Nat → Nat → BitVec 64} {entryRet : BitVec 64} (a : BitVec 64) :
    (progOf mfs atoms xret retAddr entryRet).funcAt a = none :=
  rfl

end BeamcProofs.Sim.F0.Narrow
