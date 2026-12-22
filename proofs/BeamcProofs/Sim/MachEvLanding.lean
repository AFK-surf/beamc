import BeamcProofs.Sim.MachEv

/-!
# What the second hop guarantees of a related `MachEv` state (owner K2)

`LandingVal`: at a top-level return with no pending exit, the returned word represents a value
in the state's own view, or is `THE_NON_VALUE` with an exception recorded in `ctx`. `GuardL`: the
call-site guard and `LandingVal`, the predicate the first hop's related states satisfy and the
second hop provides (`machSim_narrow_live` with `flight_landing`, G4-try).
-/

namespace BeamcProofs.Sim.MachEv

variable {W : Type}

/-- **A returned state's result is representable in its own view.** -/
def LandingVal (arch : Arch) (mabi : MachEv.Abi) (prog : Prog) (s : State W) : Prop :=
  ∀ w, s.outcome = .returned w → s.proc.pendingExit = none →
    (w ≠ theNonValue → ∃ v, FullRepr (heapView arch prog s) w v) ∧
    (w = theNonValue → ctxWord mabi s .excClass ≠ 0 → ∃ e, ExcOf arch mabi prog s e)

/-- **What the second hop guarantees of each related `MachEv` state**: the call-site guard and,
at a top-level return, a representable result (`LandingVal`; both from the second hop's
relation, `machSim_narrow`: a returned state's flight ends with `Ends`, whose `FullRepr` /
`ExcOf` it built). -/
def GuardL (arch : Arch) (mabi : MachEv.Abi) (prog : Prog) (tbl : AbiTable W) (s : State W) : Prop :=
  Guard arch mabi prog tbl s ∧ LandingVal arch mabi prog s

/-! ## The first hop's own guard (CUT-CALLXRET-PLAN)

The native first hop never needs `NoIndirect`'s ban on `CallInd`: it has a plan for a `CallInd` to a
function (`callIndGen_plan`) and to `beamc_xret` (`callXretGen_plan`), and for a `TailJmpInd` to
either. The only op it has no plan for is a dense jump-table dispatch. So it asks `GuardHop`: `Guard`
with `NoIndirect` cut down to `NoDense`. The narrow build's `Guard` gives it (`GuardHop.of_guard`); a
CUT run meets it at the T8 call's `CallInd cret`, where `Guard` is false. -/

/-- **No dense jump-table dispatch** at a running state (`NoIndirect`'s last clause). -/
def NoDense (prog : Prog) (s : State W) : Prop :=
  s.outcome = .running → ∀ r, prog.opAt s.func s.m.pc = some (.TailJmpInd r) →
    prog.denseAt s.func s.m.pc = none

/-- **What the first hop asks of a related state**: `Guard` with `NoDense` for `NoIndirect`. -/
def GuardHop (arch : Arch) (mabi : MachEv.Abi) (prog : Prog) (tbl : AbiTable W) (s : State W) : Prop :=
  (∀ c, tbl.calleeAt prog s.func s.m.pc = some c → CallSiteOk arch mabi prog (tbl.row c) c s) ∧
    StoreKept mabi prog s ∧ RetKept arch prog s ∧ CanStep arch mabi prog tbl s ∧ NoDense prog s

theorem GuardHop.of_guard {arch : Arch} {mabi : MachEv.Abi} {prog : Prog} {tbl : AbiTable W}
    {s : State W} (h : Guard arch mabi prog tbl s) : GuardHop arch mabi prog tbl s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun run => (h.2.2.2.2 run).2.2⟩

/-- At an op that is no `CallInd` and no `TailJmpInd`, the first hop's guard is `Guard` (what a
runtime contract such as `ThunkReturnX86` is stated with). -/
theorem GuardHop.toGuard {arch : Arch} {mabi : MachEv.Abi} {prog : Prog} {tbl : AbiTable W}
    {s : State W} (h : GuardHop arch mabi prog tbl s) {op : beamc_core.mach.MachOp}
    (hop : prog.opAt s.func s.m.pc = some op) (h1 : ∀ r n, op ≠ .CallInd r n)
    (h2 : ∀ r, op ≠ .TailJmpInd r) : Guard arch mabi prog tbl s :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, noIndirect_of_op hop h1 h2⟩

/-- `GuardL` with the first hop's guard. -/
def GuardHopL (arch : Arch) (mabi : MachEv.Abi) (prog : Prog) (tbl : AbiTable W) (s : State W) : Prop :=
  GuardHop arch mabi prog tbl s ∧ LandingVal arch mabi prog s

end BeamcProofs.Sim.MachEv
