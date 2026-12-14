/-
# The hop over a `heap_check` row

The flight of a `HeapCheck` row (`Heap.lean`): elided or the inline check falling through complete
the instance with the source's step (`flight_next`); the cold path reaches the `GcAlloc` call
(`ColdCollect.cold_collect`), and every step of its row continues to the rejoin label, where the
instance completes owing nothing (the row's trace is `[]`, the source's `evGcSafepoint` is erased).

The `GcAlloc` row is a parameter here (`gcRow`: a collecting OSBODY row whose semantics emits
nothing and keeps the world), so this file does not depend on its definition in `abiTable`
(K2's statement batch, `RowSem.gcAlloc`); the hop instantiates it.
-/
import BeamcProofs.Sim.F0.HopRows
import BeamcProofs.Sim.F0.Heap
import BeamcProofs.Sim.F0.ColdCollect

open Aeneas Aeneas.Std

namespace BeamcProofs.Sim.F0

open beamc_core BeamcProofs.Spec FullMachine FullSsa BeamcProofs.Top
open BeamcCore.Opt
open BeamcProofs.Opt.FullPassSound (StepFn Segment eraseRuntimeEvents eraseRuntimeEvents_append)
open MachEv MachRel

variable {W : Type}

variable {arch : Arch} {abi : Abi} {prog : Prog} {cert : Cert} {bootSp : BitVec 64}
  {p : ssa.SsaProgram} {code : FullSsa.Program} {runtime : Runtime W}
  {thunkOf : Nat → Option ThunkKind} {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
  {exportOf : Nat → Nat → Nat → Option (BitVec 64)} {stop : MachEv.State W → Prop}
  {s : MachEv.State W} {t : FullMachine.State W} {fc : FuncCert} {rank : Nat → Nat}

/-- The `GcAlloc` row as the cold path uses it: a collecting OSBODY row whose semantics emits
nothing and keeps the world (`R-RT-GcAlloc`). -/
def GcRow (arch : Arch) (abi : Abi) (prog : Prog) (runtime : Runtime W)
    (thunkOf : Nat → Option ThunkKind) (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) : Prop :=
  ∃ sem, (abiTable (W := W) arch thunkOf unpack exportOf).row (.rt .GcAlloc) =
      osBodyRow true true [] (fun _ => 0) sem ∧
    ∀ s0 tr w s1, RowSem.holds arch abi prog runtime sem s0 tr w s1 → tr = [] ∧ w = s0.proc.world

/-- The source step of a `HeapCheck` row keeps the (empty) stack. -/
theorem heap_stack {words : Nat} (stk : t.stack = [])
    (row : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.prim ⟨.gcSafepoint words, [], [], none⟩))
    {tr : Trace} {t' : FullMachine.State W} (step : FullSsa.step runtime code t = .next tr t') :
    t'.stack = [] := by
  obtain ⟨tr2, t2, step2, -, -, -, -, -, hstack2, -, -⟩ := step_heap runtime code t row
  rw [step] at step2
  cases step2
  rw [hstack2, stk]

/-- Owing nothing is realized at once. -/
theorem realized_nil (t : FullMachine.State W) :
    Realized (stepEdge (resumeStep (FullSsa.step runtime code)))
      (stepEnds (resumeStep (FullSsa.step runtime code))) t [] :=
  ⟨0, [], t, .nil t, .inl (by simp [eraseRuntimeEvents])⟩

/-- **`heap_check`.** -/
theorem flight_heap (ok : HopCore W arch abi prog cert p code thunkOf unpack exportOf)
    (gcRow : GcRow arch abi prog runtime thunkOf unpack exportOf)
    (hHalt : ∀ m, Halts arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) m → stop m)
    (at_ : At arch abi prog cert bootSp runtime code s t fc)
    (ih : IH arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop s t rank)
    {words : Nat} {ops moves : List mach.MachOp} {k : Nat}
    (row : (code.blocks fc.modAtom)[t.frame.point.pc]? =
      some (.prim ⟨.gcSafepoint words, [], [], none⟩))
    (rok : HeapRowOk arch abi prog s.func fc t.frame.point.pc ops moves k)
    (coldOk : ∀ (s0 s1 heap ctx : Std.U8) (off loff : Std.I32) (cold : Std.U32) (kc : Nat),
      ops[k + moves.length]? = some (.Lea s0 heap off) →
      ops[k + moves.length + 1]? = some (.Load s1 ctx loff) →
      ops[k + moves.length + 3]? = some (.Jcc .Ugt cold) → LabelAt ops cold kc →
      ColdOk arch abi prog (abiTable (W := W) arch thunkOf unpack exportOf) .GcAlloc s.func fc
        t.frame.point.pc moves (fun r => r = s0.val ∨ r = s1.val) kc (k + moves.length + 4))
    (rk : fc.opAt (t.frame.point.pc + 1) = fc.opAt t.frame.point.pc →
      rank (t.frame.point.pc + 1) < rank t.frame.point.pc) :
    ∃ b, HopFlight arch abi prog cert bootSp thunkOf unpack exportOf runtime code stop (4, b) s t
      [] := by
  have row' : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.prim ⟨.gcSafepoint words, [], [], none⟩) := by rw [at_.mod]; exact row
  have parity := ((ok.certWf s.func fc at_.hfc).2).parity
  rcases rok.shape with elided | ⟨s0, s1, heap, ctx, off, loff, cold, back, kc, full⟩
  · obtain ⟨tr, t', step, htr, hpoint, s', run, rel'⟩ :=
      heap_elided (tbl := abiTable (W := W) arch thunkOf unpack exportOf) runtime code ok.archOk
        ok.abiOk ok.hv ok.pok ok.fits at_.rel at_.hfc at_.top row' rok elided
    exact flight_next at_ ih step htr (heap_stack at_.stk row' step) run rel'
      (by rw [hpoint]; exact rk)
  · obtain ⟨tr, t', step, htr, hpoint, hot | ⟨mc, run1, hkc, hc⟩⟩ :=
      heap_full (tbl := abiTable (W := W) arch thunkOf unpack exportOf) runtime code ok.archOk
        ok.abiOk ok.hv ok.pok ok.fits at_.rel at_.hfc at_.top row' rok full
    · obtain ⟨s', run, rel'⟩ := hot
      exact flight_next at_ ih step htr (heap_stack at_.stk row' step) run rel'
        (by rw [hpoint]; exact rk)
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, hlea, hload, -, hjcc, hcold, -⟩ := full
      obtain ⟨sem, hrow, hsem⟩ := gcRow
      obtain ⟨tr', t'', step', htr', hpoint', hregs, hhand, hcaught, hstack, hworld, hmail⟩ :=
        step_heap runtime code t row'
      rw [step] at step'
      cases step'
      have cs : ColdStart arch abi prog s moves (fun r => r = s0.val ∨ r = s1.val) mc :=
        { pinned := hc.pinned, view := hc.view, untouched := hc.untouched, env := hc.env
          words := fun l lok notA nn => hc.words l lok
            (fun r e => ⟨fun h => notA r e (.inl h), fun h => notA r e (.inr h)⟩) nn }
      obtain ⟨sc, run2, callee, site, chain, post⟩ :=
        cold_collect runtime hrow hsem ok.archOk ok.abiOk ok.hv ok.pok ok.fits at_.rel parity
          at_.hfc at_.top hpoint' hregs hhand hcaught hstack hworld hmail cs hkc
          (coldOk s0 s1 heap ctx off loff cold kc hlea hload hjcc hcold)
      have stk'' := heap_stack at_.stk row' step
      have seg : Segment (resumeStep (FullSsa.step runtime code)) t 1 (tr ++ []) t' :=
        .cons (resumeStep_next step) (.nil t')
      have safe' := safe_after at_.safe seg
      have runC := run1.trans run2
      have running := Run.running_of_callee runC at_.rel.running callee
      have noExit : sc.proc.pendingExit = none := by
        rw [Run.pendingExit runC]; exact at_.noExit
      have callAt := MFlight.atCall (archOk := ok.archOk) (low := FullSsa.step runtime code)
        (R := HopR arch abi prog cert bootSp runtime code) (stop := stop) (s := t) (owed := [])
        running callee site chain noExit (fun h => (h rfl).elim)
        (.inr (hHalt sc ⟨running, _, callee, site, by rw [hrow]; rfl⟩)) (a := 3) (fun trY sy sat => by
          obtain ⟨rfl, sf, run3, rel3⟩ := post trY sy sat
          have done : Completes (FullSsa.step runtime code)
              (HopR arch abi prog cert bootSp runtime code) t ([] ++ []) sf :=
            ⟨1, tr ++ [], t', Nat.one_pos, seg, by rw [List.append_nil, htr]; rfl, rel3, stk'',
              safe'⟩
          exact MFlight.postRun (fun _ => realized_nil t) at_.kept 3 run3 rfl done)
      obtain ⟨b, h⟩ := MFlight.ofRun (fun h => (h rfl).elim) runC (by simp) callAt
      exact ⟨b, h⟩

end BeamcProofs.Sim.F0
