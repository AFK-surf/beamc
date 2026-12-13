import BeamcProofs.Sim.F0.TailMfa

/-!
# The BIF barrier of the cut checker: both sides call the same builtin (class 1/2, P1 calibration)

The core of `barrier_bif_sound` / `tailBif_exit_sound` (cut rule sheet r2, classes 1 and 2),
stated at the `MachEv` row / `FullSsa` step level, independent of how the cut walk
instantiates its invariant (`RouteB/Checker/MachInv.lean`):

* `argsRepr_functional`: two decodings of the same argument words are the same values;
* `applyMfa_builtin_agrees`: at an `ApplyMfaPacked` call that resolves an F0 builtin (the
  `MachEv` row `RowSem.applyMfa`), whose argument words decode to the source's argument values,
  the machine's builtin step is the source's (`runtime.bifStep` on the same world, module,
  name and values): same outcome, same world after, same trace;
* `tailBif_top_agrees`: with the source's top-level `callImport m f args .tail` (`step_tail_bif`),
  the source ends `.done` with exactly the trace the machine's call emitted, followed by
  `[.evReturn v]` / `[.evExit e]`, where `v` / `e` is the machine call's outcome.

The checker side (that `pair_barrier` + `words_equal` give the word premises) is the walk
invariant's (`HoldsM`, V2's rule 5); the MachEv row is the `ApplyMfaPacked` thunk's.
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.RouteB.Checker.BarrierBif

open beamc_core BeamcProofs.Spec FullMachine FullSsa
open BeamcProofs.Sim BeamcProofs.Sim.MachEv BeamcProofs.Sim.F0
open BeamcProofs.Opt.FullPassSound (eraseRuntimeEvents)

variable {W : Type}

/-- Two decodings of the same argument words are the same values (`FullRepr` functional). -/
theorem argsRepr_functional (functional : FullReprFunctional) {h : HeapView} :
    ∀ {ws : List (BitVec 64)} {vs vs' : List FullVal}, ArgsRepr h ws vs → ArgsRepr h ws vs' →
      vs = vs'
  | [], [], [], .nil, .nil => rfl
  | _ :: _, _ :: _, _ :: _, .cons hv hs, .cons hv' hs' => by
    rw [functional _ _ _ _ hv hv', argsRepr_functional functional hs hs']

/-- **The `ApplyMfaPacked` row at an F0 builtin is the source's builtin step.** The machine row
(`RowSem.holds … (.applyMfa …)`) on a packed name that resolves an F0 builtin, whose `ctx` x
register words decode to the source's values `vals`, runs `runtime.bifStep` on exactly the
source's request: the outcome, world and trace are the source's, and the result is where the
resolver puts it (`beamc_xret` in the return register, the value in x register 0; or `0` with
the exception). -/
theorem applyMfa_builtin_agrees (functional : FullReprFunctional)
    {arch : Arch} {abi : Abi} {prog : Prog} {runtime : Runtime W}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {s s' : MachEv.State W} {tr : Trace} {w₁ : W}
    (row : RowSem.holds arch abi prog runtime (.applyMfa unpack exportOf) s tr w₁ s')
    {m f : Nat} {vals : List FullVal}
    (hname : unpack (arch.arg s.m 1) = some (m, f, vals.length))
    (f0 : F0Builtin (prog.atomName m) (prog.atomName f) vals.length)
    (args : ArgsRepr (heapView arch prog s)
      ((List.range vals.length).map (fun i => ctxWord abi s (.xReg i))) vals) :
    ∃ outcome, runtime.bifStep s.proc.world (prog.modAtom s.func) m f vals = (outcome, w₁, tr) ∧
      match outcome with
      | .returned v => s'.m.regs arch.retReg = prog.xret ∧
          FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg 0)) v
      | .raised e => s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' e := by
  obtain ⟨m', f', n, hun, -, hres⟩ := row
  rw [hname] at hun
  obtain ⟨rfl, rfl, rfl⟩ : m = m' ∧ f = f' ∧ vals.length = n := by
    simp only [Option.some.injEq, Prod.mk.injEq] at hun; exact ⟨hun.1, hun.2.1, hun.2.2⟩
  rw [if_pos f0] at hres
  obtain ⟨vals', outcome, hargs, hstep, hout⟩ := hres
  have hlen : vals'.length = vals.length := by
    have := List.Forall₂.length_eq hargs; simp at this; omega
  have e : vals = vals' := argsRepr_functional functional args hargs
  subst e
  exact ⟨outcome, hstep, hout⟩

/-- **The top-level tail BIF, both sides** (classes 1/2 at `module_info`'s `get_module_info`):
the source's `callImport m f args .tail` to a builtin ends `.done` with the machine call's trace
and outcome, after erasable runtime events; the machine's result is in the resolver's places. -/
theorem tailBif_top_agrees (functional : FullReprFunctional)
    {arch : Arch} {abi : Abi} {prog : Prog} (runtime : Runtime W) (code : Program)
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)} {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {s s' : MachEv.State W} {tr : Trace} {w₁ : W}
    (mrow : RowSem.holds arch abi prog runtime (.applyMfa unpack exportOf) s tr w₁ s')
    (t : FullMachine.State W) {m f : Nat} {args : List Operand}
    (srow : (code.blocks t.frame.point.modAtom)[t.frame.point.pc]? =
      some (.control (.callImport m f args .tail)))
    {vals : List FullVal} (reads : args.mapM (Operand.read t.frame.regs) = some vals)
    (builtin : code.exports m f vals.length = .builtin)
    (handlers : t.frame.handlers = []) (stack : t.stack = [])
    (hname : unpack (arch.arg s.m 1) = some (m, f, vals.length))
    (f0 : F0Builtin (prog.atomName m) (prog.atomName f) vals.length)
    (argWords : ArgsRepr (heapView arch prog s)
      ((List.range vals.length).map (fun i => ctxWord abi s (.xReg i))) vals)
    (world : s.proc.world = t.process.world) (modAgree : prog.modAtom s.func = t.frame.point.modAtom) :
    ∃ outcome trc, eraseRuntimeEvents trc = [] ∧
      runtime.bifStep t.process.world t.frame.point.modAtom m f vals = (outcome, w₁, tr) ∧
      (match outcome with
        | .returned v => FullSsa.step runtime code t = .done (trc ++ tr ++ [.evReturn v]) (.returned v) ∧
            s'.m.regs arch.retReg = prog.xret ∧ FullRepr (heapView arch prog s') (ctxWord abi s' (.xReg 0)) v
        | .raised e => FullSsa.step runtime code t = .done (trc ++ tr ++ [.evExit e]) (.exited e) ∧
            s'.m.regs arch.retReg = 0 ∧ ExcOf arch abi prog s' e) := by
  obtain ⟨outcome, hstep, hout⟩ := applyMfa_builtin_agrees functional mrow hname f0 argWords
  rw [world, modAgree] at hstep
  obtain ⟨trc, herase, hsrc⟩ := step_tail_bif runtime code t srow reads builtin handlers stack
  refine ⟨outcome, trc, herase, hstep, ?_⟩
  rw [hstep] at hsrc
  cases outcome with
  | returned v => exact ⟨hsrc, hout⟩
  | raised e => exact ⟨hsrc, hout⟩

end BeamcProofs.RouteB.Checker.BarrierBif
