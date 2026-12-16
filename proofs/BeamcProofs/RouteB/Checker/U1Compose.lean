import BeamcProofs.RouteB.Checker.Rule6Args
import BeamcProofs.RouteB.Checker.U1Raised
import BeamcProofs.Sim.F0.FinishMach

/-!
# U1, the composition layer (LV): discharging `src_taken_sound`'s `u1raised`

`SsaSym/SrcWalk.lean` `src_taken_sound` takes `u1raised`: at a src `CallBif dst ma fa xs (some t)`
row whose exception check decided `raised`, the src operands read to `vs` and the src `callBif`
raises (with some trace; P2 (b+), 12-16). P1's `u1raised_of_barrier` gives that from facts about
the paired machine call. This file supplies those facts from what the composition layer sees at a
paired BIF barrier:

* **BAR-ROW** (`barrier_rowSat`): the machine step at a `CallFunc` whose thunk is `bifDirect` is
  that call and satisfies its row, whose `sem` is `.bifDirect` (`Sim.F0.step_call'`, V2 12-16);
* **the arguments** (`args_fullRepr`): the barrier pairing's `BarArgsDenote` (P1
  `pair_barrier_args`) read in the composition's coherent valuation of the barrier's epoch, at the
  `Term` lane, with the valuation's argument words being the machine's argument registers and the
  valuation's view below the machine's heap view;
* `world`, `modm`, `key`, `nv` as `u1raised_of_barrier` takes them.

Named premises of this Draft (OPEN rows, see `RULES.md`):
* `words` — **BARRIER-ARGS-AT-EPOCH** (RC #1680): at the barrier, the valuation's word of argument
  node `i` is the machine's argument register `2 + i`;
* `term` — **U1-ARGS-PRESENT** (`term` half): every src operand value is of the `Term` lane (the
  pending `NotRaw` typing tightening, #1774); the read itself is `u1raised`'s input (`hvs`, P2
  `f365c6f0`: `src_taken_exc_sound` derives it from `safe`);
* `key` — **BIF-KEY** (LV / E2): the machine's key register names the src `(ma, fa, |xs|)`;
* `world`, `nv` — **U1-WORLD** / **U1-NV** (LV): the src process's world is the machine's (an
  `InvBody` conjunct to add), and the walk's justified `SetCC(Eq, result, THE_NON_VALUE)` read
  through the coherent valuation after the call.
-/

namespace BeamcProofs.RouteB.Checker.U1Compose

open BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.Spec (Runtime Trace FullVal)
open BeamcProofs.Spec.FullMachine (RegFile)
open BeamcProofs.Spec.FullSsa (Operand Operand.read)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot operand)
open BeamcProofs.SsaSym (valLane)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal HoldsM RegHolds FlagState)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.RouteB.Checker.Rule6Args (BarArgsDenote)

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog}

/-- **BAR-ROW.** At a `CallFunc` site whose callee is the `bifDirect` thunk, any machine step is the
call and satisfies the thunk's row, whose `sem` is `.bifDirect` (for the production table,
`abiTable`, by `rfl`). -/
theorem barrier_rowSat {tbl : AbiTable W} {runtime : Runtime W} {s s' : MachEv.State W}
    {tr : Trace} (hc : tbl.calleeAt prog s.func s.m.pc = some (.thunk .bifDirect))
    (hsem : (tbl.row (.thunk .bifDirect)).sem = .bifDirect)
    (e : MachEvStep arch abi prog tbl runtime s tr s') :
    RowSat arch abi prog runtime tbl.signals (tbl.row (.thunk .bifDirect)) s tr s' ∧
      (tbl.row (.thunk .bifDirect)).sem = .bifDirect :=
  ⟨(BeamcProofs.Sim.F0.step_call' hc e).2, hsem⟩

/-- The production table's `bifDirect` row is a `bifDirect` row. -/
theorem abiTable_bifDirect_sem (thunkOf : Nat → Option ThunkKind)
    (unpack : BitVec 64 → Option (Nat × Nat × Nat))
    (exportOf : Nat → Nat → Nat → Option (BitVec 64)) :
    ((abiTable (W := W) arch thunkOf unpack exportOf).row (.thunk .bifDirect)).sem = .bifDirect :=
  rfl

/-- A successful operand read gives each operand register a value. -/
theorem present_of_read {regs : RegFile} {entry : List BeamcCore.Opt.ssa.ValId} :
    ∀ (xs : List BeamcCore.Opt.ssa.ValId) {vs : List FullVal},
      (xs.map (operand entry)).mapM (Operand.read regs) = some vs →
      ∀ i (hi : i < xs.length), ∃ v, regs (slot entry xs[i]) = some v
  | [], _, _, i, hi => absurd hi (by simp)
  | x :: xs, vs, h, i, hi => by
    simp only [List.map_cons, List.mapM_cons] at h
    cases ha : Operand.read regs (operand entry x) with
    | none => simp [ha] at h
    | some a =>
      cases hb : (xs.map (operand entry)).mapM (Operand.read regs) with
      | none => simp [ha, hb] at h
      | some rest =>
        cases i with
        | zero => exact ⟨a, by simpa [operand, Operand.read] using ha⟩
        | succ i => exact present_of_read xs hb i (by simpa using hi)

/-- **The arguments.** The barrier pairing's `BarArgsDenote`, read in a coherent valuation of the
barrier's epoch whose argument words are the machine's argument registers and whose view lies
below the machine's heap view, gives `u1raised_of_barrier`'s `args`. -/
theorem args_fullRepr {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {lits : BeamcCore.CertCheck.certcheck_word.Lits}
    {ep : Aeneas.Std.U32} {entry : List BeamcCore.Opt.ssa.ValId} {regs : RegFile}
    {xs : List BeamcCore.Opt.ssa.ValId} {bargs : List Aeneas.Std.U32}
    (bad : BarArgsDenote f V ar lits ep entry regs xs bargs)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar) Ew ρ) (hep : Ew.epoch = ep.val)
    (vsem : ValSem f V ar Ew) (lt : LitsTrue ρ lits)
    (live : ∀ i (hi : i < bargs.length), LiveSub Ew ar bargs[i])
    {sm : MachEv.State W}
    (words : ∀ i (hi : i < bargs.length), arch.arg sm.m (2 + i) = ρ bargs[i].val)
    (vle : Ew.view.Le (heapView arch prog sm))
    (present : ∀ i (hi : i < xs.length), ∃ v, regs (slot entry xs[i]) = some v)
    (term : ∀ i (hi : i < xs.length) v, regs (slot entry xs[i]) = some v → valLane v = .Term) :
    ∀ i (hi : i < xs.length), ∃ v, regs (slot entry xs[i]) = some v ∧
      FullRepr (heapView arch prog sm) (arch.arg sm.m (2 + i)) v := by
  intro i hi
  have ha : i < bargs.length := bad.1 ▸ hi
  obtain ⟨v, hv⟩ := present i hi
  refine ⟨v, hv, ?_⟩
  have lr := bad.2 Ew ρ pv hep vsem lt i hi ha (live i ha) v hv
  rw [term i hi v hv] at lr
  rw [words i ha]
  exact FullRepr.mono vle lr

/-! ## U1-NV (b): the return register after a raised call -/

/-- **The barrier result's word is `THE_NON_VALUE`** when the exception check's condition node
`SetCC(Eq, res₀, nv)` (`nv` the immediate `TERM_THE_NON_VALUE = 0x13`) holds in the valuation
(`ρ raised = boolWord true`: row 9's word layer, `JustifiesWord`, B3). `PathVal.setCC` evaluates the
compare, `boolWord` is injective, `PathVal.imm` gives `nv`'s word. -/
theorem res_word_of_raised {ar : WArena} {Ew : WEnv} {ρ : Nat → BitVec 64}
    (pv : PathVal ar Ew ρ) {raised : Nat} {c : Aeneas.Std.U8} {res₀ nv : Aeneas.Std.U32}
    (hs : ar[raised]? = some (.SetCC c res₀ nv)) (hc : condOfCode c.val = some .Eq)
    {k : Aeneas.Std.U64} (hn : ar[u nv]? = some (.Imm k)) (hk : k.val = 19)
    (hr : ρ raised = BeamcProofs.Sim.boolWord true) :
    ρ (u res₀) = theNonValue := by
  have e := pv.setCC raised c res₀ nv .Eq _ hs hc rfl
  rw [hr] at e
  have hnv : ρ (u nv) = theNonValue := by
    rw [pv.imm _ k hn, hk]; rfl
  by_cases h : ρ (u res₀) = ρ (u nv)
  · rw [h, hnv]
  · exfalso
    simp only [BeamcProofs.Sim.cmpCond, h, decide_false] at e
    exact absurd e (by decide)

/-- **U1-NV (b)**: after the call, the machine's return register holds `THE_NON_VALUE`. The walk's
coherence at the state after the barrier (`HoldsM.regs`) reads `retReg` as the result node's word
(`finish_barrier` rebinds the result to `retReg`, `RegHolds st retReg res₀`). -/
theorem nv_of_raised {ar : WArena} {Ew : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    {st : BeamcCore.CertCheck.certcheck_mach.MState} {R' : Reads}
    (pv : PathVal ar Ew ρ) (hm : HoldsM ρ φ Ew st R') {raised : Nat} {c : Aeneas.Std.U8}
    {res₀ nv : Aeneas.Std.U32} (hs : ar[raised]? = some (.SetCC c res₀ nv))
    (hc : condOfCode c.val = some .Eq) {k : Aeneas.Std.U64} (hn : ar[u nv]? = some (.Imm k))
    (hk : k.val = 19) (hr : ρ raised = BeamcProofs.Sim.boolWord true)
    {retReg : Nat} (bound : RegHolds st retReg (u res₀)) :
    R'.reg retReg = theNonValue := by
  rw [hm.regs retReg _ bound]
  exact res_word_of_raised pv hs hc hn hk hr

/-- **`u1raised` at a paired BIF barrier** (the composition, Draft): BAR-ROW from the machine step
at the `bifDirect` call, the arguments from `BarArgsDenote`, then P1's `u1raised_of_barrier`. The
conclusion is `src_taken_sound`'s `u1raised` body, with the machine call's own trace. -/
theorem u1raised_at_barrier {tbl : AbiTable W} {runtime : Runtime W} {sm sm' : MachEv.State W}
    {tr : Trace} (hc : tbl.calleeAt prog sm.func sm.m.pc = some (.thunk .bifDirect))
    (hsem : (tbl.row (.thunk .bifDirect)).sem = .bifDirect)
    (step : MachEvStep arch abi prog tbl runtime sm tr sm')
    {s : BeamcProofs.Spec.FullMachine.State W}
    (world : s.process.world = sm.proc.world) (modm : prog.modAtom sm.func = s.currentModule)
    {entry : List BeamcCore.Opt.ssa.ValId} {ma fa : Aeneas.Std.U32}
    {xs : List BeamcCore.Opt.ssa.ValId}
    (key : prog.bifOfKey (arch.arg sm.m 1).toNat = some (ma.val, fa.val, xs.length))
    {f : BeamcCore.Opt.ssa.SsaFunction} {V : BeamcProofs.SsaSym.Env}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {lits : BeamcCore.CertCheck.certcheck_word.Lits}
    {ep : Aeneas.Std.U32} {bargs : List Aeneas.Std.U32}
    (bad : BarArgsDenote f V ar lits ep entry s.frame.regs xs bargs)
    {Ew : WEnv} {ρ : Nat → BitVec 64} (pv : PathVal (wArena ar) Ew ρ) (hep : Ew.epoch = ep.val)
    (vsem : ValSem f V ar Ew) (lt : LitsTrue ρ lits)
    (live : ∀ i (hi : i < bargs.length), LiveSub Ew ar bargs[i])
    (words : ∀ i (hi : i < bargs.length), arch.arg sm.m (2 + i) = ρ bargs[i].val)
    (vle : Ew.view.Le (heapView arch prog sm))
    {vs : List FullVal} (hvs : (xs.map (operand entry)).mapM (Operand.read s.frame.regs) = some vs)
    (term : ∀ i (hi : i < xs.length) v, s.frame.regs (slot entry xs[i]) = some v →
      valLane v = .Term)
    (nv : sm'.m.regs arch.retReg = theNonValue) :
    ∃ exc process,
      runtime.callBif s.process s.currentModule ma.val fa.val vs = (.raised exc, process, tr) := by
  obtain ⟨sat, sem⟩ := barrier_rowSat hc hsem step
  obtain ⟨vs', exc, process, hvs', hcb⟩ :=
    BeamcProofs.RouteB.Checker.Rule6.u1raised_of_barrier sat sem world modm key
      (args_fullRepr bad pv hep vsem lt live words vle (present_of_read xs hvs) term) nv
  have e : vs' = vs := Option.some.inj (hvs'.symm.trans hvs)
  subst e
  exact ⟨exc, process, hcb⟩

end BeamcProofs.RouteB.Checker.U1Compose
