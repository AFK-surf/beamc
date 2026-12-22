import BeamcProofs.CertCheck.CutInvStep
import BeamcProofs.CertCheck.SegprodLabelPos

/-!
# States between two walk boundaries (GUARD-MID, MACRO-FACTS; LV, shared with P4 and K2)

A macro step first runs the ops the producer absorbs, then the op of the walk's current call. An
absorbed op that only moves the pc (`Label`, `Jmp`, a folded `Jcc` not taken) leaves the walk
invariant as it is: the registers, the flags, the memory, the heap view and the zones are the same,
and the position (`TgtPc`) still reaches the current call, over one absorbed op less. So `InvBody`
holds at such a state for the **same** walk state `y`, and whatever is proved from `InvBody` at any
machine state holds there.

* `invBody_goto`: `InvBody` moves over a pc change that keeps `TgtPc`;
* `tgtPc_head`: the machine is at the current call's op, or at an absorbed call whose `Goto` keeps
  `TgtPc`;
* `invBody_labelJmp`: a `Label` / `Jmp` step before the current call keeps `InvBody`.

Not covered: the window after an `ApplyMfa` resolver, where the walk already has the result in the
return register and the machine still has `beamc_xret` there (the result is in `x[0]` until the
`CallInd` / `TailJmpInd`), and the inside of a cold stub.
-/

namespace BeamcProofs.RouteB.Checker.MidState

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {X : CutCtx World} {W : SegCalls}

/-- The state with its pc moved to `k`, all else kept. -/
abbrev movePc (σt : MachEv.State World) (k : Nat) : MachEv.State World :=
  { σt with m := σt.m.goto k }

/-- **`InvBody` moves over a change of the pc** at which the position still reaches the current call. -/
theorem invBody_goto {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → Nat → Nat → Option Memory} {ma : Std.Usize → Nat → Option Memory}
    {pw : Std.Usize → Nat → Option (BitVec 64)} {σs : State World} {σt : MachEv.State World}
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {k : Nat}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT lits)
    (ht : TgtPc X W pin ci (movePc σt k) y) :
    InvBody X entryCsr pin c cm ma pw W σs (movePc σt k) pi ci ar0 w0 y psT lits := by
  obtain ⟨Zn, vn, npin, hco, hzi, hpc, hpp, hfr, hsrc, -⟩ := hb
  exact ⟨Zn, vn, npin, hco, hzi.congr rfl rfl rfl rfl rfl, hpc, hpp, hfr, hsrc, ht⟩

/-- **Where the machine is before the current call's op is done**: at that op, or at an absorbed
call `ca` whose `Goto`, keeping the stack offset, keeps `TgtPc`. -/
theorem tgtPc_head {pin : EntryPin} {ci : Std.Usize} {σt : MachEv.State World}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} (h : TgtPc X W pin ci σt y) :
    (∃ c, W.C ci y.2.2.1.step.val = some c ∧ c.pos.val = σt.m.pc) ∨
      ∃ (ca : Call W.mf W.sigs W.atoms) (q : Std.Usize), ca.pos.val = σt.m.pc ∧
        ca.r = .Ok (.Goto q) ∧ LP W.mf ca.pB.label_pos ∧
        (ca.sp' = ca.sp → TgtPc X W pin ci (movePc σt q.val) y) := by
  obtain ⟨hfn, hs, c, d, hf, hI, hc, ha, hctx, hsp, hen, hun⟩ := h
  generalize hx : (σt.m.pc, d) = x at ha
  cases ha with
  | refl =>
    left
    exact ⟨c, hc, (congrArg Prod.fst hx).symm⟩
  | goto ca hca hr np lp rest =>
    right
    subst hx
    have hpos : ca.pos.val = σt.m.pc := congrArg Prod.fst hca
    have hd : ca.sp = d := congrArg Prod.snd hca
    refine ⟨ca, _, hpos, hr, lp, fun hsp' => ?_⟩
    rw [hsp', hd] at rest
    exact ⟨hfn, hs, c, d, hf, hI, hc, rest, hctx, hsp, hen, hun⟩

/-- **A `Label` / `Jmp` before the current call keeps `InvBody`**, for the same walk state: the step
is absorbed (`notCall`: the machine is not yet at the current call's op). -/
theorem invBody_labelJmp {mabi : MachEv.Abi} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → Nat → Nat → Option Memory} {ma : Std.Usize → Nat → Option Memory}
    {pw : Std.Usize → Nat → Option (BitVec 64)} {σs : State World} {σt σt' : MachEv.State World}
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {tr : Trace}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT lits)
    (step : MachEvStep X.arch mabi X.prog X.tbl X.runtime σt tr σt')
    (notCall : ∀ c, W.C ci y.2.2.1.step.val = some c → c.pos.val ≠ σt.m.pc)
    (lj : (∃ l, X.prog.opAt σt.func σt.m.pc = some (.Label l)) ∨
      ∃ l, X.prog.opAt σt.func σt.m.pc = some (.Jmp l))
    (below : LabelsBelow W.mf) (uniq : BeamcProofs.Sim.F0.LabelsUnique W.mf.ops.val) :
    tr = [] ∧ InvBody X entryCsr pin c cm ma pw W σs σt' pi ci ar0 w0 y psT lits := by
  obtain ⟨-, -, -, -, -, -, -, -, -, htp⟩ := id hb
  have hfn : X.prog.funcs[σt.func]? = some W.mf.ops.val := by
    rw [htp.1]; exact htp.2.choose_spec.choose_spec.choose_spec.1
  rcases tgtPc_head htp with ⟨c, hc, hp⟩ | ⟨ca, q, hp, hr, lp, next⟩
  · exact absurd hp (notCall c hc)
  · have hop := call_opAt ca hfn hp.symm
    rcases lj with ⟨l, hl⟩ | ⟨l, hl⟩
    · have hcl : ca.op = .Label l := Option.some.inj (hop.symm.trans hl)
      obtain ⟨rfl, rfl, hsp⟩ := absorb_label_step ca hr hcl step hop hp.symm
      exact ⟨rfl, invBody_goto hb (next hsp)⟩
    · have hcl : ca.op = .Jmp l := Option.some.inj (hop.symm.trans hl)
      obtain ⟨rfl, rfl, hsp⟩ := absorb_jmp_step ca hr hcl (labelPosOK_of_lp lp below l) uniq hfn step hop
      exact ⟨rfl, invBody_goto hb (next hsp)⟩

end BeamcProofs.RouteB.Checker.MidState
