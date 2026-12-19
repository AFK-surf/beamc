import BeamcProofs.CertCheck.SegprodCallStep
import BeamcProofs.CertCheck.SegprodPProp
import BeamcProofs.Sim.F0.Det
import BeamcProofs.CertCheck.SegprodLink

/-!
# An absorbed op, machine side (SEGPROD `Hop.tgt`, P4)

`Absorb` (SegprodLinkWalk) moves the walk over calls that push no step and return `Goto q`: a
non-cut `Label` (`q = pos + 1`) and a non-cut `Jmp L` (`q` the producer's position of `L`). Here
their machine side: one `MachEv` step at such a call's op emits nothing, touches only the pc, lands
at `q`, and keeps the producer's offset (`c.sp' = c.sp`). These are the steps of the absorbed
prefix of a macro step (lead ruling S1 12-19 16:24).

A `Jmp`'s landing needs the producer's label table to agree with the program's labels
(`LabelPosOK`: the position `label_at` reads holds `Label l`) and the function's labels to be
unique (`F0.LabelsUnique`, the program's `labels` well-formedness). The folded `Jcc` (the third
absorbed shape) is its own file: its taken arm leaves for the propagation block (T11).
-/

open Aeneas Aeneas.Std

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv
open BeamcProofs.RouteB.Checker.MachStepEffect
open BeamcProofs.RouteB.Checker.PProp

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
  {runtime : Runtime W}
variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String}

/-- **`Jmp L`**: a local step, no event, the pc goes to a position of `Label L`. -/
theorem step_jmp {s s' : BeamcProofs.Sim.MachEv.State W} {tr : Trace} {l : U32}
    {ops : List beamc_core.mach.MachOp} (hfun : prog.funcs[s.func]? = some ops)
    (e : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some (.Jmp l)) :
    tr = [] ∧ ∃ k, LabelAt ops l k ∧ s' = { s with m := s.m.goto k } := by
  cases e
  case localOp ops' m' _ hf ms _ =>
    rw [hfun] at hf
    cases hf
    obtain ⟨k, hk, rfl⟩ := jmp_post (ops_of_opAt hfun hop) ms
    exact ⟨rfl, k, hk, rfl⟩
  case rtCall c _ hc _ _ =>
    rw [calleeAt_none hop (by simp) (by simp) (by simp)] at hc; cases hc
  all_goals refute_op hop

/-- The producer's label table agrees with the function's labels at `l`. -/
def LabelPosOK (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction)
    (l : U32) : Prop :=
  labelAt p l ≠ mach_verify.segprod.NOPOS.val → LabelAt mf.ops.val l (labelAt p l)

/-- **An absorbed `Label`**: one step at the call's op emits nothing, moves the pc to `q`
(`pos + 1`), and keeps the offset. -/
theorem absorb_label_step (c : Call mf sigs atoms) {q : Usize} (hr : c.r = .Ok (.Goto q))
    {l : U32} (hl : c.op = .Label l) {s s' : BeamcProofs.Sim.MachEv.State W} {tr : Trace}
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some c.op) (hpc : s.m.pc = c.pos.val) :
    tr = [] ∧ s' = { s with m := s.m.goto q.val } ∧ c.sp' = c.sp := by
  have e := c.eq
  rw [hr, hl] at e
  obtain ⟨-, hsp, hcase⟩ := BeamcProofs.RouteB.E2.one_op_label e
  rcases hcase with ⟨hd, -⟩ | ⟨i, hi, hiv, -⟩
  · cases hd
  · cases hi
    rw [hl] at hop
    obtain ⟨htr, rfl⟩ := BeamcProofs.CertCheck.SegprodPProp.step_label h hop
    refine ⟨htr, ?_, hsp⟩
    simp only [MState.adv, MState.goto, hiv, hpc]

/-- **An absorbed `Jmp L`** (a non-cut target): one step at the call's op emits nothing, moves the
pc to `q` (the producer's position of `Label L`), and keeps the offset. -/
theorem absorb_jmp_step (c : Call mf sigs atoms) {q : Usize} (hr : c.r = .Ok (.Goto q))
    {l : U32} (hl : c.op = .Jmp l) (lp : LabelPosOK c.pB mf l)
    (uniq : BeamcProofs.Sim.F0.LabelsUnique mf.ops.val)
    {s s' : BeamcProofs.Sim.MachEv.State W} {tr : Trace}
    (hfun : prog.funcs[s.func]? = some mf.ops.val)
    (h : MachEvStep arch abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some c.op) :
    tr = [] ∧ s' = { s with m := s.m.goto q.val } ∧ c.sp' = c.sp := by
  have e := c.eq
  rw [hr, hl] at e
  obtain ⟨-, hsp, hcase⟩ := BeamcProofs.RouteB.E2.one_op_jmp e
  rcases hcase with ⟨hd, -⟩ | ⟨at_, hat, hla, hne, -, -⟩
  · cases hd
  · cases hat
    rw [hl] at hop
    obtain ⟨htr, k, hk, rfl⟩ := step_jmp hfun h hop
    have hv := label_at_val hla hne
    have hne' : labelAt c.pB l ≠ mach_verify.segprod.NOPOS.val := by
      rw [← hv]
      exact fun h' => hne (UScalar.eq_of_val_eq h')
    have hk' := uniq l k _ hk (lp hne')
    refine ⟨htr, ?_, hsp⟩
    rw [hk', ← hv]

end BeamcProofs.CertCheck.SegprodTrace
