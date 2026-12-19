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

/-- The producer's label table agrees with the function's labels at `l`, for a label the
function binds. -/
def LabelPosOK (p : mach_verify.segprod.Prod) (mf : BeamcCore.Mach.mach.PhysMachFunction)
    (l : U32) : Prop :=
  labelAt p l ≠ mach_verify.segprod.NOPOS.val → (∃ k, LabelAt mf.ops.val l k) →
    LabelAt mf.ops.val l (labelAt p l)

/-- **The function's labels are below its label count** (named premise, discharged by the
certificate checker's `ProgOk.labels` check, `cert.rs` why 54, which refuses a label `≥
num_labels` or bound twice). -/
def LabelsBelow (mf : BeamcCore.Mach.mach.PhysMachFunction) : Prop :=
  ∀ (k : Nat) (l : U32), mf.ops.val[k]? = some (beamc_core.mach.MachOp.Label l) → l.val < mf.num_labels.val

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
    have hk' := uniq l k _ hk (lp hne' ⟨k, hk⟩)
    refine ⟨htr, ?_, hsp⟩
    rw [hk', ← hv]

end BeamcProofs.CertCheck.SegprodTrace

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
  {runtime : Runtime W}
variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String}

/-- **The machine side of an absorbed call** `c` (`Goto q`): a step at its op emits nothing, only
moves the pc to `q`, and the producer keeps the offset. `absorb_label_step` / `absorb_jmp_step`
give it for a `Label` / a non-cut `Jmp`; a folded `Jcc` gives it on its fall-through arm only. -/
def GotoStep (arch : Arch) (abi : Abi) (prog : Prog) (tbl : AbiTable W) (runtime : Runtime W)
    (c : Call mf sigs atoms) (q : Usize) : Prop :=
  c.sp' = c.sp ∧ ∀ (s s' : BeamcProofs.Sim.MachEv.State W) tr,
    prog.funcs[s.func]? = some mf.ops.val → s.m.pc = c.pos.val →
    MachEvStep arch abi prog tbl runtime s tr s' → tr = [] ∧ s' = { s with m := s.m.goto q.val }

/-- **A run over the absorbed prefix**: along a trajectory `st` of `MachEv` steps, from a state at
`x`'s op, the machine reaches `y`'s op after `n` silent steps that only move the pc, at the same
offset (`x.2 = y.2`). -/
theorem absorb_run {x y : Pt} (a : Absorb mf sigs atoms x y)
    (good : ∀ (c : Call mf sigs atoms) q, c.r = .Ok (.Goto q) → GotoStep arch abi prog tbl runtime c q)
    (st : Nat → BeamcProofs.Sim.MachEv.State W) (ev : Nat → Trace)
    (step : ∀ j, MachEvStep arch abi prog tbl runtime (st j) (ev j) (st (j + 1)))
    (k : Nat) (hfun : prog.funcs[(st k).func]? = some mf.ops.val) (hpc : (st k).m.pc = x.1) :
    ∃ n, (∀ j < n, ev (k + j) = []) ∧ x.2 = y.2 ∧
      st (k + n) = { st k with m := { (st k).m with pc := y.1 } } := by
  induction a generalizing k with
  | refl x =>
    refine ⟨0, fun j hj => absurd hj (Nat.not_lt_zero _), rfl, ?_⟩
    rw [← hpc]
    rfl
  | @goto c x y q hx hr np lp rest ih =>
    obtain ⟨hsp, gs⟩ := good c q hr
    have hpc' : (st k).m.pc = c.pos.val := by rw [hpc, ← hx]; rfl
    obtain ⟨he, hs⟩ := gs (st k) (st (k + 1)) (ev k) hfun hpc' (step k)
    have hfun1 : prog.funcs[(st (k + 1)).func]? = some mf.ops.val := by rw [hs]; exact hfun
    have hpc1 : (st (k + 1)).m.pc = (q.val, c.sp').1 := by rw [hs]; rfl
    obtain ⟨n, hn, hd, hst⟩ := ih (k + 1) hfun1 hpc1
    refine ⟨n + 1, fun j hj => ?_, ?_, ?_⟩
    · rcases j with _ | j
      · simpa using he
      · have := hn j (by omega)
        rwa [show k + (j + 1) = k + 1 + j by omega]
    · rw [← hx]
      show c.sp = y.2
      rw [← hsp]
      exact hd
    · rw [show k + (n + 1) = k + 1 + n by omega, hst, hs]
      rfl

end BeamcProofs.CertCheck.SegprodTrace

namespace BeamcProofs.CertCheck.SegprodTrace

open BeamcCore.CertCheck
open beamc_core BeamcProofs.Spec BeamcProofs.Sim BeamcProofs.Sim.MachEv

variable {W : Type} {arch : Arch} {abi : Abi} {prog : Prog} {tbl : AbiTable W}
  {runtime : Runtime W}
variable {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (U32 × U32)}
  {atoms : Slice String}

/-- **A non-empty macro step, machine side** (S1): from a state whose op reaches call `c`'s op over
absorbed calls (`Absorb (pc, d) c.entry`), the trajectory runs the absorbed prefix silently and
then `c`'s op; the producer's offset goes from `d = c.sp` to `c.sp'` and both directions of
`entered` hold after it (`EnterInv`, `Unent`), for an op that does not end the path. -/
theorem macro_run {d : I64} (c : Call mf sigs atoms) {o : mach_verify.segprod.Op}
    (hr : c.r = .Ok o)
    (good : ∀ (c : Call mf sigs atoms) q, c.r = .Ok (.Goto q) → GotoStep arch abi prog tbl runtime c q)
    (st : Nat → BeamcProofs.Sim.MachEv.State W) (ev : Nat → Trace)
    (step : ∀ j, MachEvStep arch abi prog tbl runtime (st j) (ev j) (st (j + 1)))
    (k : Nat) (hfun : prog.funcs[(st k).func]? = some mf.ops.val)
    (a : Absorb mf sigs atoms ((st k).m.pc, d) c.entry)
    (inv : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st k) d.val)
    {saved : List Nat} (un : BeamcProofs.RouteB.E2.Unent saved (st k) d.val)
    (nX : ∀ f, c.op ≠ .FrameExit f) (nRet : c.op ≠ .Ret) (nT : ∀ r, c.op ≠ .TailJmpInd r)
    (cont : ∀ n, (st (k + n + 1)).outcome = .running ∧
      ((st (k + n + 1)).m.pc = 0 → c.sp'.val = 0)) :
    ∃ n, (∀ j < n, ev (k + j) = []) ∧ d = c.sp ∧
      (st (k + n)).m.pc = c.pos.val ∧ (st (k + n)).func = (st k).func ∧
      BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n + 1)) c.sp'.val ∧
      BeamcProofs.RouteB.E2.Unent saved (st (k + n + 1)) c.sp'.val := by
  obtain ⟨n, hn, hd, hst⟩ := absorb_run a good st ev step k hfun rfl
  have hfunN : prog.funcs[(st (k + n)).func]? = some mf.ops.val := by rw [hst]; exact hfun
  have hpcN : (st (k + n)).m.pc = c.pos.val := by rw [hst]; rfl
  have hop := call_opAt c hfunN hpcN
  have inv' : BeamcProofs.RouteB.E2.EnterInv mf.frame_size.val (st (k + n)) c.sp.val := by
    rw [hst]; exact (show d = c.sp from hd) ▸ inv
  have un' : BeamcProofs.RouteB.E2.Unent saved (st (k + n)) c.sp.val := by
    rw [hst]; exact (show d = c.sp from hd) ▸ un
  refine ⟨n, hn, hd, hpcN, by rw [hst], ?_, ?_⟩
  · exact call_enterInv_step c hr (step (k + n)) hop inv' (cont n)
  · exact call_unent_step c hr (step (k + n)) hop un' nX nRet nT

end BeamcProofs.CertCheck.SegprodTrace
