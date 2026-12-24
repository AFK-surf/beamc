import BeamcProofs.RouteB.Checker.MacroWindow
import BeamcProofs.CertCheck.SegprodTrace
import BeamcProofs.Sim.MachToIsa.Effects

/-!
# Where a run came from (MACRO-FACTS; P2)

A running state at an op that is no `Label`, no runtime call and not a function's first op came there
from the op before it, or is where a call to a function returned (`pred_step`; `FramesOk`: every frame
returns just after a `CallFunc` / `CallInd`). So a run at the op three past an `ApplyMfa` resolver, over
its `CmpRI cret, 0; Jcc Eq`, was at the resolver three steps earlier, and the resolver returned
(`resolver_back`): the `FrameExit` of a tail call ends the resolver's window (`after_tail`).
-/

namespace BeamcProofs.RouteB.Checker.MacroPred

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.MacroBounds
open BeamcProofs.RouteB.Checker.MacroWindow
open BeamcProofs.CertCheck.CutWalk (EndOp)
open BeamcProofs.Top
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim

variable {World : Type} {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World}

/-- Op `pc` of `g` calls a function (no runtime call). -/
def CallAt (P : WProg World) (g pc : Nat) : Prop :=
  P.tbl.calleeAt P.prog g pc = none ∧
    ((∃ f n, P.prog.opAt g pc = some (.CallFunc f n)) ∨ ∃ r n, P.prog.opAt g pc = some (.CallInd r n))

/-- Every frame returns just after a call. -/
def FramesOk (P : WProg World) (s : MachEv.State World) : Prop :=
  ∀ fr ∈ s.frames, ∃ pc, fr.retOp = pc + 1 ∧ CallAt P fr.func pc

theorem label_land {f k : Nat} {l : Std.U32} {ops : List beamc_core.mach.MachOp}
    (hf : P.prog.funcs[f]? = some ops) (hl : LabelAt ops l k) :
    P.prog.opAt f k = some (.Label l) := by
  simp only [MachEv.Prog.opAt, hf]; exact hl

theorem edge_running {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') : s.outcome = .running := by
  cases h <;> assumption

/-- **A step keeps `FramesOk`**: only the calls push a frame. -/
theorem framesOk_step {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') (H : FramesOk P s) : FramesOk P s' := by
  cases h with
  | callFunc _ hop ht =>
    intro fr hfr
    rcases List.mem_cons.mp hfr with rfl | hfr
    · exact ⟨_, rfl, by simp [MachEv.AbiTable.calleeAt, hop, ht], .inl ⟨_, _, hop⟩⟩
    · exact H fr hfr
  | callInd _ hop =>
    intro fr hfr
    rcases List.mem_cons.mp hfr with rfl | hfr
    · exact ⟨_, rfl, by simp [MachEv.AbiTable.calleeAt, hop], .inr ⟨_, _, hop⟩⟩
    · exact H fr hfr
  | ret _ _ hfr => exact fun fr h => H fr (by rw [hfr]; exact List.mem_cons_of_mem _ h)
  | xret _ _ _ hfr => exact fun fr h => H fr (by rw [hfr]; exact List.mem_cons_of_mem _ h)
  | rtCall _ _ _ hrow =>
    unfold MachEv.RowSat at hrow
    obtain ⟨hres, -⟩ := hrow
    split at hres
    · obtain ⟨-, -, hfr, -⟩ := hres
      intro fr h
      rw [hfr] at h
      exact H fr h
    · obtain ⟨-, -, hfr, -⟩ := hres
      intro fr h
      rw [hfr] at h
      exact H fr h
    · obtain ⟨-, hfr, -⟩ := hres
      intro fr h
      rw [hfr] at h
      cases h
  | _ => exact H

theorem framesOk_run {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) :
    ∀ k, InLen τ.len k → FramesOk P (τ.st k)
  | 0, _ => by
    rw [τ.start]
    intro fr h
    rw [h0] at h
    cases h
  | k + 1, h => framesOk_step (τ.step k h) (framesOk_run h0 k (h.le (Nat.le_succ k)))

/-- **Where a running state came from**: at an op that is no `Label`, no runtime call and not op `0`, the
step before was the op before it, or returned from a call. -/
theorem pred_step {s s' : MachEv.State World} {tr : Trace}
    (h : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s') (H : FramesOk P s)
    (run : s'.outcome = .running) (hc : P.tbl.calleeAt P.prog s'.func s'.m.pc = none)
    (h0 : s'.m.pc ≠ 0) (nl : ∀ l, P.prog.opAt s'.func s'.m.pc ≠ some (.Label l)) :
    (s.func = s'.func ∧ s'.m.pc = s.m.pc + 1) ∨ ∃ pc, s'.m.pc = pc + 1 ∧ CallAt P s'.func pc := by
  cases h with
  | localOp _ hf st _ =>
    refine .inl ⟨rfl, ?_⟩
    cases st with
    | jmp _ hl => exact (nl _ (label_land hf hl)).elim
    | jccTaken _ _ hl => exact (nl _ (label_land hf hl)).elim
    | jccNot => rfl
    | _ =>
      simp only [MState.adv, MState.alu_pc, MState.shift_pc, MState.floatNeg_pc, MState.fcmp,
        MState.setFlags, MState.set, MState.mulOvf, MState.load64, MState.store64, MState.divRem]
  | rtCall _ hcal _ hrow =>
    unfold MachEv.RowSat at hrow
    obtain ⟨hres, -⟩ := hrow
    split at hres
    · obtain ⟨hpc, hfn, -⟩ := hres
      exact .inl ⟨hfn.symm, hpc⟩
    · obtain ⟨hpc | hpc, hfn, -⟩ := hres
      · exact .inl ⟨hfn.symm, hpc⟩
      · rw [hfn, hpc, hcal] at hc
        cases hc
    · exact (h0 hres.1).elim
  | callFunc _ _ _ _ _ post =>
    obtain ⟨-, -, -, hpc, -⟩ := post
    exact (h0 hpc).elim
  | callInd _ _ _ _ _ post xp =>
    obtain ⟨-, -, -, hpc, -⟩ := post
    obtain ⟨-, -, -, hpc', -⟩ := xp
    exact (h0 (hpc'.trans hpc)).elim
  | ret _ _ hfr _ _ post =>
    obtain ⟨-, -, -, hpc, -⟩ := post
    obtain ⟨pc, e, hca⟩ := H _ (by rw [hfr]; exact List.mem_cons_self)
    exact .inr ⟨pc, hpc.trans e, hca⟩
  | retTop => simp at run
  | tailFunc _ _ _ _ post =>
    obtain ⟨-, -, hpc, -⟩ := post
    exact (h0 hpc).elim
  | tailInd _ _ _ _ post xp =>
    obtain ⟨-, -, hpc, -⟩ := post
    obtain ⟨-, -, -, hpc', -⟩ := xp
    exact (h0 (hpc'.trans hpc)).elim
  | xret _ _ _ hfr _ _ post =>
    obtain ⟨-, -, -, hpc, -⟩ := post
    obtain ⟨pc, e, hca⟩ := H _ (by rw [hfr]; exact List.mem_cons_self)
    exact .inr ⟨pc, hpc.trans e, hca⟩
  | xretTop => simp at run
  | callXret _ _ _ _ _ _ post =>
    obtain ⟨-, -, -, hpc, -⟩ := post
    exact .inl ⟨rfl, hpc⟩
  | frameNop _ _ _ => exact .inl ⟨rfl, rfl⟩
  | frameEnter _ _ _ _ post =>
    obtain ⟨-, -, -, -, -, hpc, -⟩ := post
    exact .inl ⟨rfl, hpc⟩
  | frameExit _ _ _ post =>
    obtain ⟨-, -, -, -, -, hpc, -⟩ := post
    exact .inl ⟨rfl, hpc⟩
  | trap => simp at run
  | jumpTable _ _ _ _ _ hf hl post =>
    obtain ⟨hpc, -⟩ := post
    have e := label_land hf hl
    rw [← hpc] at e
    exact (nl _ e).elim

/-- `pred_step` along a run, where the op before is no call. -/
theorem pred_at {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0) {k : Nat}
    (hin : InLen τ.len k) (run : (τ.st k).outcome = .running) {g p : Nat} (hf : (τ.st k).func = g)
    (hp : (τ.st k).m.pc = p + 1) (hc : P.tbl.calleeAt P.prog g (p + 1) = none)
    (nl : ∀ l, P.prog.opAt g (p + 1) ≠ some (.Label l)) (nca : ¬ CallAt P g p) :
    ∃ i, k = i + 1 ∧ (τ.st i).func = g ∧ (τ.st i).m.pc = p := by
  cases k with
  | zero =>
    rw [τ.start, hz] at hp
    omega
  | succ i =>
    rcases pred_step (τ.step i hin) (framesOk_run h0 i (hin.le (Nat.le_succ i))) run
      (by rw [hf, hp]; exact hc) (by omega) (by rw [hf, hp]; exact nl) with ⟨a, b⟩ | ⟨pc, a, b⟩
    · exact ⟨i, rfl, a.trans hf, by omega⟩
    · obtain rfl : pc = p := by omega
      rw [hf] at b
      exact (nca b).elim

/-- A taken `Jcc` lands on its label. -/
theorem jccTaken_label {s s' : MachEv.State World} {tr : Trace} {c : beamc_core.mach.Cond}
    {l : Std.U32} (e : MachEvStep P.arch mabi P.prog P.tbl P.runtime s tr s')
    (hop : P.prog.opAt s.func s.m.pc = some (.Jcc c l)) (hcond : s.m.condition c = some true) :
    P.prog.opAt s'.func s'.m.pc = some (.Label l) := by
  cases e with
  | localOp _ hops h _ =>
    have hop' := hop
    simp only [MachEv.Prog.opAt, hops, Option.bind_eq_bind, Option.bind_some] at hop'
    cases h with
    | jccTaken h1 _ hl =>
      rw [hop'] at h1
      cases h1
      exact label_land hops hl
    | jccNot h1 h2 =>
      rw [hop'] at h1
      cases h1
      rw [hcond] at h2
      cases h2
    | _ => simp_all
  | rtCall _ hc' => simp [MachEv.AbiTable.calleeAt, hop] at hc'
  | frameNop _ h1 => rcases h1 with h1 | h1 <;> (rw [hop] at h1; cases h1)
  | _ => simp_all

/-- **Back over a resolver's check**: a run at `q + 3`, where `q` is a runtime call and `CmpRI a, imm;
Jcc Eq` follow it, was at `q` three steps before, and `a` was not `imm` at the compare (the `Jcc` was not
taken: it leads to a `Label`). -/
theorem resolver_back {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = []) (hz : s0.m.pc = 0) {k : Nat}
    (hin : InLen τ.len k) (run : (τ.st k).outcome = .running) {g q : Nat} {a : Std.U8} {imm : Std.I32}
    {l : Std.U32} {c : MachEv.Callee} (hf : (τ.st k).func = g) (hp : (τ.st k).m.pc = q + 3)
    (hc3 : P.tbl.calleeAt P.prog g (q + 3) = none) (nl3 : ∀ l, P.prog.opAt g (q + 3) ≠ some (.Label l))
    (o1 : P.prog.opAt g (q + 1) = some (.CmpRI a imm)) (o2 : P.prog.opAt g (q + 2) = some (.Jcc .Eq l))
    (hc : P.tbl.calleeAt P.prog g q = some c) :
    ∃ i, k = i + 3 ∧ (τ.st i).func = g ∧ (τ.st i).m.pc = q ∧
      (τ.st (i + 1)).m.regs a.val ≠ imm.bv.signExtend 64 := by
  obtain ⟨i2, rfl, f2, p2⟩ := pred_at (p := q + 2) h0 hz hin run hf hp hc3 nl3 (by
    rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> (rw [o2] at h; cases h))
  have in2 : InLen τ.len i2 := hin.le (Nat.le_succ i2)
  obtain ⟨i1, rfl, f1, p1⟩ := pred_at (p := q + 1) h0 hz in2 (edge_running (τ.step i2 hin)) f2 p2
    (by simp [MachEv.AbiTable.calleeAt, o2]) (fun _ h => by rw [o2] at h; cases h) (by
    rintro ⟨-, ⟨_, _, h⟩ | ⟨_, _, h⟩⟩ <;> (rw [o1] at h; cases h))
  have in1 : InLen τ.len i1 := in2.le (Nat.le_succ i1)
  obtain ⟨i, rfl, f0, p0⟩ := pred_at (p := q) h0 hz in1 (edge_running (τ.step i1 in2)) f1 p1
    (by simp [MachEv.AbiTable.calleeAt, o1]) (fun _ h => by rw [o1] at h; cases h) (by
    rintro ⟨h, -⟩
    rw [hc] at h
    cases h)
  refine ⟨i, rfl, f0, p0, fun heq => ?_⟩
  obtain ⟨-, e2⟩ := BeamcProofs.RouteB.E2.step_cmpRI (by rw [f1, p1]; exact o1) (τ.step (i + 1) in2)
  have cond : (τ.st (i + 1 + 1)).m.condition .Eq = some true := by
    rw [e2]
    simp [MState.condition, MState.setFlags, MState.adv, cmpCond, heq]
  have lab := jccTaken_label (τ.step (i + 1 + 1) hin) (by rw [f2, p2]; exact o2) cond
  rw [hf, hp] at lab
  exact nl3 l lab

/-! ## The producer's checks read only what every call of a function shares -/

set_option maxHeartbeats 2000000 in
/-- `prop_block` reads the register roles, the label table, the cuts and the frame only. -/
theorem prop_block_congr {p p' : mach_verify.segprod.Prod}
    (r : BeamcProofs.CertCheck.SegprodTrace.Rest p p')
    (mf : BeamcCore.Mach.mach.PhysMachFunction) (l : Std.U32) :
    mach_verify.segprod.prop_block p' mf l = mach_verify.segprod.prop_block p mf l := by
  obtain ⟨ri, lp, co, fr, st, en, re, rp, lc, eb⟩ := p
  obtain ⟨ri', lp', co', fr', st', en', re', rp', lc', eb'⟩ := p'
  obtain ⟨h1, h2, h3, h4⟩ := r
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

set_option maxHeartbeats 2000000 in
theorem tail_mfa_at_congr {p p' : mach_verify.segprod.Prod}
    (r : BeamcProofs.CertCheck.SegprodTrace.Rest p p')
    (mf : BeamcCore.Mach.mach.PhysMachFunction) (q : Usize) :
    mach_verify.segprod.tail_mfa_at p' mf q = mach_verify.segprod.tail_mfa_at p mf q := by
  unfold mach_verify.segprod.tail_mfa_at
  simp only [prop_block_congr r, r.ri]

/-- **After a tail resolver's `FrameExit` / `TailJmpInd`** is a boundary: the `FrameExit`'s end is the
window's (`AfterWindow`), and the `TailJmpInd` ends the activation. -/
theorem after_tail (hP : ProducerOf P) {τ : Traj (edgeW P mabi) s0} (h0 : s0.frames = [])
    (hz : s0.m.pc = 0) {k : Nat} (hin : InLen τ.len (k + 1)) {g : Nat} {q : Usize} {func n : Std.U32}
    (code : P.prog.funcs[g]? = some (P.W g).mf.ops.val) (hf : (τ.st k).func = g)
    (hcall : (P.W g).mf.ops.val[q.val]? = some (.CallFunc func n))
    (hthunk : P.tbl.thunkOf func.val = some .applyMfaPacked)
    (ht : mach_verify.segprod.tail_mfa_at (P.W g).p0 (P.W g).mf q = ok true)
    (hp : (τ.st k).m.pc = q.val + 3 ∨ (τ.st k).m.pc = q.val + 4) : B P τ.st (k + 1) := by
  have at_ : ∀ j, P.prog.opAt g j = (P.W g).mf.ops.val[j]? := by
    intro j; simp [MachEv.Prog.opAt, code]
  obtain ⟨l, m, o1, o2, o3, o4⟩ := tail_ops ht
  rw [← at_] at o1 o2 o3 o4 hcall
  rcases hp with hp | hp
  · have hcal : P.tbl.calleeAt P.prog g q.val = some (.thunk .applyMfaPacked) := by
      simp [MachEv.AbiTable.calleeAt, hcall, hthunk]
    obtain ⟨i, rfl, f0, p0, ne⟩ := resolver_back h0 hz (hin.le (Nat.le_succ k))
      (edge_running (τ.step k hin)) hf hp (by simp [MachEv.AbiTable.calleeAt, o3])
      (fun _ h => by rw [o3] at h; cases h) o1 o2 hcal
    refine .inr (.inr (.inl ⟨i, ⟨⟨by rw [f0, p0]; exact hcal, q, p0, .inr (by rw [f0]; exact ht)⟩, ?_⟩,
      .inl rfl⟩))
    rw [hP.cret] at ne
    simpa using ne
  · have o : opOf P (τ.st k) = some (.TailJmpInd (P.W g).p0.ri.cret) := by
      simp only [opOf]
      rw [hf, hp]
      exact o4
    exact b_of_end ⟨.TailJmpInd (P.W g).p0.ri.cret, o, trivial⟩

end BeamcProofs.RouteB.Checker.MacroPred
