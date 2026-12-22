import BeamcProofs.CertCheck.BootMax

/-!
# `inv0` on `max(a, b)` (R10, composed)

P3's boot contract `BootMax.boot_maxW` (cut 0 of `max` on `XmaxW`, the lowered code
`maxCode_lowered`, the source's `maxSafe`) composed with `inv0`: `Inv … 0` on that object
(`inv0_max`), and its conclusion reached on path 0 (`inv0_max_fires`: an accepted path, its arm
trace, its walk state at index 0, the coherent target valuation with the entry CSRs, the src walk
start (`srcStart_of`) and the link `ValLink` with a typed src environment).
Remaining hypotheses: `gcG` (V2 `applyGc_grow`) and, in `inv0_max_fires`, `Facts` of that run's
arena (LV `arena_facts_ok_sound` on the final arena of the `check_mach` run, by prefix).
Hand-written object: the real-object half is OPEN `CUTWALK-INV0-REAL-WITNESS`.
-/

namespace BeamcProofs.CertCheck.Inv0Max

open Aeneas Aeneas.Std Result BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.BootMax
open BeamcProofs.Spec FullMachine

variable {World : Type}

open scoped BeamcProofs.CertCheck.Eval in
/-- `MState::new` succeeds. -/
theorem mstate_new : ∃ st0, certcheck_mach.MState.new = ok st0 := by
  have h : (do let _ ← certcheck_mach.MState.new; ok 0#u8 : Result Std.U8) = ok 0#u8 := by
    certcheck_eval
  obtain ⟨s, hs, -⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  exact ⟨s, hs⟩

/-- **An accepted path has a src walk start** (no heap register: both reads are skipped). -/
theorem srcStart_of {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) (hheap : X.abi.heap_reg = ssa_sym.sym.NONE) :
    ∃ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 := by
  obtain ⟨a, w, h⟩ := hA
  obtain ⟨hpc, hpx, hseg, hk, ar4, w1, st, env, rd, lits, bf, ar3, br, ar5, w2, st3, ps, cur,
    tend, mem, heap, heap0, room, ar7, fo, ar8, ps1, w3, trs, al, hsr, hal, hl2, -, -, -, hbf, hpr, htr, hmem, -⟩ :=
    path_valid_start h
  obtain ⟨st0, h0⟩ := mstate_new
  exact ⟨ar5, _, w2, hpc, hpx, hseg, w1, ar3, st, env, rd, lits, ar4, br, bf, trs, ar5, st3, ps, cur,
    tend, mem, ar5, st3, ssa_sym.sym.NONE, st3, ssa_sym.sym.NONE, st0, st3, 0#i64, al, hsr, hal, hpr, htr, hbf,
    hl2, hmem, by rw [if_pos hheap], h0, by rw [if_pos hheap], by rw [if_pos rfl], rfl, rfl⟩

theorem xmaxW_heap (runtime : Runtime World) (arch : BeamcProofs.Sim.MachEv.Arch) (prog : BeamcProofs.Sim.MachEv.Prog) (tbl : BeamcProofs.Sim.MachEv.AbiTable World) :
    (XmaxW runtime arch prog tbl).abi.heap_reg = ssa_sym.sym.NONE := by
  rw [(xmaxW_isMax runtime arch prog tbl).abi]
  simp only [Witness.abi, Witness.none32, ssa_sym.sym.NONE]
  first | rfl | (simp [core.num.U32.MAX]) | (unfold core.num.U32.MAX; rfl) | decide

/-- **`Inv` at index 0 on `max`.** -/
theorem inv0_max (runtime : Runtime World) (arch : BeamcProofs.Sim.MachEv.Arch) (prog : BeamcProofs.Sim.MachEv.Prog) (tbl : BeamcProofs.Sim.MachEv.AbiTable World) (process : Process World)
    (σt : BeamcProofs.Sim.MachEv.State World)
    (init : BeamcProofs.Sim.MachEv.Init arch BeamcProofs.Sim.F0.AbiWitness.abiReal prog 0 σt)
    (hyh : σt.proc.youngLo.toNat ≤ (σt.m.regs arch.heapReg).toNat) (hra : arch.raPush ≤ 8) (π : Nat → Nat) (R : BeamcProofs.SsaSym.W.Reads)
    (gcG : GcGrows)
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → Nat → Option (BitVec 64)} {W : BeamcProofs.CertCheck.CutWalk.SegCalls}
    (lift : ∀ (pi : Std.Usize) (Zn : BeamcProofs.CertCheck.Region.Zones) lits a (E : BeamcProofs.SsaSym.W.WEnv) ρ φ
      (ps : certcheck_mach.path_check.P),
      CohAtE Zn (BeamcProofs.SsaSym.W.Reads.ofState σt.m) lits a E ρ φ →
      E.csr = (fun r => some (σt.m.regs r)) →
      E.spEntry = (⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ : EntryPin).sp → E.ctx = (⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ : EntryPin).ctx →
      (XmaxW runtime arch prog tbl).syms.Of E →
      E.view.Le (BeamcProofs.Sim.MachEv.heapView (XmaxW runtime arch prog tbl).arch (XmaxW runtime arch prog tbl).prog σt) →
      ∃ npin, BeamcProofs.CertCheck.Walk.CohAtW Zn (BeamcProofs.SsaSym.W.Reads.ofState σt.m)
        (BeamcProofs.Sim.MachEv.heapView (XmaxW runtime arch prog tbl).arch (XmaxW runtime arch prog tbl).prog σt) (cm pi) (ma pi) E.valNode npin lits
        (fun k => σt.m.regs k) (⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ : EntryPin).sp (⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ : EntryPin).ctx (XmaxW runtime arch prog tbl).syms a ∧
        BeamcProofs.CertCheck.PendPin.PendPinned (pw pi) a.1 ps npin)
    (tpc : ∀ pi ci ar0 w0 y psT lits, ci.val = 0 → Accepted (XmaxW runtime arch prog tbl) pi ci ar0 w0 →
      TgtAt (XmaxW runtime arch prog tbl) pi ci ar0 w0 0 y psT lits → TgtPc (XmaxW runtime arch prog tbl) W ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ ci σt y)
    (pf0 : ∀ pi ci ar0 w0 y psT lits, ci.val = 0 → Accepted (XmaxW runtime arch prog tbl) pi ci ar0 w0 →
      TgtAt (XmaxW runtime arch prog tbl) pi ci ar0 w0 0 y psT lits →
      BeamcProofs.CertCheck.PendPin.PendFree psT lits (y.1, y.2.1)) :
    Inv (XmaxW runtime arch prog tbl) (fun k => σt.m.regs k) ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ cm ma pw W 0 π 0 (s0 process (argOf σt 0) (argOf σt 1)) σt :=
  inv0 (boot_maxW runtime arch prog tbl process σt init hyh hra) R gcG
    (Inv0Witness.srcStartBlock (xmaxW_isMax runtime arch prog tbl)) lift tpc pf0

/-- **Its conclusion is reached**: on path 0 of cut 0, an accepted run with an arm trace and a
walk state at index 0, whose target valuation is coherent with `σt` and has the entry CSRs. -/
theorem inv0_max_fires (runtime : Runtime World) (arch : BeamcProofs.Sim.MachEv.Arch) (prog : BeamcProofs.Sim.MachEv.Prog) (tbl : BeamcProofs.Sim.MachEv.AbiTable World) (process : Process World)
    (σt : BeamcProofs.Sim.MachEv.State World)
    (init : BeamcProofs.Sim.MachEv.Init arch BeamcProofs.Sim.F0.AbiWitness.abiReal prog 0 σt)
    (hyh : σt.proc.youngLo.toNat ≤ (σt.m.regs arch.heapReg).toNat) (hra : arch.raPush ≤ 8) (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows)
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → Nat → Option (BitVec 64)} {W : BeamcProofs.CertCheck.CutWalk.SegCalls}
    (lift : ∀ (pi : Std.Usize) (Zn : BeamcProofs.CertCheck.Region.Zones) lits a (E : BeamcProofs.SsaSym.W.WEnv) ρ φ
      (ps : certcheck_mach.path_check.P),
      CohAtE Zn (BeamcProofs.SsaSym.W.Reads.ofState σt.m) lits a E ρ φ →
      E.csr = (fun r => some (σt.m.regs r)) →
      E.spEntry = (⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ : EntryPin).sp → E.ctx = (⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ : EntryPin).ctx →
      (XmaxW runtime arch prog tbl).syms.Of E →
      E.view.Le (BeamcProofs.Sim.MachEv.heapView (XmaxW runtime arch prog tbl).arch (XmaxW runtime arch prog tbl).prog σt) →
      ∃ npin, BeamcProofs.CertCheck.Walk.CohAtW Zn (BeamcProofs.SsaSym.W.Reads.ofState σt.m)
        (BeamcProofs.Sim.MachEv.heapView (XmaxW runtime arch prog tbl).arch (XmaxW runtime arch prog tbl).prog σt) (cm pi) (ma pi) E.valNode npin lits
        (fun k => σt.m.regs k) (⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ : EntryPin).sp (⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ : EntryPin).ctx (XmaxW runtime arch prog tbl).syms a ∧
        BeamcProofs.CertCheck.PendPin.PendPinned (pw pi) a.1 ps npin)
    (tpc : ∀ pi ci ar0 w0 y psT lits, ci.val = 0 → Accepted (XmaxW runtime arch prog tbl) pi ci ar0 w0 →
      TgtAt (XmaxW runtime arch prog tbl) pi ci ar0 w0 0 y psT lits → TgtPc (XmaxW runtime arch prog tbl) W ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ ci σt y)
    (pf0 : ∀ pi ci ar0 w0 y psT lits, ci.val = 0 → Accepted (XmaxW runtime arch prog tbl) pi ci ar0 w0 →
      TgtAt (XmaxW runtime arch prog tbl) pi ci ar0 w0 0 y psT lits →
      BeamcProofs.CertCheck.PendPin.PendFree psT lits (y.1, y.2.1)) :
    ∃ ar0 tr y psT lits, Accepted (XmaxW runtime arch prog tbl) 0#usize 0#usize ar0 0#u64 ∧
      PathTrace (XmaxW runtime arch prog tbl) 0#usize 0#usize tr ∧ 0 < tr.length ∧
      TgtAt (XmaxW runtime arch prog tbl) 0#usize 0#usize ar0 0#u64 0 y psT lits ∧
      (BeamcProofs.CertCheck.Walk.Facts y.1 →
      ∃ (Zn : BeamcProofs.CertCheck.Region.Zones)
        (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
        (npin : Nat → Option (BitVec 64)),
        BeamcProofs.CertCheck.Walk.CohAtW Zn (BeamcProofs.SsaSym.W.Reads.ofState σt.m)
          (BeamcProofs.Sim.MachEv.heapView (XmaxW runtime arch prog tbl).arch (XmaxW runtime arch prog tbl).prog σt) (cm 0#usize) (ma 0#usize) vn npin
          psT.lits (fun k => σt.m.regs k) (⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ : EntryPin).sp (⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ : EntryPin).ctx (XmaxW runtime arch prog tbl).syms (y.1, y.2.1) ∧
        ∃ arS0 psS0 wS0, SrcStart (XmaxW runtime arch prog tbl) 0#usize 0#usize ar0 0#u64 arS0 psS0 wS0 ∧
          ∃ (b k : Nat) (arS : BeamcCore.Opt.ssa_sym.sym.Arena) (psS : certcheck_mach.path_check.P)
            (Es : BeamcProofs.SsaSym.Env),
            SrcSync (XmaxW runtime arch prog tbl) 0#usize (cutBlock (XmaxW runtime arch prog tbl) 0) arS0 psS0 wS0
              b k arS psS ∧
            BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS) Es
              (XmaxW runtime arch prog tbl).f (XmaxW runtime arch prog tbl).entry psS
              (s0 process (argOf σt 0) (argOf σt 1)).frame.regs (b, k) ∧
            ValLinkV arS arS vn Es ∧
            BeamcProofs.SsaSym.EnvTyped (XmaxW runtime arch prog tbl).f Es) := by
  have hX := xmaxW_isMax (World := World) runtime arch prog tbl
  obtain ⟨ar0, hA⟩ := Inv0Witness.accepted hX (pi := 0#usize) (.inl rfl)
  obtain ⟨tr, hT, hlen⟩ := Inv0Witness.pathTrace hX (pi := 0#usize) (.inl rfl)
  obtain ⟨y, psT, lits, ht, hy⟩ := Inv0Witness.tgtAt0 hA
  refine ⟨ar0, tr, y, psT, lits, hA, hT, hlen, ht, fun fa => ?_⟩
  obtain ⟨Zn, vn, npin, hc, -, -, -, -, hsrc, -⟩ :=
    inv0_max runtime arch prog tbl process σt init hyh hra (fun _ => 0) R gcG lift tpc pf0 0#usize 0#usize ar0 0#u64
      tr (by simp) hA hT hlen (fun j hj => absurd hj (Nat.not_lt_zero _)) y psT lits ht fa hy
  obtain ⟨arS0, psS0, wS0, hs⟩ := srcStart_of hA (xmaxW_heap runtime arch prog tbl)
  obtain ⟨b, k, arS, psS, Es, hsync, -, -, -, henv, hty, -, -, hlink, -⟩ := hsrc arS0 psS0 wS0 hs
  exact ⟨Zn, vn, npin, hc, arS0, psS0, wS0, hs, b, k, arS, psS, Es, hsync, henv, hlink, hty⟩

end BeamcProofs.CertCheck.Inv0Max
