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
  obtain ⟨a, w, h, -⟩ := hA
  obtain ⟨hpc, hpx, hseg, hk, ar4, w1, st, stM, env, rd, lits, bf, ar3, br, ar5, w2, st3, ps, cur,
    sp, ar4s, st2s, ps0, tend, mem, heap, heap0, room, ar7, fo, ar8, ps1, w3, trs, al,
    hsr, hal, hsm, hsp, hasp, hl2, -, -, -, hbf, hpr, htr, hmem, -⟩ :=
    path_valid_start h
  obtain ⟨st0, h0⟩ := mstate_new
  exact ⟨ar5, _, w2, hpc, hpx, hseg, w1, ar3, st, stM, env, rd, lits, ar4, br, bf, trs, sp, ar4s, st2s, ps0,
    ar5, st3, ps, cur, tend, mem, ar5, st3, ssa_sym.sym.NONE, st3, ssa_sym.sym.NONE, st0, st3, 0#i64, al,
    hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hl2, hmem, by rw [if_pos hheap], h0, by rw [if_pos hheap],
    by rw [if_pos rfl], rfl, rfl⟩

theorem xmaxW_heap (runtime : Runtime World) (arch : BeamcProofs.Sim.MachEv.Arch) (prog : BeamcProofs.Sim.MachEv.Prog) (tbl : BeamcProofs.Sim.MachEv.AbiTable World) :
    (XmaxW runtime arch prog tbl).abi.heap_reg = ssa_sym.sym.NONE := by
  rw [(xmaxW_isMax runtime arch prog tbl).abi]
  simp only [Witness.abi, Witness.none32, ssa_sym.sym.NONE]
  first | rfl | (simp [core.num.U32.MAX]) | (unfold core.num.U32.MAX; rfl) | decide

/-- `src_must_facts` on `max` stops at block 0's `CmpLt`, so it leaves `tags` and `sizes` unchanged. -/
theorem smSound_max (runtime : Runtime World) (arch : BeamcProofs.Sim.MachEv.Arch)
    (prog : BeamcProofs.Sim.MachEv.Prog) (tbl : BeamcProofs.Sim.MachEv.AbiTable World)
    (process : Process World) (σt : BeamcProofs.Sim.MachEv.State World) :
    ∀ ci ar0 w0 w1 ar3 ar4 st stM env rd lits (Es : BeamcProofs.SsaSym.Env),
      ci.val = 0 →
      StartRun (XmaxW runtime arch prog tbl).f (XmaxW runtime arch prog tbl).cert
        (XmaxW runtime arch prog tbl).abi (XmaxW runtime arch prog tbl).bifs 0 ar0 w0 w1 ar3 st env rd lits →
      ar3.overflow = false →
      ar3.nodes.val <+: ar4.nodes.val →
      (∀ ps : certcheck_mach.path_check.P, ps.env = env → ps.readable = rd →
        BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena ar3) Es
          (XmaxW runtime arch prog tbl).f (XmaxW runtime arch prog tbl).entry ps
          (s0 process (argOf σt 0) (argOf σt 1)).frame.regs
          (cutBlock (XmaxW runtime arch prog tbl) 0, 0)) →
      BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 (XmaxW runtime arch prog tbl).f
        (XmaxW runtime arch prog tbl).cert ci st = ok stM →
      BeamcProofs.CertCheck.SrcMustFacts.TagsSound ar4 st (fun ov => Es.val ov.val) stM.tags.val ∧
      BeamcProofs.CertCheck.SrcMustFacts.SizesSound ar4 st (fun ov => Es.val ov.val) stM.sizes.val := by
  have hX := xmaxW_isMax (World := World) runtime arch prog tbl
  intro ci _ _ _ _ ar4 st stM _ _ _ Es hci0 _ _ _ _ hsm
  have hf := hX.f
  have hct := hX.cert
  rw [hf, hct] at hsm
  let ps : BeamcProofs.CertCheck.SrcMustFacts.PrefixSound Witness.maxFn (fun ov => Es.val ov.val) := {
    At := fun blk idx _ => blk = 0 ∧ idx = 0
    tupleGet := by rintro blk idx b _ _ _ _ _ hb hi ⟨rfl, rfl⟩ _; simp [Witness.maxFn, Witness.vec] at hb; cases hb; simp at hi
    consHead := by rintro blk idx b _ _ _ _ hb hi ⟨rfl, rfl⟩ _; simp [Witness.maxFn, Witness.vec] at hb; cases hb; simp at hi
    consTail := by rintro blk idx b _ _ _ _ hb hi ⟨rfl, rfl⟩ _; simp [Witness.maxFn, Witness.vec] at hb; cases hb; simp at hi
    silent := by rintro blk idx b si _ hb hi hsi ⟨rfl, rfl⟩; simp [Witness.maxFn, Witness.vec] at hb; cases hb; simp at hi; cases hi; simp at hsi
    pureDef := by rintro blk idx b si _ _ hb hi hsi ⟨rfl, rfl⟩; simp [Witness.maxFn, Witness.vec] at hb; cases hb; simp at hi; cases hi; simp at hsi
    jump := by rintro blk idx b _ _ _ _ _ hb hi ht _ _ ⟨rfl, rfl⟩; simp [Witness.maxFn, Witness.vec] at hb; cases hb; simp at hi
  }
  exact BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_sound ps
    (fun _ => by simp only [Witness.maxCert, Witness.vec, hci0]; exact ⟨rfl, rfl⟩) hsm

/-- **`Inv` at index 0 on `max`.** -/
theorem inv0_max (runtime : Runtime World) (arch : BeamcProofs.Sim.MachEv.Arch) (prog : BeamcProofs.Sim.MachEv.Prog) (tbl : BeamcProofs.Sim.MachEv.AbiTable World) (process : Process World)
    (σt : BeamcProofs.Sim.MachEv.State World)
    (init : BeamcProofs.Sim.MachEv.Init arch BeamcProofs.Sim.F0.AbiWitness.abiReal prog 0 σt)
    (hyh : σt.proc.youngLo.toNat ≤ (σt.m.regs arch.heapReg).toNat) (hra : arch.raPush ≤ 8) (π : Nat → Nat) (R : BeamcProofs.SsaSym.W.Reads)
    (gcG : GcGrows)
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : BeamcProofs.CertCheck.CutWalk.SegCalls}
    (lift : StartLiftOb (XmaxW runtime arch prog tbl) (fun k => σt.m.regs k) ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ 0 cm ma pw σt)
    (sd : StartSide (XmaxW runtime arch prog tbl) 0 ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr,
        BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ cm ma σt)
    (tpc : ∀ pi ci ar0 w0 y psT lits, ci.val = 0 → Accepted (XmaxW runtime arch prog tbl) pi ci ar0 w0 →
      TgtAt (XmaxW runtime arch prog tbl) pi ci ar0 w0 0 y psT lits → TgtPc (XmaxW runtime arch prog tbl) W ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ ci σt y)
    (sr : BeamcProofs.CertCheck.PendFreeStart.StartReads (XmaxW runtime arch prog tbl) 0)
    (pwT : ∀ pi ar0 w0, BeamcProofs.CertCheck.PendFreeStart.RetsTyped (XmaxW runtime arch prog tbl).f (pw pi ar0 w0))
    (asp0 : SrcProjsStartOb (XmaxW runtime arch prog tbl) (fun k => σt.m.regs k)
      ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ 0 cm ma
      (s0 process (argOf σt 0) (argOf σt 1)) σt) :
    Inv (XmaxW runtime arch prog tbl) (fun k => σt.m.regs k) ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ cm ma pw W 0 π 0 (s0 process (argOf σt 0) (argOf σt 1)) σt :=
  inv0 (boot_maxW runtime arch prog tbl process σt init hyh hra) R gcG
    (Inv0Witness.srcStartBlock (xmaxW_isMax runtime arch prog tbl)) sd lift tpc sr pwT asp0
    (smSound_max runtime arch prog tbl process σt)

/-- **Its conclusion is reached**: on path 0 of cut 0, an accepted run with an arm trace and a
walk state at index 0, whose target valuation is coherent with `σt` and has the entry CSRs. -/
theorem inv0_max_fires (runtime : Runtime World) (arch : BeamcProofs.Sim.MachEv.Arch) (prog : BeamcProofs.Sim.MachEv.Prog) (tbl : BeamcProofs.Sim.MachEv.AbiTable World) (process : Process World)
    (σt : BeamcProofs.Sim.MachEv.State World)
    (init : BeamcProofs.Sim.MachEv.Init arch BeamcProofs.Sim.F0.AbiWitness.abiReal prog 0 σt)
    (hyh : σt.proc.youngLo.toNat ≤ (σt.m.regs arch.heapReg).toNat) (hra : arch.raPush ≤ 8) (R : BeamcProofs.SsaSym.W.Reads) (gcG : GcGrows)
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : BeamcProofs.CertCheck.CutWalk.SegCalls}
    (lift : StartLiftOb (XmaxW runtime arch prog tbl) (fun k => σt.m.regs k) ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ 0 cm ma pw σt)
    (sd : StartSide (XmaxW runtime arch prog tbl) 0 ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr,
        BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ cm ma σt)
    (tpc : ∀ pi ci ar0 w0 y psT lits, ci.val = 0 → Accepted (XmaxW runtime arch prog tbl) pi ci ar0 w0 →
      TgtAt (XmaxW runtime arch prog tbl) pi ci ar0 w0 0 y psT lits → TgtPc (XmaxW runtime arch prog tbl) W ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ ci σt y)
    (sr : BeamcProofs.CertCheck.PendFreeStart.StartReads (XmaxW runtime arch prog tbl) 0)
    (pwT : ∀ pi ar0 w0, BeamcProofs.CertCheck.PendFreeStart.RetsTyped (XmaxW runtime arch prog tbl).f (pw pi ar0 w0))
    (asp0 : SrcProjsStartOb (XmaxW runtime arch prog tbl) (fun k => σt.m.regs k)
      ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩ 0 cm ma
      (s0 process (argOf σt 0) (argOf σt 1)) σt) :
    ∃ ar0 tr y psT lits, Accepted (XmaxW runtime arch prog tbl) 0#usize 0#usize ar0 0#u64 ∧
      PathTrace (XmaxW runtime arch prog tbl) 0#usize 0#usize tr ∧ 0 < tr.length ∧
      TgtAt (XmaxW runtime arch prog tbl) 0#usize 0#usize ar0 0#u64 0 y psT lits ∧
      (BeamcProofs.CertCheck.Walk.Facts y.1 → BeamcProofs.CertCheck.Walk.ValUniq y.1 →
      ∃ (Zn : BeamcProofs.CertCheck.Region.Zones)
        (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
        (npin : Nat → Option (BitVec 64)),
        BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV (XmaxW runtime arch prog tbl) (fun k => σt.m.regs k)
            ⟨σt.m.regs arch.spReg, σt.proc.ctxAddr, BeamcProofs.Sim.MachEv.heapView arch prog σt⟩
                (ma 0#usize ar0 0#u64) Zn npin y psT)
          Zn (BeamcProofs.SsaSym.W.Reads.ofState (seen (XmaxW runtime arch prog tbl) W 0#usize σt y).m)
          (BeamcProofs.Sim.MachEv.heapView (XmaxW runtime arch prog tbl).arch (XmaxW runtime arch prog tbl).prog σt)
              (cm 0#usize ar0 0#u64)
          (ma 0#usize ar0 0#u64) vn npin
          psT.lits (y.1, y.2.1) ∧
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
  obtain ⟨y, psT, lits, ht, -⟩ := Inv0Witness.tgtAt0 hA
  refine ⟨ar0, tr, y, psT, lits, hA, hT, hlen, ht, fun fa vu => ?_⟩
  obtain ⟨Zn, vn, npin, hc, -, -, -, -, hsrc, -⟩ :=
    inv0_body (boot_maxW runtime arch prog tbl process σt init hyh hra) R gcG (Inv0Witness.srcStartBlock hX) sd lift tpc
      sr pwT asp0 (smSound_max runtime arch prog tbl process σt) 0#usize 0#usize ar0 0#u64 (by simp) hA y psT lits ht fa vu
  obtain ⟨arS0, psS0, wS0, hs⟩ := srcStart_of hA (xmaxW_heap runtime arch prog tbl)
  -- at the start no barrier has passed
  have hb0 : psT.bars.val.length = 0 := by
    unfold TgtAt at ht
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hasp, hw⟩ := ht
    obtain ⟨-, rfl⟩ := WalkRun.zero hw rfl
    obtain ⟨_, _, -, ⟨ws, hps0⟩⟩ := apply_src_projs_fields hasp
    rw [hps0] at hpos
    simp [startP, alloc.vec.Vec.new] at hpos
  rcases hsrc arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, _, ⟨-, hlag⟩, hsync, hnp, -, -, henv, hty, -, -, hlink, -⟩ |
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpos, -⟩
  swap
  · omega
  obtain rfl := hlag.resolve_right fun h => by have := h.2.2; omega
  exact ⟨Zn, vn, npin, hc, arS0, psS0, wS0, hs, b, k, arS, psS, Es, hsync, henv, hlink.1, hty⟩

end BeamcProofs.CertCheck.Inv0Max
