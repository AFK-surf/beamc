import BeamcProofs.CertCheck.StartNodes
import BeamcProofs.CertCheck.PendFreeStart

/-!
# `Inv` at index 0 with its `lift` proved (`CUT-P-START`; P1)

`StartLift.cohAtP_start` at the preamble's state (`StartNodes.startShape_of_startRun`) gives `inv0`'s
`lift`; `srcStartBlock_of` gives its `srcStartBlock` from `src_walk`'s own check. What is left of the `lift` is the run's: the memory prophecy of epoch 0 is the machine's memory at the
cut (`hma`; `MemAtProphecy.memAtOf_start`), and the call prophecy has a word for every paired result
(`pwAll`). `CmpProphecyAt` is not needed here: the start takes `cm` as it is, and evaluates the
arena's comparison nodes under it (`cmpInv_whole`).
-/

namespace BeamcProofs.CertCheck.CutWalk

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Walk
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- The call prophecy `pw`, keyed by the source value, has a word for the value of every paired result
of every path of cut `c`. -/
def PairedWords (X : CutCtx World) (c : Nat) (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.Rets) : Prop :=
  ∀ (pi ci : Std.Usize) ar0 w0 (y : BeamcProofs.RouteB.Checker.Walk.WState) psT lits, ci.val = c →
    Accepted X pi ci ar0 w0 → TgtAt X pi ci ar0 w0 0 y psT lits →
    ∀ v (k : Std.U32), BeamcProofs.CertCheck.PendPin.Pend psT v → y.1.nodes.val[v]? = some (.Val k) →
      ∃ w, (pw pi).word k.val = some w

/-- **`inv0`'s `lift`**, from the run's prophecies. -/
theorem startLift_of {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.Rets} {σt : BeamcProofs.Sim.MachEv.State World}
    -- the run's memory of the start's epoch is the machine's (`StartSide.mem`)
    (hma : ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
      TgtAt X pi ci ar0 w0 0 y psT lits → ma pi y.2.1.epoch.val = some σt.m.mem)
    (pwAll : PairedWords X c pw) :
    StartLiftOb X entryCsr pin c cm ma pw σt := by
  intro pi ci ar0 w0 y psT lits hci hacc ht fa pf Zn E ρ φ hco hcsr hsp hctx hsy hvw
  have words := pwAll pi ci ar0 w0 y psT lits hci hacc ht
  have hm := hma pi ci ar0 w0 y psT lits hci hacc ht
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, env, rd, ar4, br, bf, tr, al, hsr, hal, hpr, htr, hbf, hw⟩ := ht
  obtain ⟨rfl, rfl⟩ := WalkRun.zero hw rfl
  have no : ar4.overflow = false := fa.2.2.1
  have vals := BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP env rd lits bf br tr al)
    rfl hpr no
  have sh := BeamcProofs.CertCheck.StartNodes.startShape_of_startRun hsr (paired_results_grow hpr) no
  simp only at hm
  rw [sh.epoch] at hm
  exact BeamcProofs.CertCheck.StartLift.cohAtP_start
    (P := fun E' => WalkEnv entryCsr pin.sp pin.ctx X.syms E' ∧ E'.view = E.view)
    (fun E1 E2 a h => ⟨frameStable_walkEnv entryCsr pin.sp pin.ctx X.syms E1 E2 a h.1, a.2.1.trans h.2⟩)
    (cm pi) (ma pi) _ (pw pi).word hco fa sh pf
    (fun v ⟨e, he, _, u, hu, hv⟩ => hv ▸ vals e he u hu) words hm
    (fun k wa wb _ => by rw [hsy.2.1]; rfl) hvw ⟨⟨⟨hcsr, hsp, hctx⟩, hsy⟩, rfl⟩

/-- `src_walk` starts at the start cut's src block, or refuses (`CC_FORMAT`; R3 #1707). -/
theorem src_walk_start {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {cert : certfmt.Cert} {ci : Std.Usize} {px : certfmt.PathExt} {pc : opt_verify.cut.PathCert}
    {ps : certcheck_mach.path_check.P} {w : Std.U64}
    {fo : certcheck_mach.path_check.SrcOut} {ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps' : certcheck_mach.path_check.P} {w' : Std.U64}
    (h : certcheck_mach.path_check.src_walk ar f cert ci px pc ps w = ok (fo, ar', ps', w'))
    (good : ∀ c, fo = .Bad c → c = opt_verify.VALID) {b : Std.U32}
    (hb : pc.f_blocks.val[0]? = some b) :
    ∃ p, cert.cut.cuts.val[ci.val]? = some p ∧ b = p.2 := by
  have ne : certcheck.CC_FORMAT ≠ opt_verify.VALID := by
    unfold opt_verify.VALID certcheck.CC_FORMAT; decide
  unfold certcheck_mach.path_check.src_walk at h
  dsimp only at h
  split at h
  · ok_inj h; exact absurd (good _ h.1.symm) ne
  split at h
  · ok_inj h; exact absurd (good _ h.1.symm) ne
  obtain ⟨⟨g0, start⟩, hc, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, hce⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hc
  try dsimp only at h
  obtain ⟨e, he, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hee : e = false := by
    unfold alloc.vec.Vec.is_empty at he
    have := Result.ok_injective he
    rw [← this]
    cases hl : pc.f_blocks.val with
    | nil => rw [hl] at hb; simp at hb
    | cons x xs => simp [hl]
  subst hee
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨i3, hi3, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨h0, e3⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi3
  have eb : b = i3 := by
    have : pc.f_blocks.val[0]? = some i3 := by
      rw [e3]; exact List.getElem?_eq_getElem h0
    rw [hb] at this; exact Option.some.inj this
  split at h
  · ok_inj h; exact absurd (good _ h.1.symm) ne
  · rename_i hs
    exact ⟨(g0, start), by rw [hce]; exact List.getElem?_eq_getElem hlt, by
      rw [eb]; exact UScalar.eq_of_val_eq (by simpa using hs)⟩

/-- **`srcStartBlock`**: an accepted path's src walk starts at its cut's src block. -/
theorem srcStartBlock_of {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    (hpc : pi.val < X.cert.cut.paths.val.length) (hacc : Accepted X pi ci ar0 w0) (b : Std.U32)
    (hb : X.cert.cut.paths.val[pi.val].f_blocks.val[0]? = some b) : b.val = cutBlock X ci.val := by
  obtain ⟨ar', w', h⟩ := hacc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fo, _, _, _, _,
    -, -, -, -, -, -, -, -, -, hsrc, out⟩ := path_valid_start h
  obtain ⟨p, hp, e⟩ := src_walk_start hsrc (fun c hc => by
    subst hc
    rcases out with ⟨_, e⟩ | ⟨_, _, e⟩ | e | ⟨_, _, e, -⟩ <;> cases e
    rfl) hb
  simp [cutBlock, hp, e]

/-- **`Inv` at index 0**, its `lift`, `srcStartBlock` and `pf0` proved: from the contract, the producer's machine
position (`tpc`), the preamble's reads (`StartReads`) and the run's prophecies. -/
theorem inv0_start {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {π : Nat → Nat} {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.Rets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hC : CutContract X entryCsr pin c σs σt) (R : Reads) (gcG : GcGrows)
    (sd : StartSide X c pin ma σt) (pwAll : PairedWords X c pw)
    (pwT : ∀ pi, BeamcProofs.CertCheck.PendFreeStart.RetsTyped X.f (pw pi))
    (tpc : ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
      TgtAt X pi ci ar0 w0 0 y psT lits → TgtPc X W pin ci σt y)
    (reads : BeamcProofs.CertCheck.PendFreeStart.StartReads X c) :
    Inv X entryCsr pin cm ma pw W c π 0 σs σt :=
  inv0 hC R gcG (fun _ _ _ _ hpc hci hacc b hb => by
    rw [← hci]; exact srcStartBlock_of hpc hacc b hb) sd
    (startLift_of sd.mem pwAll) tpc reads pwT

end BeamcProofs.CertCheck.CutWalk
