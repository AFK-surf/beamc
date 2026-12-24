import BeamcProofs.CertCheck.BifCmpEff
import BeamcProofs.CertCheck.BifCmpSpArg
import BeamcProofs.CertCheck.ZonesIn
import BeamcProofs.RouteB.E2.EnterInv
import BeamcProofs.Sim.BifCmpStackKept

/-!
# FRAME-KEPT-BRIDGE: `kept` from the machine's comparison row (P1)

`FrameKept.RowKeepsFrame` speaks of offsets from the walk's `E.spEntry`; BifCmp's row
(`BifCmpStackKept.bifCmp_stack_kept`) of the machine's aligned words from `sp` up to `stackTop`.

* `rowKeepsFrame_of_stack`: the first from the second. The upper bound is the walk's stack zone,
  which is the machine's (`ZonesIn`); the lower one and the alignment are the frame's: the call's
  `sp` is at or below the entry SP (`hle_of_offset`), and the entry SP is 8-aligned;
* `hle_of_offset`: the call's `sp` is at or below the entry SP, from the producer's offset
  (`PinInv`'s SP half, `EnterInv`), whether the frame is up or not;
* `kept_bifCmp`: `cohAtP_bifcmp_producer`'s premise `kept`, with BIFCMP-SP-ARG from the producer's
  `sp_node` (`BifCmpSpArg`);
* `cohAtP_bifcmp_producer_row`: `cohAtP_bifcmp_producer` with `kept` and `row` discharged from the
  runtime's row (`RowSat`).
-/

namespace BeamcProofs.CertCheck.FrameKeptBridge

open Aeneas Aeneas.Std Result
open BeamcCore.CertCheck
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.BifCmpWalk
open BeamcProofs.CertCheck.FrameKept
open BeamcProofs.CertCheck.AddSound (Grows)
open BeamcProofs.CertCheck.SegprodSound (WFC XA)
open BeamcProofs.CertCheck.ZonesOf (stackZ)
open BeamcProofs.Sim.MachEv (InStack)

variable {W : Type} {arch : BeamcProofs.Sim.MachEv.Arch} {abi : BeamcProofs.Sim.MachEv.Abi}
  {prog : BeamcProofs.Sim.MachEv.Prog} {runtime : BeamcProofs.Spec.Runtime W}
  {Zn : BeamcProofs.CertCheck.Region.Zones}

/-- An offset `j` in `[sk, 0]` from `e`, where `e + sk = p` does not lie above `e`: no wrap. -/
theorem off_ge {e p : BitVec 64} {sk j : I64} (hp : p = e + sk.bv) (hle : p.toNat ≤ e.toNat)
    (h1 : sk.val ≤ j.val) (h0 : j.val ≤ 0) :
    p.toNat ≤ (e + j.bv).toNat ∧ ((e + j.bv).toNat : Int) = e.toNat + j.val := by
  have es : sk.val = sk.bv.toInt := rfl
  have ej : j.val = j.bv.toInt := rfl
  rw [es, ej] at h1
  rw [ej] at h0 ⊢
  subst hp
  have := e.isLt
  have := sk.bv.isLt
  have := j.bv.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h1 h0 ⊢
  rw [BitVec.toInt_eq_toNat_cond] at h1
  rw [BitVec.toNat_add] at hle ⊢
  rw [BitVec.toNat_add]
  split at h1 <;> split at h1 <;> split <;> split at h0 <;> omega

/-- **`RowKeepsFrame` from the machine's stack rule**: every aligned word from the call's `sp` up to
`stackTop` is kept (`hk`, `bifCmp_stack_kept`). -/
theorem rowKeepsFrame_of_stack {s s' : BeamcProofs.Sim.MachEv.State W}
    (hk : ∀ a, InStack arch s a → a % 8 = 0 →
      s'.m.mem.read64 (BitVec.ofNat 64 a) = s.m.mem.read64 (BitVec.ofNat 64 a))
    (hz : ∀ a w, Zn.stack a w → stackZ s a w) {spE : BitVec 64}
    (hle : (s.m.regs arch.spReg).toNat ≤ spE.toNat) (al : spE.toNat % 8 = 0)
    {P : WEnv → Prop} (hP : ∀ E, P E → E.spEntry = spE) (A : Arena) (S : MState) :
    RowKeepsFrame P Zn (Reads.ofState s.m) (Reads.ofState s'.m) arch.spReg A S := by
  intro E ρ φ _ hE sk hsp j h1 h0 h8 hs _ _
  rw [hP E hE] at hsp hs ⊢
  obtain ⟨lo, ev⟩ := off_ge (p := s.m.regs arch.spReg) hsp hle h1 h0
  have h := hk (spE + j.bv).toNat ⟨lo, (hz _ _ hs).2.2⟩ (by omega)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  exact h

/-- **The call's `sp` is at or below the entry SP**, from the producer's offset `d` (`PinInv`: `sp`
is the entry SP plus `d`; `EnterInv`: `d` is `0` or minus the frame size), so it needs neither that
the frame is up nor the activation chain. The stack lies above `2 ^ 31` (`EntryInit`) and a frame is
below it (`FrameFits`): no wrap. -/
theorem hle_of_offset (fits : prog.FrameFits arch) {s : BeamcProofs.Sim.MachEv.State W}
    {spE : BitVec 64} {d : I64} (hsp : s.m.regs arch.spReg = spE + d.bv)
    (ent : BeamcProofs.RouteB.E2.EnterInv (prog.frameSize s.func) s d.val)
    (low : 2 ^ 31 ≤ spE.toNat) : (s.m.regs arch.spReg).toNat ≤ spE.toNat := by
  have hd : d.bv = BitVec.ofInt 64 d.val := (BitVec.ofInt_toInt (x := d.bv)).symm
  have h31 : prog.frameSize s.func < 2 ^ 31 := by
    rcases fits s.func with h | ⟨-, h⟩
    · rw [h]; decide
    · exact h
  rcases ent with h | ⟨h, -⟩
  · have e : s.m.regs arch.spReg = spE := by rw [hsp, hd, h]; simp
    rw [e]
  · have ef : (BitVec.ofNat 64 (prog.frameSize s.func)).toNat = prog.frameSize s.func := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have e : s.m.regs arch.spReg = spE - BitVec.ofNat 64 (prog.frameSize s.func) := by
      rw [hsp, hd, h, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.sub_eq_add_neg]
    rw [e, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ef]; omega), ef]
    omega

/-- **FRAME-KEPT at the producer's `B_BIFCMP` step**: `cohAtP_bifcmp_producer`'s premise `kept`,
from the runtime's row (`hrow`), the zones (`hz`), the frame (`hle`: `hle_of_offset`; `al`) and the
producer's stack offset (`hsp`). -/
theorem kept_bifCmp {m m' : BeamcProofs.Sim.MachEv.State W} {tr : BeamcProofs.Spec.Trace}
    {thunkOf : Nat → Option BeamcProofs.Sim.MachEv.ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
    (hrow : BeamcProofs.Sim.MachEv.RowSat arch abi prog runtime signals
      ((BeamcProofs.Sim.MachEv.abiTable (W := W) arch thunkOf unpack exportOf).row (.rt .BifCmp))
      m tr m')
    (hz : ∀ a w, Zn.stack a w → stackZ m a w)
    {entryCsr : Nat → BitVec 64} {spE ctxE : BitVec 64} {Y : Syms}
    (hle : (m.m.regs arch.spReg).toNat ≤ spE.toNat) (al : spE.toNat % 8 = 0)
    -- the producer's step
    {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {arP arP' : XA} {k : U32} {pos : Usize}
    {sp sp' : I64} {start : Usize} {on_path on' : alloc.vec.Vec U32} {first prev first1 prev1 : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hone : mach_verify.segprod.one_op p mf sigs atoms arP (.CallRt .BifCmp k) pos sp start on_path
      first prev sub = ok (.Ok (.Step (.Barrier mach_verify.segprod.B_BIFCMP imm args ro) ws),
        p', arP', sp', on', first1, prev1, sub'))
    (hreg : p.ri.sp.val = arch.spReg) (hsp : m.m.regs p.ri.sp.val = spE + sp.bv)
    {A : Arena} {S : MState} (g : Grows arP' A) (wf : WFC A)
    {carry : alloc.vec.Vec (U32 × U8 × U32)}
    (hcar : certcheck_mach.noncollect_frame_carry A { S with flags := ssa_sym.sym.NONE }
      mach_verify.segprod.B_BIFCMP (alloc.vec.Vec.deref args) = ok carry) :
    ∀ E ρ φ, Coh Zn { Reads.ofState m'.m with mem := (Reads.ofState m.m).mem } A S E ρ φ →
      WalkEnv entryCsr spE ctxE Y E → ∀ e ∈ carry.val,
      (Reads.ofState m'.m).mem.read64 (ρ e.1.val) = (Reads.ofState m.m).mem.read64 (ρ e.1.val) := by
  obtain ⟨-, -, a3, ex, x, y, z, a1, a2, ar1, ar2, ar3, ws0, ar4, n, i4, ar5, q, ws1, args1, v,
    -, -, -, -, -, -, -, -, e, -, -, -, hq, h0, -, hargs, -, ho⟩ :=
    BeamcProofs.RouteB.E2.one_op_bifCmp hone
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
  obtain ⟨⟨-, -, rfl, -⟩, -⟩ := ho
  have h3 : (alloc.vec.Vec.deref args).val[3]? = some q := by
    rw [BeamcProofs.Ssa.deref_val, hargs]; rfl
  have sa : SpArg (Frame entryCsr spE ctxE) Zn (Reads.ofState m.m) (Reads.ofState m'.m) arch.spReg
      A S (alloc.vec.Vec.deref args) :=
    BeamcProofs.CertCheck.BifCmpSpArg.spArg_of_sp_node hq g wf h3 (by rw [← hreg]; exact hsp)
  intro E ρ φ hc hE
  exact kept_of_row (P := Frame entryCsr spE ctxE)
    (rowKeepsFrame_of_stack (BeamcProofs.Sim.MachEv.bifCmp_stack_kept hrow) hz hle al
      (fun E h => h.2.1) A S) sa hcar E ρ φ hc hE.1

open BeamcProofs.CertCheck.BifCmpEff in
/-- **BIFCMP-WALK at the producer's step, from the runtime's row**: `cohAtP_bifcmp_producer` with
`row` (`row_of_rowSat`) and `kept` (`kept_bifCmp`) discharged from the one `RowSat` of the call. In
their place: the zones' stack half (`hz`: `ZonesIn`), the stack register (`hreg`), and the frame
(`fits`; `ent`: `EnterInv`; `low`, `al`: the entry SP, `EntryInit` or the call that pushed it). -/
theorem cohAtP_bifcmp_producer_row {m m' : BeamcProofs.Sim.MachEv.State W}
    {tr : BeamcProofs.Spec.Trace}
    {thunkOf : Nat → Option BeamcProofs.Sim.MachEv.ThunkKind}
    {unpack : BitVec 64 → Option (Nat × Nat × Nat)}
    {exportOf : Nat → Nat → Nat → Option (BitVec 64)}
    {signals : BeamcProofs.Spec.Runtime W → W → BeamcProofs.Spec.EntityId →
      List (Bool × BeamcProofs.Spec.FullVal) → Option BeamcProofs.Spec.FullVal → W → Prop}
    {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {pin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    {entryCsr : Nat → BitVec 64} {spE ctxE : BitVec 64} {Y : Syms}
    -- the iteration
    (s : opt_verify.seg.Segment) (choices : Slice U32)
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (c : CohAtP (WalkEnv entryCsr spE ctxE Y) Zn (Reads.ofState m.m) hv cm ma vn pin lits (ar, st))
    (fa : Facts ar') (sia : InArena (ar', st'))
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena ar) (wArena ar'))
    (nobad : run' = false → ∀ k, ev' ≠ certcheck_mach.Ev.Bad k)
    -- the producer's step
    {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (U32 × U32)} {atoms : Slice String} {arP arP' : XA} {k : U32} {pos : Usize}
    {sp sp' : I64} {start : Usize} {on_path on' : alloc.vec.Vec U32} {first prev first1 prev1 : U32}
    {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    (hone : mach_verify.segprod.one_op p mf sigs atoms arP (.CallRt .BifCmp k) pos sp start on_path
      first prev sub = ok (.Ok (.Step (.Barrier mach_verify.segprod.B_BIFCMP imm args ro) stp.writes),
        p', arP', sp', on', first1, prev1, sub'))
    (g : Grows arP' ar)
    -- the runtime's comparison
    (hrow : BeamcProofs.Sim.MachEv.RowSat arch abi prog runtime signals
      ((BeamcProofs.Sim.MachEv.abiTable (W := W) arch thunkOf unpack exportOf).row (.rt .BifCmp))
      m tr m')
    -- the zones and the frame at the call
    (hz : ∀ a w, Zn.stack a w → stackZ m a w) (hreg : p.ri.sp.val = arch.spReg)
    (fits : prog.FrameFits arch)
    (ent : BeamcProofs.RouteB.E2.EnterInv (prog.frameSize m.func) m sp.val)
    (low : 2 ^ 31 ≤ spE.toNat) (al : spE.toNat % 8 = 0)
    {names : List String}
    (hY : Y.termCmpWord = BeamcProofs.RouteB.E2.TermCmp.viewCmp names runtime.termCmpWord)
    (hnm : BeamcProofs.RouteB.E2.TermCmp.AtomNames names prog)
    (vle : hv.Le (BeamcProofs.Sim.MachEv.heapView arch prog m))
    (hctx : m.m.regs p.ri.ctx.val = ctxE) (hsp : m.m.regs p.ri.sp.val = spE + sp.bv)
    (hret : p.ri.cret.val = arch.retReg)
    (hargs : ∀ i r, p.ri.args.val[i]? = some r → arch.arg m.m i = m.m.regs r.val)
    (h3 : ∀ r ex, p.ri.args.val[3]? = some r →
      mach_verify.segprod.const_before mf pos r = ok (some ex) →
      m.m.regs r.val = BitVec.ofNat 64 ex.val)
    -- the registers the walk may name
    {Q : Nat → Prop} (hin : BeamcProofs.CertCheck.RegsIn.SIn Q st)
    (hW : BeamcProofs.CertCheck.RegsIn.WritesIn Q (alloc.vec.Vec.deref stp.writes))
    (hL : BeamcProofs.CertCheck.RegsIn.LeavesIn Q ar')
    (keep : ∀ r, Q r → ¬ WritesReg (alloc.vec.Vec.deref stp.writes).val r →
      m'.m.regs r = m.m.regs r)
    -- the other rows
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes))
    (cmp : BeamcProofs.CertCheck.TermCmpSubst.CmpAt cm (Reads.ofState m.m) st)
    (memOpen : ma st'.epoch.val = some (Reads.ofState m'.m).mem)
    (siaW : ∀ a A0 S0 A S, certcheck_mach.resolve_all ar st (alloc.vec.Vec.deref args) = ok (a, A0, S0) →
      certcheck_mach.apply_writes A0 S0 (alloc.vec.Vec.deref stp.writes) = ok (true, A, S) →
      InArena (A, S)) :
    CohAtP (WalkEnv entryCsr spE ctxE Y) Zn (Reads.ofState m'.m) hv cm ma vn pin lits (ar', st') := by
  obtain ⟨w₁, row⟩ := row_of_rowSat hrow rfl
  obtain ⟨a, A0, S0, S1, hr, hw⟩ := bifcmp_inv h hstp hk nobad
  have g2 := applyWrites_grows (Reads.ofState m.m) hw
  have g1 : Grows ar A0 :=
    (BeamcProofs.CertCheck.RegsIn.ks_resolveAll (fun _ => True) (Reads.ofState m.m) hr).1
  have hle := hle_of_offset fits (by rw [← hreg]; exact hsp) ent low
  refine cohAtP_bifcmp_producer s choices stp h hstp hk c fa sia nnv nobad hone g row hY hnm vle hctx hsp
    hret hargs h3 hin hW hL keep swf cmp ?_ memOpen siaW
  intro a' A' S' A S carry hr' hw' hcar
  rw [hr] at hr'
  have e := Result.ok_injective hr'
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, rfl, rfl⟩ := e
  rw [hw] at hw'
  have e := Result.ok_injective hw'
  simp only [Prod.mk.injEq, true_and] at e
  obtain ⟨rfl, rfl⟩ := e
  exact kept_bifCmp hrow hz hle al hone hreg hsp
    (BeamcProofs.CertCheck.LiveWalk.grows_trans g
      (BeamcProofs.CertCheck.LiveWalk.grows_trans g1 g2)) fa.1 hcar

end BeamcProofs.CertCheck.FrameKeptBridge
