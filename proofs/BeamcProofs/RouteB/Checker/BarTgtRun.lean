import BeamcProofs.CertCheck.BarCsrSite
import BeamcProofs.CertCheck.BarTgtWalk
import BeamcProofs.CertCheck.MovedCrossOf
import BeamcProofs.CertCheck.NoFresh
import BeamcProofs.RouteB.Checker.CallHomes
import BeamcProofs.RouteB.Checker.FollowRun
import BeamcProofs.RouteB.Checker.GcBifRun
import BeamcProofs.RouteB.Checker.GcRun

/-!
# BAR-TGT on the run: what the walk after a call holds at the return (LV; x86-64)

`BarTgtWalk.barTgt_walk` asks of the machine (`BarMach`) the zones, the saved registers and one function that moves
every root's word. Here it is read off what a compiled callee gives its caller (`CallContract.CallBack`), and the rest
off the run:

* `direct_step`, `call_roots_row`: the call's barrier step is the producer's, its roots its StackMap row's;
* `barMach_call`: the machine's half at the return;
* `barHere_of_run`: every accepted run of the call's step is at the same call;
* `barTgt_core`: the target's half (`CallTgt`) at one accepted run of a call whose machine is back at `kr` (`BarStep`:
  what the call's barrier step is), with the prophecy of the returned word; `barTgt_back` at a call that hands its
  barrier back, `barTgt_run` at a compiled callee or the direct builtin thunk;
* `callTgt_run`: the same at a compiled callee's return;
* `resume_run`: `StepFacts.resume` (`WholeStep`), at every accepted run.

`SafeCalls`: a call that pushes a frame names a safepoint (`RunFrames.RunStatic.pushRoots`). `RetsOpen`: the call
prophecy `pw` is the walk's reads after a step; a run with its own prophecies has it (`retsOpen_self`).
-/

namespace BeamcProofs.RouteB.Checker.BarTgtRun

open Aeneas Aeneas.Std Result ControlFlow
open BeamcCore.CertCheck
open BeamcProofs.CertCheck.AddSound (Grows prefix_getElem?)
open BeamcProofs.CertCheck.BarNcKeepRun (InRoles)
open BeamcProofs.CertCheck.BarTgtWalk (BarMach barTgt_places barTgt_places_ty barTgt_places_mapGet barTgt_places_mapGet_empty MapGetFlag)
open BeamcProofs.CertCheck.CallMove (CallTgt restart stop_sstep)
open BeamcProofs.CertCheck.CallVals (funcOp_at call_run call_vals packed_ne)
open BeamcProofs.CertCheck.CsrSiteMach (SavedOk)
open BeamcProofs.CertCheck.CutChecked (RunAt)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.GcTgtWalk (step_tree_roots)
open BeamcProofs.CertCheck.OpenTgt (back_call event_next)
open BeamcProofs.CertCheck.RegsIn (SIn)
open BeamcProofs.CertCheck.RetWord (pwOf)
open BeamcProofs.CertCheck.SegprodGcInline (Framed RootOf gc_roots_refused gc_roots_row rootOf_reg_loc_in_row
  rootOf_slot_row)
open BeamcProofs.CertCheck.SegprodTrace
open BeamcProofs.CertCheck.Walk (Facts Grow facts_back')
open BeamcProofs.CertCheck.ZonesIn (ZonesIn zonesIn_collect)
open BeamcProofs.RouteB.Checker.AbsorbedOf (TableOf)
open BeamcProofs.RouteB.Checker.CallClause (BarHere CallHere)
open BeamcProofs.RouteB.Checker.CallHomes (bar_at bar_sp bar_up homesAt_up saved_fit)
open BeamcProofs.RouteB.Checker.CallResume (TgtRuns call_onlyR lastOf_back same_step seen_back)
open BeamcProofs.RouteB.Checker.Callee (homeCsr)
open BeamcProofs.RouteB.Checker.CutWhole
open BeamcProofs.RouteB.Checker.CutWholeRuns
open BeamcProofs.RouteB.Checker.EmptyInner (armRun_succ)
open BeamcProofs.RouteB.Checker.EmptyMoved (step_of_trace)
open BeamcProofs.RouteB.Checker.EmptySel (armRun_step)
open BeamcProofs.RouteB.Checker.EmptyWire (facts_at leaves_at)
open BeamcProofs.RouteB.Checker.FollowRun
open BeamcProofs.RouteB.Checker.GcBifRun (BifStat)
open BeamcProofs.RouteB.Checker.GcRun (EpochOpens)
open BeamcProofs.RouteB.Checker.HeapMovesRun (MoveStat)
open BeamcProofs.RouteB.Checker.MidState (movePc)
open BeamcProofs.RouteB.Checker.OpenTgtOf
open BeamcProofs.RouteB.Checker.RetSiteOf (CallOp hands_barrier)
open BeamcProofs.RouteB.Checker.RunProph
open BeamcProofs.RouteB.Checker.Walk (WState Iter iter_running)
open BeamcProofs.RouteB.Checker.WalkStateAt (iter_grow good_of_event)
open BeamcProofs.RouteB.Checker.WholeStep
open BeamcProofs.RouteB.E2.CsrSlots (slotsSpec)
open BeamcProofs.Sim.F0.CertBridge (MfIn rootAbs)
open BeamcProofs.Ssa (bind_eq_ok deref_val)
open BeamcProofs.SsaSym (Sigs TyIs)
open BeamcProofs.SsaSym.W (Reads)
open BeamcProofs.Top (Traj InLen)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim
open BeamcProofs.Sim.MachEv (Arch FLoc)

variable {World : Type}

abbrev Arena := BeamcCore.Opt.ssa_sym.sym.Arena

/-! ## The call's step -/

/-- **A direct call's barrier step is the one the producer's call handed back**: its writes are `call_clobbers`', its
roots `call_roots`', none `Reg NONE`. -/
theorem direct_step {W : SegCalls} {ci : Usize} {s : opt_verify.seg.Segment} {j : Nat} {cl : Call W.mf W.sigs W.atoms}
    {func n : U32} (I : Inv W.mf W.sigs W.atoms W.p0 s.steps.val W.arF (W.C ci)) (ne : NoErr (W.C ci))
    (hc : W.C ci j = some cl) (hop : cl.op = .CallFunc func n) (direct : func.val < 4294967040) {a : SymStep}
    (ha : s.steps.val[j]? = some a) {arC : Arena} (chk : opt_verify.seg.check_segment arC s = ok true) :
    ∃ (imm : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (roots : alloc.vec.Vec opt_verify.seg.Loc)
      (rets : alloc.vec.Vec U32) (ar1 ar2 : Arena),
      a.kind = .Barrier mach_verify.segprod.B_CALL_DIRECT imm xs roots ∧
      mach_verify.segprod.call_clobbers cl.pB ar1 (alloc.vec.Vec.deref rets) = ok (a.writes, ar2) ∧
      mach_verify.segprod.call_roots cl.pB W.mf ar2 cl.pos cl.sp = ok (roots, cl.arA) ∧
      BeamcProofs.CertCheck.AddSound.Grows cl.arA W.arF ∧
      opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val := by
  obtain ⟨hp, op0, imm0, xs, roots, ws, hr⟩ := hands_barrier hc ne (.inr ⟨func, n, hop, packed_ne direct⟩)
  have e := cl.eq
  rw [hop, hr] at e
  obtain ⟨-, -, np, nr, -, args0, ar1, -, rets, hrets, ws0, ar2, roots0, imm1, hcc, hcr, -, ho⟩ :=
    BeamcProofs.RouteB.E2.one_op_callFunc direct e
  simp only [mach_verify.segprod.Op.Step.injEq, opt_verify.seg.StepKind.Barrier.injEq] at ho
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := ho
  obtain ⟨c1, hc1, o, -⟩ := I.get _ a ha
  rw [hc] at hc1
  cases hc1
  cases o with
  | inCall lo hb _ _ =>
    have := (List.getElem?_eq_some_iff.mp hb).1
    rw [hp] at this
    exact absurd lo (by omega)
  | stepped hr' _ same pre =>
    rw [hr] at hr'
    cases hr'
    have hk : a.kind = .Barrier mach_verify.segprod.B_CALL_DIRECT imm0 xs roots := by
      have h := same.1
      generalize a.kind = k at h ⊢
      cases k <;> simp_all [skel, fresh]
    have h := BeamcProofs.CertCheck.SegprodGcInline.roots_ok_noNone
      (step_tree_roots (BeamcProofs.CertCheck.SegCheckSound.check_segment_steps chk _ a ha).2 hk)
    rw [deref_val] at h
    have hw : ws = a.writes := same.2.1
    exact ⟨imm0, xs, roots, rets, ar1, ar2, hk, by rw [← hw]; exact hcc, hcr, pre, h⟩

/-- **A call that names the safepoint `n`** and pushes no frame of its own window. -/
def SafeCall (op : beamc_core.mach.MachOp) (n : U32) : Prop :=
  (∃ f, op = .CallFunc f n) ∨ ∃ sym, op = .CallRt sym n

/-- The safepoint of such a call. -/
theorem call_safepoint_of {mf : BeamcCore.Mach.mach.PhysMachFunction} {pos : Usize} {op : beamc_core.mach.MachOp}
    {n : U32} (hop : mf.ops.val[pos.val]? = some op) (sc : SafeCall op n) :
    mach_verify.segprod.call_safepoint mf pos = ok n := by
  have lt := (List.getElem?_eq_some_iff.mp hop).1
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice beamc_core.mach.MachOp) mf.ops pos =
      ok op := by
    rw [alloc.vec.Vec.index_slice_index]
    unfold alloc.vec.Vec.index_usize
    have e : mf.ops[pos.val]? = mf.ops.val[pos.val]? := rfl
    rw [e, hop]
  unfold mach_verify.segprod.call_safepoint
  simp only [hidx, bind_ok]
  split
  · rename_i h
    exfalso
    have h2 : (alloc.vec.Vec.len mf.ops).val ≤ pos.val := h
    have h3 : (alloc.vec.Vec.len mf.ops).val = mf.ops.val.length := by simp
    omega
  · rcases sc with ⟨f, rfl⟩ | ⟨sym, rfl⟩ <;> rfl

/-- **The roots of a call with a safepoint are those of its StackMap row** (x86-64). -/
theorem call_roots_row {P : MachEv.Prog} {g : Nat} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    (hin : MfIn Arch.x86.csrs P g mf) {pos : Usize} {op : beamc_core.mach.MachOp} {n : U32}
    (hop : mf.ops.val[pos.val]? = some op) (sc : SafeCall op n) (hn : n ≠ opt_verify.seg.NONE)
    {p : mach_verify.segprod.Prod}
    {ar ar' : Arena} {sp : I64} {roots : alloc.vec.Vec opt_verify.seg.Loc}
    (h : mach_verify.segprod.call_roots p mf ar pos sp = ok (roots, ar'))
    (noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ roots.val) :
    ∃ rs, (P.stackRoots g (pos.val + 1)).getD [] = rs.filterMap (rootAbs Arch.x86.csrs) ∧
      (∀ l ∈ roots.val, RootOf sp rs ar' l) ∧
      (∀ ad w, opt_verify.seg.Loc.Mem ad w ∈ roots.val → w = 8#u8) ∧
      ∀ r : U32, FLoc.reg r.val ∈ (P.stackRoots g (pos.val + 1)).getD [] → opt_verify.seg.Loc.Reg r ∈ roots.val := by
  have hsp := call_safepoint_of hop sc
  have h0 := h
  unfold mach_verify.segprod.call_roots at h
  rw [hsp, bind_ok, if_neg hn] at h
  have refused : roots.val = [.Reg opt_verify.seg.NONE] → False := fun e =>
    noNone (by rw [e]; exact List.mem_singleton_self _)
  have hf : Framed mf n sp := by
    by_contra hf
    exact refused (gc_roots_refused h (.inl hf)).1
  have hl : n.val < mf.safepoints.val.length := by
    by_contra hl
    exact refused (gc_roots_refused h (.inr ⟨hn, by omega⟩)).1
  have row : P.stackRoots g (pos.val + 1) =
      some ((mf.safepoints.val[n.val]).roots.val.filterMap (rootAbs Arch.x86.csrs)) := by
    rcases sc with ⟨f, rfl⟩ | ⟨sym, rfl⟩
    · exact BeamcProofs.CertCheck.BarCsrSite.stackRoots_callFunc hin hop hn hl
    · exact BeamcProofs.CertCheck.SegprodGcInline.stackRoots_callRt hin hop hn hl
  exact ⟨(mf.safepoints.val[n.val]).roots.val, congrArg (fun o => o.getD []) row, (gc_roots_row h hn hl hf).2,
    BeamcProofs.CertCheck.SegprodSound.gc_roots_slots8 h,
    BeamcProofs.CertCheck.BarCsrSite.ownRoots_barrier hsp hn hl row h0 hf⟩

/-! ## The machine at the return -/

/-- **`BarMach` at the return of a call** (`cb`): `q` the call's op, `d` its stack offset, `rs` the roots of its
StackMap row. `σv` is the machine the call came back to, as the walk reads it: `σt'`, or at a packed resolver `σt'`
with the builtin's result in the return register and the pc after the call. -/
theorem barMach_call {X : CutCtx World} {eC : Nat → BitVec 64} {pin : EntryPin} {ma : BeamcProofs.SsaSym.W.Openings}
    {npin : Nat → Option (BitVec 64)} {y : WState} {psT : certcheck_mach.path_check.P}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {σt σt' σv : MachEv.State World} {row : MachEv.AbiRow} {q : Nat} {d : I64}
    {arA ar : Arena} {st st2 : certcheck_mach.MState} {stp : opt_verify.seg.SymStep}
    {ro : alloc.vec.Vec opt_verify.seg.Loc} {rs : List beamc_core.abi.StackMapRoot} (x86 : X.arch = Arch.x86)
    (cb : CallContract.CallBack X.arch X.mabi X.prog row (movePc σt q) σv)
    (mv : CallContract.RootsMove X.arch X.mabi X.prog row (movePc σt q) σv)
    (hvw : MachEv.heapView X.arch X.prog σt' = MachEv.heapView X.arch X.prog σv)
    (hca : σt'.proc.ctxAddr = σv.proc.ctxAddr)
    (sep0 : MachEv.Separated X.arch X.mabi σt)
    (sep : MachEv.Separated X.arch X.mabi σt') (osep : MachEv.OffSeparated X.mabi X.prog σt')
    (top : σt'.stackTop = σt.stackTop) (lo : σt'.stackLo = σt.stackLo) (zi : ZonesIn X.mabi σt Zn)
    (spa : σt.m.regs Arch.x86.spReg = pin.sp + d.bv)
    (slots : X.abi.csr_slots.val.map (fun p => (p.1.val, p.2.val)) =
      slotsSpec Arch.x86.csrs (X.prog.savedCsrMask σt.func))
    (fit : 8 * (X.prog.saved Arch.x86 σt.func).length ≤ X.prog.frameSize σt.func)
    (up : X.prog.saved Arch.x86 σt.func ≠ [] →
      σt.entered = true ∧ pin.sp = σt.m.regs Arch.x86.spReg + BitVec.ofNat 64 (X.prog.frameSize σt.func))
    (rowR : (X.prog.stackRoots σt.func (q + 1)).getD [] = rs.filterMap (rootAbs Arch.x86.csrs))
    (hroot : ∀ l ∈ ro.val, RootOf d rs arA l) (noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val)
    (own : ∀ r : U32, FLoc.reg r.val ∈ (X.prog.stackRoots σt.func (q + 1)).getD [] →
      opt_verify.seg.Loc.Reg r ∈ ro.val)
    (preA : arA.nodes.val <+: ar.nodes.val) (noA : arA.overflow = false)
    (low : σt.stackLo.toNat ≤ (σt.m.regs Arch.x86.spReg).toNat)
    (slotOk : ∀ (x0 : beamc_core.abi.StackMapRoot), x0 ∈ rs → x0.loc_kind = .StackSlot →
      0 ≤ x0.reg_or_slot.val →
      (σt.m.regs Arch.x86.spReg).toNat + x0.reg_or_slot.val.toNat + 8 ≤ σt.stackTop.toNat)
    (savedOk : ∀ (ws : alloc.vec.Vec opt_verify.seg.Write) (sv : alloc.vec.Vec opt_verify.seg.Loc),
      certcheck_mach.unwritten_regs st (alloc.vec.Vec.deref ws) = ok sv →
      (∀ w ∈ stp.writes.val, ∃ w' ∈ ws.val, w'.loc = w.loc) →
      ∀ r : U32, certcheck_mach.loc_in (alloc.vec.Vec.deref sv) (.Reg r) = ok true → SavedOk Arch.x86 r.val) :
    ∃ Zn', BarMach X σt σt' (Reads.ofState σt.m) (Reads.ofState σv.m) (homeCsr X.arch X.prog σv)
      (CutEnvV X eC pin ma Zn npin y psT) (alloc.vec.Vec.deref ro) stp ar st st2 Zn Zn' := by
  obtain ⟨z1, z2, z3⟩ := zonesIn_collect (top' := (σt'.m.regs X.arch.heapReg).toNat) zi sep osep sep.2.2.2.1
    sep.1 lo top
    (hca.trans cb.ctxAddr)
  have cb' : CallContract.CallBack Arch.x86 X.mabi X.prog row (movePc σt q) σv := by
    rw [← x86]
    exact cb
  have mv' : CallContract.RootsMove Arch.x86 X.mabi X.prog row (movePc σt q) σv := by
    rw [← x86]
    exact mv
  refine ⟨_, z1, z2, z3,
    BeamcProofs.CertCheck.HeapZoneOf.zone_heapView sep osep sep.2.2.2.1 sep.1 (Nat.le_refl _), ?_, ?_, ?_, ?_, ?_⟩
  · intro ws sv arB stB hun hw pre fa tab held
    have hm := homesAt_up (X := X) (eC := eC) (pin := pin) (ma := ma) (Zn := Zn) (npin := npin) (y := y) (psT := psT)
      (s := movePc σt q) (P := X.prog) fa tab slots fit up
    rw [x86]
    exact BeamcProofs.CertCheck.BarCsrSite.barSite_regs (s := movePc σt q) cb' mv'.csrs (fun h => (up h).1)
      (savedOk ws sv hun hw) (fun r h => by rw [deref_val]; exact own r h) hm held
  · obtain ⟨gf, g0, gm⟩ := mv'.move
    have rep := mv'.repr
    rw [hvw, x86]
    refine ⟨gf, g0, fun r hr => ?_, fun arB stB E ρ φ pre fa coh hP ad w hm => ?_⟩
    · have hl := rootOf_reg_loc_in_row (abi := X.mabi) (P := X.prog) (s := { movePc σt q with frames := [] })
        (liveX := 0) (written := fun _ => true) rowR
        (roots := alloc.vec.Vec.deref ro) (by rw [deref_val]; exact hroot) (by rw [deref_val]; exact noNone) r hr
      have hl := CallContract.machRoots_own (s := movePc σt q) ▸ hl
      exact ⟨gm _ hl, rep _ hl⟩
    · have hm' : opt_verify.seg.Loc.Mem ad w ∈ ro.val := by rwa [deref_val] at hm
      have e : E.spEntry = pin.sp := hP.1.1.2.1
      have hl := rootOf_slot_row (abi := X.mabi) (P := X.prog) (s := { movePc σt q with frames := [] })
        (liveX := 0) (written := fun _ => true) rowR (hroot _ hm') (T := arB) fa.1
        (preA.trans pre) noA fa.2.2.2.1 coh.pv (Reads.ofState σt.m) (by rw [e]; exact spa)
      have hl := CallContract.machRoots_own (s := movePc σt q) ▸ hl
      exact ⟨gm _ hl, rep _ hl⟩
  · intro arB stB E ρ φ g res _ _ coh _ b k w hw hw8 hk hb _
    have hcr : certcheck_mach.cursor_region_of stB b k w = ok certcheck_mach.RG_CURSOR := by
      unfold certcheck_mach.cursor_region_of
      rw [if_pos hw8]
      have hc : certcheck_mach.contains (alloc.vec.Vec.deref stB.ctx_slots) b = ok true :=
        BeamcProofs.CertCheck.BarNcState.contains_of_mem (by simpa [BeamcProofs.Ssa.deref_val] using hb)
      simp [hc, hk]
    have hzc := (coh.region.cursor b k w hw hcr).2
    obtain ⟨-, h1, h2, ht⟩ := zi.cursor _ _ hzc
    have hf := sep0.2.2.2.2.2 _ h1 (by omega)
    have htr := ht _ (Nat.le_refl _) (by omega)
    rw [hf] at htr
    cases htr
  · intro ar2' st1' E ρ φ coh b k w hw hcr _ _
    have hzc := (coh.region.cursor b k w hw hcr).2
    obtain ⟨-, h1, h2, ht⟩ := z1.cursor _ _ hzc
    have hf := sep.2.2.2.2.2 _ h1 (by omega)
    have htr := ht _ (Nat.le_refl _) (by omega)
    rw [hf] at htr
    cases htr
  · intro arB stB E ρ φ pre fa coh hP ad hm
    have hm' : opt_verify.seg.Loc.Mem ad 8#u8 ∈ ro.val := by rwa [deref_val] at hm
    obtain ⟨-, x0, hx0, hk0, h0x, off0, ar0', ar0'', hadd0, hsn0, g0⟩ := hroot _ hm'
    have pinSp : σt.m.regs Arch.x86.spReg = E.spEntry + d.bv := by
      have e : E.spEntry = pin.sp := hP.1.1.2.1
      rw [e]; exact spa
    have hspv := BeamcProofs.CertCheck.SegprodGcStubMach.spnode_evalC
      (sp := d) (xo := x0.reg_or_slot) h0x hadd0 hsn0 g0
      fa.1 (preA.trans pre) noA fa.2.2.2.1 coh.pv (Reads.ofState σt.m)
    have hval : BeamcProofs.CertCheck.EvalStable.evalC (BeamcProofs.RouteB.Checker.MachInv.wArena arB) E ρ (Reads.ofState σt.m) ad.val =
        σt.m.regs Arch.x86.spReg + BitVec.ofNat 64 x0.reg_or_slot.val.toNat := by
      rw [hspv, pinSp, BitVec.add_assoc]
    have hlt_top := slotOk x0 hx0 hk0 h0x
    have htop_lt : σt.stackTop.toNat < 2 ^ 64 := BitVec.isLt _
    have htoNat : (BeamcProofs.CertCheck.EvalStable.evalC (BeamcProofs.RouteB.Checker.MachInv.wArena arB) E ρ (Reads.ofState σt.m) ad.val).toNat =
        (σt.m.regs Arch.x86.spReg).toNat + x0.reg_or_slot.val.toNat := by
      rw [hval, BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by rw [zi.stack]; exact ⟨by decide, by omega, by omega⟩⟩

/-- **The stack's bounds are the run's.** -/
theorem stack_between {P : WProg World} {mabi : MachEv.Abi} {R : WRun P mabi} {m : Nat} :
    ∀ {n : Nat}, m ≤ n → InLen R.T.len n →
      (R.T.st n).stackTop = (R.T.st m).stackTop ∧ (R.T.st n).stackLo = (R.T.st m).stackLo := by
  intro n
  induction n with
  | zero =>
    intro h _
    obtain rfl : m = 0 := by omega
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro h hin
    by_cases e : m = n + 1
    · subst e
      exact ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := ih (by omega) (hin.le (by omega))
      have s : MachEvStep P.arch mabi P.prog P.tbl P.runtime (R.T.st n) (R.T.ev n) (R.T.st (n + 1)) :=
        R.T.step n hin
      obtain ⟨t, l⟩ := Callee.stack_step s
      exact ⟨t.trans h1, l.trans h2⟩

/-! ## The walk at the call -/

/-- The step a barrier's event names is the walk's. -/
theorem barrier_at {s : opt_verify.seg.Segment} {choices : Slice U32} {y : WState} {ar : Arena}
    {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {step op imm args}
    (hi : Iter s choices y (ar, st, cur, .Barrier step op imm args, false)) :
    step = y.2.2.1.step ∧ ∃ a, s.steps.val[y.2.2.1.step.val]? = some a := by
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ar0, st0, cur0, ev0, run⟩ := y
  simp only at hr
  subst hr
  unfold Iter at hi
  obtain ⟨e, -, a, ha, -⟩ := BeamcProofs.CertCheck.CutEndLabel.body_barrier hi rfl
  exact ⟨e, a, ha⟩

/-- **After a barrier the walk of an accepted run restarts at a step of the segment** (`PlainStay.gc_lt`'s twin). -/
theorem bar_lt {X : CutCtx World} {c : Nat} {π' : Nat → Nat} {i : Nat} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {tr : List (Nat × Nat)} (hr : RunAt X c π' i pi ci ar0 w0 tr) (hs : ci.val < X.segs.val.length) {y : WState}
    {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (hT : TgtAt X pi ci ar0 w0 i y psT lits)
    (hy : y.2.2.2.2 = true) {a : opt_verify.seg.SymStep}
    (ha : X.segs.val[ci.val].steps.val[y.2.2.1.step.val]? = some a) {b imm args roots}
    (hk : a.kind = .Barrier b imm args roots)
    (cap : X.segs.val[ci.val].steps.val.length ≤ opt_verify.seg.NONE.val) :
    a.next.val < X.segs.val[ci.val].steps.val.length := by
  obtain ⟨-, -, ht, hlt, -⟩ := hr
  rcases step_of_trace hT ht hy with ⟨ch, h⟩ | h
  swap
  · have := (List.getElem?_eq_some_iff.mp ha).1
    omega
  obtain ⟨hpc', hs', r⟩ := ht
  obtain ⟨⟨n', ch'⟩, h'⟩ : ∃ q, tr[i + 1]? = some q := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨a1, ha1, h1⟩ := armRun_succ r h h'
  rw [ha] at ha1
  cases ha1
  rcases h1 with ⟨-, -, rfl⟩ | ⟨_, _, _, hk', -⟩
  · obtain ⟨a', ha'⟩ := armRun_step r h'
    exact (List.getElem?_eq_some_iff.mp ha').1
  · cases hk'.symm.trans hk

section Here
variable {P : WProg World} {g c k0 i : Nat} {π : Nat → Nat} {p : CPath}
  {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {σt : MachEv.State World}

/-- **Every accepted run of the call's step is at the same call.** -/
theorem barHere_of_run (R0 : Reads) (gcG : GcGrows) (T : TableOf P g) {pi1 ci1 : Usize} {ar1 : Arena} {w1 : U64}
    {t1 : List (Nat × Nat)} {y1 : WState} {psT1 ps1 : certcheck_mach.path_check.P} {lits1 : certcheck_word.Lits}
    {arE arE2 : Arena} {stE stE2 : certcheck_mach.MState} {curE curE2 : certcheck_mach.Cursor} {step1 op1 : U32}
    {imm1 : alloc.vec.Vec U64} {args1 : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (H : BarHere P g c k0 π i p eC pin σs σt pi1 ci1 ar1 w1 t1 y1 psT1 ps1 lits1 arE arE2 stE stE2 curE curE2 step1 op1
      imm1 args1 cl)
    {pi ci : Usize} {ar0 : Arena} {w0 : U64} {tr : List (Nat × Nat)}
    (hr : RunAt (P.X g) c (push π i (p.choice i)) i pi ci ar0 w0 tr)
    (hpc : pi.val < (P.X g).cert.cut.paths.val.length) (hs : ci.val < (P.X g).segs.val.length) {y : WState}
    {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} {ar ar2 : Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64}
    {args : alloc.vec.Vec U32} (ht : TgtAt (P.X g) pi ci ar0 w0 i y psT lits)
    (hb : InvBody (P.X g) eC pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs σt pi ci ar0 w0 y psT)
    (hi : Iter (P.X g).segs.val[ci.val] (alloc.vec.Vec.deref (P.X g).cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar (P.X g).segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) :
    BarHere P g c k0 π i p eC pin σs σt pi ci ar0 w0 tr y psT ps' lits ar ar2 st st2 cur cur2 step op imm args
      cl := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have I := T.inv ci hs
  obtain ⟨ch, hn⟩ := (step_of_trace ht hr.2.2.1 hy).resolve_right (by
    obtain ⟨_, _, _, _, _, _, _, _, _, -, _, c1, _, -, -, hc1, -⟩ := id hb
    have := I.lt hc1
    have := I.cap
    omega)
  obtain ⟨ch0, hn0⟩ := H.here
  obtain ⟨e1, e2⟩ := same_step hr H.run hn hn0
  have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) hte
  have nn := BeamcProofs.CertCheck.NoNewValue.event_noNew R0 hr.2.1 hr.2.2.1 hr.2.2.2.1 ht hpc hs hi hte
  exact ⟨hr, ⟨hr.1, hr.2.1, hr.2.2.1, by have := hr.2.2.2.1; omega,
      fun j hj => (hr.2.2.2.2 j (by omega)).trans (by unfold push; rw [if_neg (by omega)])⟩,
    hpc, hs, ht, hb, hi, hte, facts_back' (a := (ar, st)) (b := (ar2, st2)) gEv fa2, nn.1, fa2, nn.2, ⟨ch, hn⟩,
    by rw [e1, e2]; exact H.call⟩

end Here

/-! ## The prophecy of the returned word -/

/-- **The call prophecy `pw` is right after a step of a traversal**: it is `pwOf` at the walk's reads, which are the
machine's there. -/
def RetsOpen {P : WProg World} {mabi : MachEv.Abi} (R : WRun P mabi) : Prop :=
  ∀ {g k0 i : Nat} {k' : Nat × Nat}, R.ATrav k0 (i + 1) k' → ∀ {pi ci : Usize} {ar0 : Arena} {w0 : U64},
    Accepted (P.X g) pi ci ar0 w0 → ∀ {y' : WState} {ps' : certcheck_mach.path_check.P} {l' : certcheck_word.Lits},
    TgtAt (P.X g) pi ci ar0 w0 (i + 1) y' ps' l' → y'.2.2.2.2 = true →
    ∃ RR H, P.pw g k0 pi = pwOf (P.X g) RR H ci pi ∧
      H (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st k'.1) ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k'.1) y').m

/-- **A run with its own prophecies has it** (`RunProph.pw_run`). -/
theorem retsOpen_self {P : WProg World} {mabi : MachEv.Abi} {s0 : MachEv.State World} (τ : Traj (edgeW P mabi) s0) :
    RetsOpen (selfRun τ) := by
  intro g k0 i k' h pi ci ar0 w0 hA y' ps' l' ht1 r'
  exact pw_run (R := baseRun τ) (g := g) (oneCut_of rfl) (atrav_withProph (R := baseRun τ) h) hA ht1 r'

/-! ## On the run -/

/-- **A call that pushes a frame names a safepoint.** -/
def SafeCalls (P : WProg World) (g : Nat) : Prop :=
  ∀ (k : Nat) (f n : U32), P.prog.opAt g k = some (.CallFunc f n) → P.tbl.thunkOf f.val = none →
    n ≠ opt_verify.seg.NONE

section Run
variable {P : WProg World} {mabi : MachEv.Abi} {row : MachEv.AbiRow} {sigs : Sigs} {R : WRun P mabi}

/-- **What a paired `CallFunc`'s barrier step is**, whatever it calls: the producer's `call_clobbers` and `call_roots`
at the call `cl` (`q`: its state there, a packed resolver's names its target), its row one that collects (`col`), a value for the return register alone, no
`Reg NONE` root. -/
structure BarStep (P : WProg World) (g : Nat) (ci : Usize) (j : Nat)
    (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (a : SymStep) (op : U32) (imm : alloc.vec.Vec U64)
    (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc) : Prop where
  kind : a.kind = .Barrier op imm xs ro
  col : certcheck_mach.barrier_collects op = ok true
  noBsm : op ≠ certcheck_mach.path_check.B_PRIM ∨ imm.val[0]? ≠ some (UScalar.cast .U64 ssa.PRIM_BS_START_MATCH)
  clob : ∃ (q : mach_verify.segprod.Prod) (rets : Slice U32) (ar1 ar2 ar3 : Arena), q.ri = cl.pB.ri ∧
    mach_verify.segprod.call_clobbers q ar1 rets = ok (a.writes, ar2) ∧
    mach_verify.segprod.call_roots q (P.W g).mf ar2 cl.pos cl.sp = ok (ro, ar3) ∧
    BeamcProofs.CertCheck.AddSound.Grows ar3 (P.W g).arF
  noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val
  onlyRets : ∃ cret : U32, cret.val = P.arch.retReg ∧
    BeamcProofs.CertCheck.BarRetReg.OnlyRets [cret] a.writes.val

/-- **A paired call's barrier step, wherever its results go**: the clobbers' writes are among its writes (a primitive's
has the results' `ctx` words after them), its roots `call_roots`', none `Reg NONE`, its row one that collects. -/
structure BarAnswer (P : WProg World) (g : Nat) (cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms) (a : SymStep) (op : U32)
    (imm : alloc.vec.Vec U64) (xs : alloc.vec.Vec U32) (ro : alloc.vec.Vec opt_verify.seg.Loc) : Prop where
  kind : a.kind = .Barrier op imm xs ro
  col : certcheck_mach.barrier_collects op = ok true
  noBsm : op ≠ certcheck_mach.path_check.B_PRIM ∨ imm.val[0]? ≠ some (UScalar.cast .U64 ssa.PRIM_BS_START_MATCH)
  clob : ∃ (q : mach_verify.segprod.Prod) (rets : Slice U32) (ws0 : alloc.vec.Vec opt_verify.seg.Write)
      (ar1 ar2 : Arena), q.ri = cl.pB.ri ∧ mach_verify.segprod.call_clobbers q ar1 rets = ok (ws0, ar2) ∧
    ∀ w ∈ ws0.val, w ∈ a.writes.val
  roots : ∃ (q : mach_verify.segprod.Prod) (ar1 ar2 : Arena),
    mach_verify.segprod.call_roots q (P.W g).mf ar1 cl.pos cl.sp = ok (ro, ar2) ∧
    BeamcProofs.CertCheck.AddSound.Grows ar2 (P.W g).arF
  noNone : opt_verify.seg.Loc.Reg opt_verify.seg.NONE ∉ ro.val

theorem BarStep.answer {P : WProg World} {g : Nat} {ci : Usize} {j : Nat}
    {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {a : SymStep} {op : U32} {imm : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc} (h : BarStep P g ci j cl a op imm xs ro) :
    BarAnswer P g cl a op imm xs ro := by
  obtain ⟨hk, col, noBsm, ⟨q, rets, ar1, ar2, ar3, qri, hcc, hcr, gr⟩, nn, -⟩ := h
  exact ⟨hk, col, noBsm, ⟨q, rets, a.writes, ar1, ar2, qri, hcc, fun _ h => h⟩, ⟨q, ar2, ar3, hcr, gr⟩, nn⟩

/-- Stack bounds at a call site (`low` and `slotOk` for `barMach_call`). -/
def BarStackOk (P : WProg World) (g q : Nat) (s : MachEv.State World) : Prop :=
  s.stackLo.toNat ≤ (s.m.regs Arch.x86.spReg).toNat ∧
  ∀ off, MachEv.FLoc.slot off ∈ (P.prog.stackRoots g (q + 1)).getD [] →
    (s.m.regs Arch.x86.spReg).toNat + off + 8 ≤ s.stackTop.toNat

/-- `BarStackOk` from `RunHere` at the call's op. -/
theorem barStackOk_of_here (S : ProgStat P mabi row sigs) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : BeamcProofs.RouteB.Checker.RunGuard.CodeStatic P.prog P.tbl dep fl)
    {g : Nat} {s : MachEv.State World} {q : Nat}
    (here : BeamcProofs.RouteB.Checker.StoreRun.RunHere P dep (movePc s q)) (hf : s.func = g)
    (hdep : P.prog.frameSize g ≠ 0 → dep g q = true) :
    BarStackOk P g q s := by
  have hfm : (movePc s q).func = g := hf
  have hfl := here.probe.floor
  have hen := here.probe.entry
  have ht := here.frames.chain.top
  unfold BeamcProofs.RouteB.Checker.RunFrames.entrySlot at hen ht
  rw [hfm] at hen ht
  have hfit := cs.probe.fits g
  refine ⟨?_, ?_⟩
  · change (movePc s q).stackLo.toNat ≤ ((movePc s q).m.regs Arch.x86.spReg).toNat
    by_cases hd : dep g q = true
    · rw [show (movePc s q).m.pc = q from rfl, ite_eq_left hd] at hen
      omega
    · rw [show (movePc s q).m.pc = q from rfl, ite_eq_right hd, Nat.add_zero] at hen
      omega
  · intro off hoff
    cases hr : P.prog.stackRoots g (q + 1) with
    | none => simp [hr] at hoff
    | some l =>
      rw [hr] at hoff
      have hle := S.ret.fc.slots g (q + 1) l hr _ hoff _ rfl
      by_cases hfz : P.prog.frameSize g = 0
      · omega
      · rw [show (movePc s q).m.pc = q from rfl, ite_eq_left (hdep hfz)] at ht
        change (s.m.regs Arch.x86.spReg).toNat + P.prog.frameSize g + 8 ≤ s.stackTop.toNat at ht
        omega

/-- `BarStackOk` at a `CallRt` op (from `RunStatic.callRt`). -/
theorem barStackOk_rt (S : ProgStat P mabi row sigs) {dep : Nat → Nat → Bool}
    {fl : Nat → Nat → beamc_core.mach.Cond → Bool} (cs : BeamcProofs.RouteB.Checker.RunGuard.CodeStatic P.prog P.tbl dep fl)
    {g : Nat} {s : MachEv.State World} {q : Nat} {sym : beamc_core.mach.RtSym} {n : U32}
    (here : BeamcProofs.RouteB.Checker.StoreRun.RunHere P dep (movePc s q)) (hf : s.func = g)
    (hop : P.prog.opAt g q = some (.CallRt sym n)) :
    BarStackOk P g q s :=
  barStackOk_of_here S cs here hf (cs.run.callRt g q sym n hop)

/-- **The target's half at the return of a call** (`CallTgt`: BAR-TGT), at one accepted run of the call's step, with the
prophecy of the returned word: of a compiled function (`callTgt_run`), of the direct builtin thunk (`RtOutRun`), of the
packed resolver (`RtOutResolver`) or of a runtime entry (`RtOutMakeFun`, `RtOutExc`). `pc`: the walk's position there;
`σv`: the machine as the walk reads it, back from the call (`cb`); `Ret`: the places the results come back in; `retW`: the
word there is a term's, or `THE_NON_VALUE` where the path names the results (a builtin's call that raised); `one`: a register
holds the result of a call with one; `resTy`: the barrier's paired results are terms. -/
private theorem tgtAt_event_bar {World : Type} (R0 : Reads) {X : CutCtx World} {pi ci : Usize}
    {ar0 : Arena} {w0 : U64} {i : Nat} {y : WState} {psT ps' : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} {ar ar2 : Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}
    {hpc : pi.val < X.cert.cut.paths.val.length} {hs : ci.val < X.segs.val.length}
    (hA : Accepted X pi ci ar0 w0) (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter (X.segs.val[ci.val]'hs)
      (alloc.vec.Vec.deref (X.cert.cut.paths.val[pi.val]'hpc).g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar (X.segs.val[ci.val]'hs) st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) :
    TgtAt X pi ci ar0 w0 (i + 1) (restart ar2 st2 cur2) ps' lits := by
  obtain ⟨_, _, hpA, -, -, -, -⟩ := hA
  obtain ⟨_, _, arS0, psS0, wS0, -, -, -, -, hsS, -, -, -, -⟩ :=
    BeamcProofs.CertCheck.CutWalk.src_walk_of_path hpA
  obtain ⟨hpc, hpx, hsg, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, sp0, ar4s, st2s, ps0, al, smf0, q0,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, w⟩ := ht
  obtain ⟨hpc', hpx', hsg', w1', ar3', st', stM', env', rd', lits', ar4', br', bf', tr', sp', ar4s', st2s', ps0',
    ar5, st3, ps, cur, tend, mem, ar6, st4, heap, st5, heap0, st0', st6, room, al',
    hsr', hal', hpr', htr', hsm', hbf', hsp', hasp', ⟨smf', hsmf', hloop⟩, -, -, -, -, -, -⟩ := hsS
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.startRun_det hsr' h1
  obtain rfl := BeamcProofs.CertCheck.CutWalk.AliveRun.det h2 hal'
  rw [h3] at hpr'; simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'; obtain ⟨rfl, rfl⟩ := hpr'
  rw [h4] at htr'; obtain rfl := Result.ok_injective htr'
  rw [h5] at hsm'; obtain rfl := Result.ok_injective hsm'
  rw [h6] at hbf'; obtain rfl := Result.ok_injective hbf'
  rw [h7] at hsp'; obtain rfl := Result.ok_injective hsp'
  rw [h8] at hasp'; have eap := Result.ok_injective hasp'; simp only [Prod.mk.injEq] at eap; obtain ⟨rfl, rfl, rfl⟩ := eap
  rw [h9] at hsmf'; obtain rfl := Result.ok_injective hsmf'
  obtain ⟨n2, stpE, eE, qE, -, hw2⟩ := BeamcProofs.CertCheck.CutWalk.path_loop1_walk hloop
  have r1 := BeamcProofs.CertCheck.WalkRecord.rtg_of_walkRun w
  have r2 := BeamcProofs.CertCheck.WalkRecord.rtg_of_walkRun hw2
  have hrun := BeamcProofs.CertCheck.WalkRecord.rtg_rest r1 r2 BeamcProofs.CertCheck.WalkRecord.end_stuck
  have hsmf : ∃ st3 q2,
      BeamcProofs.CertCheck.CutWalk.smfStep
        { f := X.f, pc := X.cert.cut.paths.val[pi.val]'hpc, px := X.cert.paths.val[pi.val]'hpx }
        ar2 ps' st2 (.Barrier step op imm args) q0 st3 q2 := by
    rcases Relation.ReflTransGen.cases_head hrun with heq | ⟨z, hs1, hs2⟩
    · have := congrArg (fun x => x.1.2.2.2.2) heq
      simp only [hy] at this; cases this
    · cases hs1 with
      | iter hi1 =>
        have hzeq := BeamcProofs.CertCheck.RetWord.iter_det hi hi1
        subst hzeq
        rcases Relation.ReflTransGen.cases_head hs2 with heq2 | ⟨z2, hs21, -⟩
        · have := congrArg (fun x => x.1.2.2.2.1) heq2
          cases this
        · cases hs21 with
          | iter hi2 =>
            have := BeamcProofs.RouteB.Checker.Walk.iter_running hi2
            cases this
          | event hte1 hsmf1 =>
            have heq := Result.ok_injective (hte.symm.trans hte1)
            simp only [Prod.mk.injEq] at heq
            obtain ⟨-, rfl, rfl, rfl, rfl⟩ := heq
            exact ⟨_, _, hsmf1⟩
      | event _ _ => cases hy
  obtain ⟨st3, q2, hsmf⟩ := hsmf
  have hst3 : st3 = st2 := (hsmf.nonbranch (fun _ _ _ h => by cases h)).1
  rw [hst3] at hsmf
  exact ⟨hpc, hpx, hsg, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, sp0, ar4s, st2s, ps0, al', smf0, q2,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, .event (.iter w hi) hte hsmf⟩

theorem barTgt_at_ty (R0 : Reads) (gcG : GcGrows) (S : ProgStat P mabi row sigs) (r : RunStat R)
    (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g)
    (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (epo : EpochOpens R) (pwo : RetsOpen R) {c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat} {p : CPath}
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {t : List (Nat × Nat)} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) {n : U32} (sc : SafeCall cl.op n) (named : n ≠ opt_verify.seg.NONE) {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {op0 : U32} {imm0 : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (BS : BarAnswer P g cl a op0 imm0 xs ro) {kr : Nat} (hk : k.1 ≤ kr) (hin : InLen R.T.len kr)
    (trav : R.ATrav k0 (i + 1) (kr, 0)) {rowC : MachEv.AbiRow}
    (pc : TgtPc (P.X g) (P.W g) pin ci (R.T.st kr) (restart ar2 st2 cur2)) {σv : MachEv.State World}
    (cb : CallContract.CallBack P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) σv)
    (mv : CallContract.RootsMove P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) σv)
    (seenV : Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m = Reads.ofState σv.m)
    (hvw : MachEv.heapView P.arch P.prog (R.T.st kr) = MachEv.heapView P.arch P.prog σv)
    (hca : (R.T.st kr).proc.ctxAddr = σv.proc.ctxAddr)
    {Ret : BeamcProofs.CertCheck.BarPlace.Place → Prop}
    {ty : BeamcCore.Opt.ssa.ValType}
    (onlyR : BeamcProofs.CertCheck.BarRetReg.OnlyPlaces (BeamcProofs.RouteB.Checker.MachInv.wArena ar) Ret a.writes.val)
    (cxE : ∀ p, Ret p → p.word pin.ctx (Reads.ofState σv.m) =
      BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) p)
    (retW : ∀ p, Ret p →
      ((∃ v, LaneRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) .Term
        (BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) p) v) ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∨
      (BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) p = MachEv.theNonValue ∧
        ResNamed ar psT ps' step ∧
        ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64)) ∨
      (∃ b : Bool, BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) p = (if b then 1 else 0) ∧
        ResNamed ar psT ps' step ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) →
            BeamcProofs.CertCheck.BarPlace.Has (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) st2 p r.val →
            (P.X g).f.val_types.val[u.val]? = some .Bool))
    (memNamed : ∀ off, Ret (.ctx off) → ResNamed ar psT ps' step)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
      ar.nodes.val[q.val]? = some (.Val u) →
        (P.X g).f.val_types.val[u.val]? = some .Term ∨ (P.X g).f.val_types.val[u.val]? = some .Bool)
    (noF : ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j, ar.nodes.val[t.val]? ≠ some (.Fresh j))
    (stOk : BarStackOk P g cl.pos.val (R.T.st k.1)) :
    CallTgt (P.X g) eC (homeCsr P.arch P.prog σv) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st kr) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
    (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
      HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st kr) ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m) := by
  have hs := H.hs
  have F := S.fn g hg
  have I := F.table.inv ci hs
  have fc := S.ret.fc
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have hA := H.path.2.1
  have ct := H.path.2.2.1
  have hlt := H.run.2.2.2.1
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running H.iter
  obtain ⟨_, _, _, -, -, -, -, ⟨-, alive⟩, -, tpc⟩ := id H.body
  have hf : (R.T.st k.1).func = g := tpc.1.trans eF
  have pre := F.grow i pi ci ar0 w0 y psT lits hA H.tgt
  have gy : Grow (y.1, y.2.1) (ar, st) := iter_grow H.iter (good_of_event H.event)
  have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) H.event
  -- the walk after the event
  have hT1 : TgtAt (P.X g) pi ci ar0 w0 (i + 1) (restart ar2 st2 cur2) ps' lits :=
    tgtAt_event_bar R0 H.path.2.1 H.tgt hy H.iter H.event
  have uq2 := (facts_at hA ct hlt hT1 rfl).2
  have sia2 := (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 gcG hT1 (.inl rfl) H.facts2).1
  have hL := BeamcProofs.CertCheck.RegsIn.LeavesIn.of_prefix gEv.1 (leaves_at hA ct hlt hT1 rfl)
  -- the call's step
  obtain ⟨est, -⟩ := barrier_at H.iter
  obtain ⟨hka, col, noBsm, ⟨pq, rets, ws0, arc, arc2, qri, hcc, sub⟩, ⟨pr, arc3, arR, hcr, gA⟩, noNone⟩ := BS
  have hstp : ((P.X g).segs.val[ci.val]).steps.val[step.val]? = some a := by
    rw [est]
    exact ha
  -- the machine at the call and back from it
  obtain ⟨-, seenA, -⟩ := bar_at H
  have ri := (I.lp _ _ H.call).2.ri
  have fr : cl.sp.val ≠ 0 ∨ P.prog.saved P.arch g = [] :=
    BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr noNone fun h => fc.noSave0 g (by rw [frame, h]; rfl)
  have M := r.mem kr hin
  obtain ⟨top, lo⟩ := stack_between (R := R) (m := k.1) hk hin
  -- the prophecies
  obtain ⟨RR, HH, pw1, pw2, pw3⟩ := pwo trav hA hT1 rfl
  have memOpen : (P.ma g k0 pi ar0 w0).Opens st2.epoch.val (R.T.st kr).m.mem
      (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st kr)) := by
    obtain ⟨h1, h2, -⟩ := epo trav hA H.tgt hT1 hy rfl (by
      have h1 := BeamcProofs.CertCheck.SlotRun.event_barrier_epoch R0 H.event
      have h2 : st.epoch = y.2.1.epoch := (stop_sstep R0 H.iter).1.2.2.2.2.1
      show y.2.1.epoch.val < st2.epoch.val
      rw [← h2]
      exact h1)
    exact ⟨h1, h2 (by
      show ps'.gc_epochs.val ≠ _
      rw [(BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs H.event).2.2.1 _ _ _ _ rfl]
      simp)⟩
  -- the machine's half
  have x86X : (P.X g).arch = Arch.x86 := eA.trans x86
  obtain ⟨rs, rowR, hroot, s8, own⟩ := call_roots_row (P := P.prog) (g := g) (by rw [← x86]; exact hmf)
    cl.atOp sc named hcr noNone
  have up := bar_up x86 F frame H (by rw [← x86]; exact fr)
  obtain ⟨target, hri, hroles⟩ := B.roles
  have sin : SIn (InRoles (P.X g).abi) st := by
    obtain ⟨_, _, _, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, sp0, ar4s, st2s, ps0, al, smf0, q0, hsr, _, _, _, hsm, _, _, hasp, -, w⟩ := id H.tgt
    have hst : SIn (InRoles (P.X g).abi) st2s := by
      have hfM := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hfM
      obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := apply_src_projs_fields hasp
      have hr : st2s.regs = st0.regs := by rw [hst2s]; exact congrArg (·.regs) hfM
      have hh : st2s.heap_reg = st0.heap_reg := by rw [hst2s]; exact congrArg (·.heap_reg) hfM
      have h0 : SIn (InRoles (P.X g).abi) st0 := B.start hsr
      exact ⟨fun r y ⟨e, he, h1, h2⟩ => h0.1 r y ⟨e, by rw [← hr]; exact he, h1, h2⟩,
        by rw [hh]; exact h0.2⟩
    exact BeamcProofs.CertCheck.RegsIn.regsIn_run _ R0 (w.iter H.iter) (.inr fun _ h => by cases h) (B.writes ci hs) hL
      hst
  have fc86 : Callee.FrameCert Arch.x86 P.prog := by
    rw [← x86]
    exact fc
  have mach : ∀ Zn npin, ZonesIn (P.X g).mabi (R.T.st k.1) Zn → ∃ Zn', BarMach (P.X g) (R.T.st k.1) (R.T.st kr)
      (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m)
      (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr)
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
      (homeCsr P.arch P.prog σv) (CutEnvV (P.X g) eC pin (P.ma g k0 pi ar0 w0) Zn npin y psT)
      (alloc.vec.Vec.deref ro) a ar st st2 Zn Zn' := by
    intro Zn npin zi
    have seenV' : Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr)
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m = Reads.ofState σv.m := seenV
    rw [seenA, seenV']
    have h := barMach_call (X := P.X g) (eC := eC) (pin := pin) (ma := P.ma g k0 pi ar0 w0) (npin := npin) (y := y)
      (psT := psT) (Zn := Zn) (σt := R.T.st k.1) (σt' := R.T.st kr) (σv := σv)
      (row := rowC) (q := cl.pos.val) (d := cl.sp) (arA := arR) (ar := ar) (st := st) (st2 := st2) (stp := a)
      (ro := ro) (rs := rs) x86X
      (by rw [eA, eP, F.mabi]; exact cb) (by rw [eA, eP, F.mabi]; exact mv) (by rw [eA, eP]; exact hvw) hca
      (by rw [eA, F.mabi]; exact (r.mem k.1 (hin.le hk)).sep)
      (by rw [eA, F.mabi]; exact M.sep)
      (by rw [eP, F.mabi]; exact M.osep) top lo zi (bar_sp x86 F H) (by rw [eP, hf, ← x86]; exact F.slots)
      (by rw [eP, hf]; exact saved_fit fc86 g) (by rw [eP, hf]; exact up) (by rw [eP, hf]; exact rowR) hroot noNone
      (by rw [eP, hf]; exact own) (gA.1.trans (pre.trans gy.1))
      (by
        cases e : arR.overflow with
        | false => rfl
        | true => exact (gA.2 e).symm.trans F.room)
      stOk.1
      (fun x0 hx0 hk0 h0x => stOk.2 x0.reg_or_slot.val.toNat (by
        have hrr : (P.prog.stackRoots g (cl.pos.val + 1)).getD [] =
            rs.filterMap (BeamcProofs.Sim.F0.CertBridge.rootAbs Arch.x86.csrs) := by
          simpa [eP, hf] using rowR
        rw [hrr, List.mem_filterMap]
        exact ⟨x0, hx0, by simp [BeamcProofs.Sim.F0.CertBridge.rootAbs, BeamcProofs.Sim.F0.CertBridge.rootRaw, ite_eq_left h0x, hk0]⟩))
      (fun ws sv hun hw => BeamcProofs.CertCheck.BarCsrSite.savedOk_barrier hun hri (by rw [qri, ri]; exact B.regs)
        hroles (deref_val _) (fun q x hq => sin.1 q x hq) hcc
        (fun w h => by
          obtain ⟨w', h1, h2⟩ := hw w (sub w h)
          exact ⟨w', by rw [deref_val]; exact h1, h2⟩))
    rw [eA, eP] at h
    exact h
  refine ⟨⟨hca.trans cb.ctxAddr, pc, ?_, ?_⟩, RR, HH, pw1, pw2, pw3⟩
  · exact movedCross_bar gcG hA ct hlt H.tgt H.hpc hs alive H.iter H.event H.facts2 hstp hka col pre (G.chk ci hs) F.call.lk
      F.call.lf F.edge.heap F.edge.ret (by rw [eA]; exact (r.mem k.1 (hin.le hk)).al8)
      (by
        have hm := r.mem k.1 (hin.le hk)
        rw [eA]
        exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1))
      (by rw [eP]; exact M.omem) memOpen.1 mach
  exact barTgt_places_ty (ty := ty) gcG hA ct hlt H.tgt H.hpc hs H.body H.iter H.event H.facts2 uq2 sia2 hstp hka col noBsm pre (G.chk ci hs)
    (fun ad w h => s8 ad w (by rwa [deref_val] at h)) (by rw [eP]; exact M.omem)
    (by
      rw [eA, eP]
      intro x w h
      exact BeamcProofs.CertCheck.CutFrame.heapView_literal M.sep M.osep h) memOpen
    (congrFun (congrFun pw1 ar0) w0) pw3 pw2 onlyR (by rw [pw3, seenV]; exact cxE)
    (by rw [pw3, seenV, eA, eP]; exact retW) memNamed resTy noF mach

/-- `barTgt_at` for a branch-only `MapGetElements { fail: Some(_) }` whose paired `vals[0]` is an old `.Fresh` flag
node. -/
theorem barTgt_at_mapGet (R0 : Reads) (gcG : GcGrows) (S : ProgStat P mabi row sigs) (r : RunStat R)
    (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g)
    (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (epo : EpochOpens R) (pwo : RetsOpen R) {c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat} {p : CPath}
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {t : List (Nat × Nat)} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) {n : U32} (sc : SafeCall cl.op n) (named : n ≠ opt_verify.seg.NONE) {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {op0 : U32} {imm0 : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (BS : BarAnswer P g cl a op0 imm0 xs ro) {kr : Nat} (hk : k.1 ≤ kr) (hin : InLen R.T.len kr)
    (trav : R.ATrav k0 (i + 1) (kr, 0)) {rowC : MachEv.AbiRow} (coll : rowC.collects = true)
    (pc : TgtPc (P.X g) (P.W g) pin ci (R.T.st kr) (restart ar2 st2 cur2)) {σv : MachEv.State World}
    (cb : CallContract.CallBack P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) σv)
    (seenV : Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m = Reads.ofState σv.m)
    (hvw : MachEv.heapView P.arch P.prog (R.T.st kr) = MachEv.heapView P.arch P.prog σv)
    (hca : (R.T.st kr).proc.ctxAddr = σv.proc.ctxAddr)
    {Ret : BeamcProofs.CertCheck.BarPlace.Place → Prop}
    (onlyR : BeamcProofs.CertCheck.BarRetReg.OnlyPlaces (BeamcProofs.RouteB.Checker.MachInv.wArena ar) Ret a.writes.val)
    (cxE : ∀ p, Ret p → p.word pin.ctx (Reads.ofState σv.m) =
      BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) p)
    (retW : ∀ p, Ret p →
      ((∃ v, LaneRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) .Term
        (BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) p) v) ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∨
      (BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) p = MachEv.theNonValue ∧
        ResNamed ar psT ps' step ∧
        ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64)) ∨
      (∃ b : Bool, BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) p = (if b then 1 else 0) ∧
        ResNamed ar psT ps' step ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) →
            BeamcProofs.CertCheck.BarPlace.Has (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) st2 p r.val →
            (P.X g).f.val_types.val[u.val]? = some .Bool) ∨
      (∃ (flag flagReg : U32),
        (∃ kf, (BeamcProofs.RouteB.Checker.MachInv.wArena ar)[flag.val]? = some (.Fresh kf)) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64 ∧
          bar.results.val[0]? = some flag) ∧
        (∀ q, BeamcProofs.CertCheck.BarPlace.Has (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) st2 q flag.val →
          q = .reg flagReg.val) ∧
        BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) (.reg flagReg.val) = 0 ∧
        p ≠ .reg flagReg.val))
    (memNamed : ∀ off, Ret (.ctx off) → ResNamed ar psT ps' step)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
      ar.nodes.val[q.val]? = some (.Val u) →
        (P.X g).f.val_types.val[u.val]? = some .Term ∨ (P.X g).f.val_types.val[u.val]? = some .Bool)
    (mapGet : ∀ npin, ∃ (flag flagReg : U32),
        MapGetFlag ar st psT step psT.lits npin flag ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          ∀ y ∈ bar.results.val, (∃ k, ar.nodes.val[y.val]? = some (.Val k)) ∨ y = flag) ∧
        (∀ p, BeamcProofs.CertCheck.BarPlace.Has (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) st2 p flag.val →
          p = .reg flagReg.val) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64) ∧
        BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 flagReg.val flag.val)
    (stOk : BarStackOk P g cl.pos.val (R.T.st k.1)) :
    CallTgt (P.X g) eC (homeCsr P.arch P.prog σv) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st kr) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
    (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
      HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st kr) ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m) := by
  have hs := H.hs
  have F := S.fn g hg
  have I := F.table.inv ci hs
  have fc := S.ret.fc
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have hA := H.path.2.1
  have ct := H.path.2.2.1
  have hlt := H.run.2.2.2.1
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running H.iter
  obtain ⟨_, _, _, -, -, -, -, ⟨-, alive⟩, -, tpc⟩ := id H.body
  have hf : (R.T.st k.1).func = g := tpc.1.trans eF
  have pre := F.grow i pi ci ar0 w0 y psT lits hA H.tgt
  have gy : Grow (y.1, y.2.1) (ar, st) := iter_grow H.iter (good_of_event H.event)
  have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) H.event
  have hT1 : TgtAt (P.X g) pi ci ar0 w0 (i + 1) (restart ar2 st2 cur2) ps' lits :=
    tgtAt_event_bar R0 H.path.2.1 H.tgt hy H.iter H.event
  have uq2 := (facts_at hA ct hlt hT1 rfl).2
  have sia2 := (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 gcG hT1 (.inl rfl) H.facts2).1
  have hL := BeamcProofs.CertCheck.RegsIn.LeavesIn.of_prefix gEv.1 (leaves_at hA ct hlt hT1 rfl)
  obtain ⟨est, -⟩ := barrier_at H.iter
  obtain ⟨hka, col, noBsm, ⟨pq, rets, ws0, arc, arc2, qri, hcc, sub⟩, ⟨pr, arc3, arR, hcr, gA⟩, noNone⟩ := BS
  have hstp : ((P.X g).segs.val[ci.val]).steps.val[step.val]? = some a := by
    rw [est]
    exact ha
  obtain ⟨-, seenA, -⟩ := bar_at H
  have ri := (I.lp _ _ H.call).2.ri
  have fr : cl.sp.val ≠ 0 ∨ P.prog.saved P.arch g = [] :=
    BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr noNone fun h => fc.noSave0 g (by rw [frame, h]; rfl)
  have M := r.mem kr hin
  obtain ⟨top, lo⟩ := stack_between (R := R) (m := k.1) hk hin
  obtain ⟨RR, HH, pw1, pw2, pw3⟩ := pwo trav hA hT1 rfl
  have memOpen : (P.ma g k0 pi ar0 w0).Opens st2.epoch.val (R.T.st kr).m.mem
      (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st kr)) := by
    obtain ⟨h1, h2, -⟩ := epo trav hA H.tgt hT1 hy rfl (by
      have h1 := BeamcProofs.CertCheck.SlotRun.event_barrier_epoch R0 H.event
      have h2 : st.epoch = y.2.1.epoch := (stop_sstep R0 H.iter).1.2.2.2.2.1
      show y.2.1.epoch.val < st2.epoch.val
      rw [← h2]
      exact h1)
    exact ⟨h1, h2 (by
      show ps'.gc_epochs.val ≠ _
      rw [(BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs H.event).2.2.1 _ _ _ _ rfl]
      simp)⟩
  have x86X : (P.X g).arch = Arch.x86 := eA.trans x86
  obtain ⟨rs, rowR, hroot, s8, own⟩ := call_roots_row (P := P.prog) (g := g) (by rw [← x86]; exact hmf)
    cl.atOp sc named hcr noNone
  have up := bar_up x86 F frame H (by rw [← x86]; exact fr)
  obtain ⟨target, hri, hroles⟩ := B.roles
  have sin : SIn (InRoles (P.X g).abi) st := by
    obtain ⟨_, _, _, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, sp0, ar4s, st2s, ps0, al, smf0, q0, hsr, _, _, _, hsm, _, _, hasp, -, w⟩ := id H.tgt
    have hst : SIn (InRoles (P.X g).abi) st2s := by
      have hfM := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hfM
      obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := apply_src_projs_fields hasp
      have hr : st2s.regs = st0.regs := by rw [hst2s]; exact congrArg (·.regs) hfM
      have hh : st2s.heap_reg = st0.heap_reg := by rw [hst2s]; exact congrArg (·.heap_reg) hfM
      have h0 : SIn (InRoles (P.X g).abi) st0 := B.start hsr
      exact ⟨fun r y ⟨e, he, h1, h2⟩ => h0.1 r y ⟨e, by rw [← hr]; exact he, h1, h2⟩,
        by rw [hh]; exact h0.2⟩
    exact BeamcProofs.CertCheck.RegsIn.regsIn_run _ R0 (w.iter H.iter) (.inr fun _ h => by cases h) (B.writes ci hs) hL
      hst
  have fc86 : Callee.FrameCert Arch.x86 P.prog := by
    rw [← x86]
    exact fc
  have mach : ∀ Zn npin, ZonesIn (P.X g).mabi (R.T.st k.1) Zn → ∃ Zn', BarMach (P.X g) (R.T.st k.1) (R.T.st kr)
      (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m)
      (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr)
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
      (homeCsr P.arch P.prog σv) (CutEnvV (P.X g) eC pin (P.ma g k0 pi ar0 w0) Zn npin y psT)
      (alloc.vec.Vec.deref ro) a ar st st2 Zn Zn' := by
    intro Zn npin zi
    have seenV' : Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr)
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m = Reads.ofState σv.m := seenV
    rw [seenA, seenV']
    have h := barMach_call (X := P.X g) (eC := eC) (pin := pin) (ma := P.ma g k0 pi ar0 w0) (npin := npin) (y := y)
      (psT := psT) (Zn := Zn) (σt := R.T.st k.1) (σt' := R.T.st kr) (σv := σv)
      (row := rowC) (q := cl.pos.val) (d := cl.sp) (arA := arR) (ar := ar) (st := st) (st2 := st2) (stp := a)
      (ro := ro) (rs := rs) x86X
      (by rw [eA, eP, F.mabi]; exact cb) (by rw [eA, eP, F.mabi]; exact cb.rootsMove coll) (by rw [eA, eP]; exact hvw) hca
      (by rw [eA, F.mabi]; exact (r.mem k.1 (hin.le hk)).sep)
      (by rw [eA, F.mabi]; exact M.sep)
      (by rw [eP, F.mabi]; exact M.osep) top lo zi (bar_sp x86 F H) (by rw [eP, hf, ← x86]; exact F.slots)
      (by rw [eP, hf]; exact saved_fit fc86 g) (by rw [eP, hf]; exact up) (by rw [eP, hf]; exact rowR) hroot noNone
      (by rw [eP, hf]; exact own) (gA.1.trans (pre.trans gy.1))
      (by
        cases e : arR.overflow with
        | false => rfl
        | true => exact (gA.2 e).symm.trans F.room)
      stOk.1
      (fun x0 hx0 hk0 h0x => stOk.2 x0.reg_or_slot.val.toNat (by
        have hrr : (P.prog.stackRoots g (cl.pos.val + 1)).getD [] =
            rs.filterMap (BeamcProofs.Sim.F0.CertBridge.rootAbs Arch.x86.csrs) := by
          simpa [eP, hf] using rowR
        rw [hrr, List.mem_filterMap]
        exact ⟨x0, hx0, by simp [BeamcProofs.Sim.F0.CertBridge.rootAbs, BeamcProofs.Sim.F0.CertBridge.rootRaw, ite_eq_left h0x, hk0]⟩))
      (fun ws sv hun hw => BeamcProofs.CertCheck.BarCsrSite.savedOk_barrier hun hri (by rw [qri, ri]; exact B.regs)
        hroles (deref_val _) (fun q x hq => sin.1 q x hq) hcc
        (fun w h => by
          obtain ⟨w', h1, h2⟩ := hw w (sub w h)
          exact ⟨w', by rw [deref_val]; exact h1, h2⟩))
    rw [eA, eP] at h
    exact h
  refine ⟨⟨hca.trans cb.ctxAddr, pc, ?_, ?_⟩, RR, HH, pw1, pw2, pw3⟩
  · exact movedCross_bar gcG hA ct hlt H.tgt H.hpc hs alive H.iter H.event H.facts2 hstp hka col pre (G.chk ci hs) F.call.lk
      F.call.lf F.edge.heap F.edge.ret (by rw [eA]; exact (r.mem k.1 (hin.le hk)).al8)
      (by
        have hm := r.mem k.1 (hin.le hk)
        rw [eA]
        exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1))
      (by rw [eP]; exact M.omem) memOpen.1 mach
  exact barTgt_places_mapGet gcG hA ct hlt H.tgt H.hpc hs H.body H.iter H.event H.facts2 uq2 sia2 hstp hka col noBsm pre (G.chk ci hs)
    (fun ad w h => s8 ad w (by rwa [deref_val] at h)) (by rw [eP]; exact M.omem)
    (by
      rw [eA, eP]
      intro x w h
      exact BeamcProofs.CertCheck.CutFrame.heapView_literal M.sep M.osep h) memOpen
    (congrFun (congrFun pw1 ar0) w0) pw3 pw2 onlyR (by rw [pw3, seenV]; exact cxE)
    (by
      rw [pw3, seenV, eA, eP]
      intro p hp
      rcases retW p hp with h | h | h | ⟨fl, flR, hw, h4⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr ⟨fl, flR, .inl hw, h4⟩))) memNamed resTy mapGet mach

/-- `barTgt_at_mapGet` when the paired `bar_res` entry is empty (`e.2.val = []`, i.e., `takes = true`
in `prim_bo_row`). Every result node is newly allocated `.Fresh` in `ar2`. -/
theorem barTgt_at_mapGet_empty (R0 : Reads) (gcG : GcGrows) (S : ProgStat P mabi row sigs) (r : RunStat R)
    (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g)
    (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (epo : EpochOpens R) (pwo : RetsOpen R) {c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat} {p : CPath}
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {t : List (Nat × Nat)} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) {n : U32} (sc : SafeCall cl.op n) (named : n ≠ opt_verify.seg.NONE) {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {op0 : U32} {imm0 : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (BS : BarAnswer P g cl a op0 imm0 xs ro) {kr : Nat} (hk : k.1 ≤ kr) (hin : InLen R.T.len kr)
    (trav : R.ATrav k0 (i + 1) (kr, 0)) {rowC : MachEv.AbiRow} (coll : rowC.collects = true)
    (pc : TgtPc (P.X g) (P.W g) pin ci (R.T.st kr) (restart ar2 st2 cur2)) {σv : MachEv.State World}
    (cb : CallContract.CallBack P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) σv)
    (seenV : Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m = Reads.ofState σv.m)
    (hvw : MachEv.heapView P.arch P.prog (R.T.st kr) = MachEv.heapView P.arch P.prog σv)
    (hca : (R.T.st kr).proc.ctxAddr = σv.proc.ctxAddr)
    {Ret : BeamcProofs.CertCheck.BarPlace.Place → Prop}
    (onlyR : BeamcProofs.CertCheck.BarRetReg.OnlyPlaces (BeamcProofs.RouteB.Checker.MachInv.wArena ar) Ret a.writes.val)
    (cxE : ∀ p, Ret p → p.word pin.ctx (Reads.ofState σv.m) =
      BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) p)
    (retW : ∀ p, Ret p →
      ((∃ v, LaneRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) .Term
        (BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) p) v) ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term) ∨
      (BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) p = MachEv.theNonValue ∧
        ResNamed ar psT ps' step ∧
        ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64)) ∨
      (∃ b : Bool, BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) p = (if b then 1 else 0) ∧
        ResNamed ar psT ps' step ∧
        ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, ∀ u,
          ar.nodes.val[r.val]? = some (.Val u) →
            BeamcProofs.CertCheck.BarPlace.Has (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) st2 p r.val →
            (P.X g).f.val_types.val[u.val]? = some .Bool) ∨
      (∃ (flag flagReg : U32),
        (∃ e ∈ psT.bar_res.val, e.1 = step) ∧
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
          bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64 ∧
          bar.results.val[0]? = some flag) ∧
        (∀ q, BeamcProofs.CertCheck.BarPlace.Has (BeamcProofs.RouteB.Checker.MachInv.wArena ar2) st2 q flag.val →
          q = .reg flagReg.val) ∧
        BeamcProofs.CertCheck.RetWord.wordAt (P.X g) (Reads.ofState σv.m) (.reg flagReg.val) = 0 ∧
        p ≠ .reg flagReg.val))
    (memNamed : ∀ off, Ret (.ctx off) → ResNamed ar psT ps' step)
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
      ar.nodes.val[q.val]? = some (.Val u) →
        (P.X g).f.val_types.val[u.val]? = some .Term ∨ (P.X g).f.val_types.val[u.val]? = some .Bool)
    (noF : ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j, ar.nodes.val[t.val]? ≠ some (.Fresh j))
    (stOk : BarStackOk P g cl.pos.val (R.T.st k.1)) :
    CallTgt (P.X g) eC (homeCsr P.arch P.prog σv) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st kr) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
    (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
      HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st kr) ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m) := by
  have hs := H.hs
  have F := S.fn g hg
  have I := F.table.inv ci hs
  have fc := S.ret.fc
  obtain ⟨eA, eP, -, e4, e5, eF⟩ := S.shared g hg
  have hA := H.path.2.1
  have ct := H.path.2.2.1
  have hlt := H.run.2.2.2.1
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running H.iter
  obtain ⟨_, _, _, -, -, -, -, ⟨-, alive⟩, -, tpc⟩ := id H.body
  have hf : (R.T.st k.1).func = g := tpc.1.trans eF
  have pre := F.grow i pi ci ar0 w0 y psT lits hA H.tgt
  have gy : Grow (y.1, y.2.1) (ar, st) := iter_grow H.iter (good_of_event H.event)
  have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) H.event
  have hT1 : TgtAt (P.X g) pi ci ar0 w0 (i + 1) (restart ar2 st2 cur2) ps' lits :=
    tgtAt_event_bar R0 H.path.2.1 H.tgt hy H.iter H.event
  have uq2 := (facts_at hA ct hlt hT1 rfl).2
  have sia2 := (BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R0 gcG hT1 (.inl rfl) H.facts2).1
  have hL := BeamcProofs.CertCheck.RegsIn.LeavesIn.of_prefix gEv.1 (leaves_at hA ct hlt hT1 rfl)
  obtain ⟨est, -⟩ := barrier_at H.iter
  obtain ⟨hka, col, noBsm, ⟨pq, rets, ws0, arc, arc2, qri, hcc, sub⟩, ⟨pr, arc3, arR, hcr, gA⟩, noNone⟩ := BS
  have hstp : ((P.X g).segs.val[ci.val]).steps.val[step.val]? = some a := by
    rw [est]
    exact ha
  obtain ⟨-, seenA, -⟩ := bar_at H
  have ri := (I.lp _ _ H.call).2.ri
  have fr : cl.sp.val ≠ 0 ∨ P.prog.saved P.arch g = [] :=
    BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr noNone fun h => fc.noSave0 g (by rw [frame, h]; rfl)
  have M := r.mem kr hin
  obtain ⟨top, lo⟩ := stack_between (R := R) (m := k.1) hk hin
  obtain ⟨RR, HH, pw1, pw2, pw3⟩ := pwo trav hA hT1 rfl
  have memOpen : (P.ma g k0 pi ar0 w0).Opens st2.epoch.val (R.T.st kr).m.mem
      (MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st kr)) := by
    obtain ⟨h1, h2, -⟩ := epo trav hA H.tgt hT1 hy rfl (by
      have h1 := BeamcProofs.CertCheck.SlotRun.event_barrier_epoch R0 H.event
      have h2 : st.epoch = y.2.1.epoch := (stop_sstep R0 H.iter).1.2.2.2.2.1
      show y.2.1.epoch.val < st2.epoch.val
      rw [← h2]
      exact h1)
    exact ⟨h1, h2 (by
      show ps'.gc_epochs.val ≠ _
      rw [(BeamcProofs.CertCheck.WalkRecord.tgt_event_gcs H.event).2.2.1 _ _ _ _ rfl]
      simp)⟩
  have x86X : (P.X g).arch = Arch.x86 := eA.trans x86
  obtain ⟨rs, rowR, hroot, s8, own⟩ := call_roots_row (P := P.prog) (g := g) (by rw [← x86]; exact hmf)
    cl.atOp sc named hcr noNone
  have up := bar_up x86 F frame H (by rw [← x86]; exact fr)
  obtain ⟨target, hri, hroles⟩ := B.roles
  have sin : SIn (InRoles (P.X g).abi) st := by
    obtain ⟨_, _, _, w1, ar3, st0, stM0, env, rd, ar4, br, bf, trs, sp0, ar4s, st2s, ps0, al, smf0, q0, hsr, _, _, _, hsm, _, _, hasp, -, w⟩ := id H.tgt
    have hst : SIn (InRoles (P.X g).abi) st2s := by
      have hfM := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hfM
      obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := apply_src_projs_fields hasp
      have hr : st2s.regs = st0.regs := by rw [hst2s]; exact congrArg (·.regs) hfM
      have hh : st2s.heap_reg = st0.heap_reg := by rw [hst2s]; exact congrArg (·.heap_reg) hfM
      have h0 : SIn (InRoles (P.X g).abi) st0 := B.start hsr
      exact ⟨fun r y ⟨e, he, h1, h2⟩ => h0.1 r y ⟨e, by rw [← hr]; exact he, h1, h2⟩,
        by rw [hh]; exact h0.2⟩
    exact BeamcProofs.CertCheck.RegsIn.regsIn_run _ R0 (w.iter H.iter) (.inr fun _ h => by cases h) (B.writes ci hs) hL
      hst
  have fc86 : Callee.FrameCert Arch.x86 P.prog := by
    rw [← x86]
    exact fc
  have mach : ∀ Zn npin, ZonesIn (P.X g).mabi (R.T.st k.1) Zn → ∃ Zn', BarMach (P.X g) (R.T.st k.1) (R.T.st kr)
      (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st k.1) y).m)
      (Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr)
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m)
      (homeCsr P.arch P.prog σv) (CutEnvV (P.X g) eC pin (P.ma g k0 pi ar0 w0) Zn npin y psT)
      (alloc.vec.Vec.deref ro) a ar st st2 Zn Zn' := by
    intro Zn npin zi
    have seenV' : Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr)
        (ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)).m = Reads.ofState σv.m := seenV
    rw [seenA, seenV']
    have h := barMach_call (X := P.X g) (eC := eC) (pin := pin) (ma := P.ma g k0 pi ar0 w0) (npin := npin) (y := y)
      (psT := psT) (Zn := Zn) (σt := R.T.st k.1) (σt' := R.T.st kr) (σv := σv)
      (row := rowC) (q := cl.pos.val) (d := cl.sp) (arA := arR) (ar := ar) (st := st) (st2 := st2) (stp := a)
      (ro := ro) (rs := rs) x86X
      (by rw [eA, eP, F.mabi]; exact cb) (by rw [eA, eP, F.mabi]; exact cb.rootsMove coll) (by rw [eA, eP]; exact hvw) hca
      (by rw [eA, F.mabi]; exact (r.mem k.1 (hin.le hk)).sep)
      (by rw [eA, F.mabi]; exact M.sep)
      (by rw [eP, F.mabi]; exact M.osep) top lo zi (bar_sp x86 F H) (by rw [eP, hf, ← x86]; exact F.slots)
      (by rw [eP, hf]; exact saved_fit fc86 g) (by rw [eP, hf]; exact up) (by rw [eP, hf]; exact rowR) hroot noNone
      (by rw [eP, hf]; exact own) (gA.1.trans (pre.trans gy.1))
      (by
        cases e : arR.overflow with
        | false => rfl
        | true => exact (gA.2 e).symm.trans F.room)
      stOk.1
      (fun x0 hx0 hk0 h0x => stOk.2 x0.reg_or_slot.val.toNat (by
        have hrr : (P.prog.stackRoots g (cl.pos.val + 1)).getD [] =
            rs.filterMap (BeamcProofs.Sim.F0.CertBridge.rootAbs Arch.x86.csrs) := by
          simpa [eP, hf] using rowR
        rw [hrr, List.mem_filterMap]
        exact ⟨x0, hx0, by simp [BeamcProofs.Sim.F0.CertBridge.rootAbs, BeamcProofs.Sim.F0.CertBridge.rootRaw, ite_eq_left h0x, hk0]⟩))
      (fun ws sv hun hw => BeamcProofs.CertCheck.BarCsrSite.savedOk_barrier hun hri (by rw [qri, ri]; exact B.regs)
        hroles (deref_val _) (fun q x hq => sin.1 q x hq) hcc
        (fun w h => by
          obtain ⟨w', h1, h2⟩ := hw w (sub w h)
          exact ⟨w', by rw [deref_val]; exact h1, h2⟩))
    rw [eA, eP] at h
    exact h
  refine ⟨⟨hca.trans cb.ctxAddr, pc, ?_, ?_⟩, RR, HH, pw1, pw2, pw3⟩
  · exact movedCross_bar gcG hA ct hlt H.tgt H.hpc hs alive H.iter H.event H.facts2 hstp hka col pre (G.chk ci hs) F.call.lk
      F.call.lf F.edge.heap F.edge.ret (by rw [eA]; exact (r.mem k.1 (hin.le hk)).al8)
      (by
        have hm := r.mem k.1 (hin.le hk)
        rw [eA]
        exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1))
      (by rw [eP]; exact M.omem) memOpen.1 mach
  exact barTgt_places_mapGet_empty gcG hA ct hlt H.tgt H.hpc hs H.body H.iter H.event H.facts2 uq2 sia2 hstp hka col noBsm pre (G.chk ci hs)
    (fun ad w h => s8 ad w (by rwa [deref_val] at h)) (by rw [eP]; exact M.omem)
    (by
      rw [eA, eP]
      intro x w h
      exact BeamcProofs.CertCheck.CutFrame.heapView_literal M.sep M.osep h) memOpen
    (congrFun (congrFun pw1 ar0) w0) pw3 pw2 onlyR (by rw [pw3, seenV]; exact cxE)
    (by rw [pw3, seenV, eA, eP]; exact retW) memNamed resTy noF mach

/-- `barTgt_at` at a call that returns in the return register. `hv`: the returned word is a term's, or `THE_NON_VALUE`
where the path names the results. -/
theorem barTgt_core (R0 : Reads) (gcG : GcGrows) (S : ProgStat P mabi row sigs) (r : RunStat R)
    (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g)
    (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (epo : EpochOpens R) (pwo : RetsOpen R) {c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat} {p : CPath}
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {t : List (Nat × Nat)} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) {n : U32} (sc : SafeCall cl.op n) (named : n ≠ opt_verify.seg.NONE) {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {op0 : U32} {imm0 : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (BS : BarStep P g ci y.2.2.1.step.val cl a op0 imm0 xs ro) {kr : Nat} (hk : k.1 ≤ kr) (hin : InLen R.T.len kr)
    (trav : R.ATrav k0 (i + 1) (kr, 0)) {rowC : MachEv.AbiRow}
    (pc : TgtPc (P.X g) (P.W g) pin ci (R.T.st kr) (restart ar2 st2 cur2)) {σv : MachEv.State World}
    (cb : CallContract.CallBack P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) σv)
    (mv : CallContract.RootsMove P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) σv)
    (seenV : Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m = Reads.ofState σv.m)
    (hvw : MachEv.heapView P.arch P.prog (R.T.st kr) = MachEv.heapView P.arch P.prog σv)
    (hca : (R.T.st kr).proc.ctxAddr = σv.proc.ctxAddr)
    (hv : (∃ v, LaneRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) .Term (σv.m.regs P.arch.retReg) v) ∨
      (σv.m.regs P.arch.retReg = MachEv.theNonValue ∧ ResNamed ar psT ps' step ∧
        ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64)))
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
      ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term)
    (notMap : ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64))
    (stOk : BarStackOk P g cl.pos.val (R.T.st k.1)) :
    CallTgt (P.X g) eC (homeCsr P.arch P.prog σv) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st kr) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
    (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
      HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st kr) ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m) ∧
    (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q, bar.results.val = [q] →
      ∃ x, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 x q.val) := by
  have hs := H.hs
  obtain ⟨est, -⟩ := barrier_at H.iter
  have hstp : ((P.X g).segs.val[ci.val]).steps.val[step.val]? = some a := by
    rw [est]
    exact ha
  obtain ⟨cret, hcret, onlyR⟩ := BS.onlyRets
  -- a register holds the result of a call with one
  have one : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q, bar.results.val = [q] →
      ∃ x, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 x q.val := by
    intro bar hbar q hq
    obtain ⟨_, _, _, coh, -⟩ := id H.body
    have ba := (BeamcProofs.CertCheck.CutWalk.stop_coh
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) H.iter H.facts H.noNew coh).1
    exact BeamcProofs.CertCheck.RetWord.result_held hs H.hpc H.tgt H.iter H.event H.facts2 ba
      (fun stp h => by rw [← Option.some.inj (hstp.symm.trans h)]; exact onlyR.noMem) hbar
      (by rw [hq]; exact List.mem_singleton_self _)
  have T := barTgt_at_ty (ty := .Term) R0 gcG S r x86 hg G B hmf frame epo pwo H sc named ha BS.answer hk hin trav pc cb mv seenV hvw hca
    (onlyR.places _) (by rintro _ ⟨q, -, rfl⟩; rfl) ?_ (by rintro off ⟨q, -, h⟩; cases h)
    (fun bar hb q hq u hu => .inl (resTy bar hb q hq u hu))
    (BeamcProofs.CertCheck.NoFresh.noFresh_of_accepted_notMap R0 gcG H.path.2.2.1 H.path.2.1 H.tgt H.hpc hs
      ((S.fn g hg).fwd ci hs) H.iter H.event H.facts2 notMap) stOk
  · exact ⟨T.1, T.2, one⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain rfl := List.mem_singleton.mp hq
  show ((∃ v, LaneRepr _ .Term (σv.m.regs q.val) v) ∧ _) ∨ (σv.m.regs q.val = _ ∧ _) ∨ _
  rw [hcret]
  exact hv.imp (fun h => ⟨h, resTy⟩) (fun h => .inl ⟨h.1, h.2.1, notMap⟩)

/-- **Back from a call that is no packed resolver's** the walk is at the op after the call, and reads the machine as it is. -/
theorem back_at (S : ProgStat P mabi row sigs) {g : Nat} (hg : g < P.nfun)
    (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val) {c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat} {p : CPath}
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {t : List (Nat × Nat)} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) (hop : CallOp cl.op) {n : U32} (sc : SafeCall cl.op n) {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {op0 : U32} {imm0 : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc} (BS : BarAnswer P g cl a op0 imm0 xs ro) {kr : Nat}
    {rowC : MachEv.AbiRow}
    (cb : CallContract.CallBack P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) (R.T.st kr)) :
    TgtPc (P.X g) (P.W g) pin ci (R.T.st kr) (restart ar2 st2 cur2) ∧
      seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2) = R.T.st kr := by
  have hs := H.hs
  have F := S.fn g hg
  have I := F.table.inv ci hs
  have ne := F.table.noErr ci hs
  have fwd := F.fwd ci hs
  have fc := S.ret.fc
  obtain ⟨eA, eP, -, -, -, eF⟩ := S.shared g hg
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running H.iter
  obtain ⟨_, _, _, -, -, -, -, -, -, tpc⟩ := id H.body
  have hf : (R.T.st k.1).func = g := tpc.1.trans eF
  obtain ⟨hka, -, -, -, ⟨_, _, _, hcr, -⟩, noNone⟩ := id BS
  obtain ⟨a', ha', hn'⟩ := event_next H.iter H.event (.inl ⟨_, _, _, _, rfl⟩)
  obtain rfl : a = a' := Option.some.inj (ha.symm.trans ha')
  obtain ⟨a2, sT⟩ := stepTo_of H.iter H.event (.inl ⟨_, _, _, _, rfl⟩)
    (by rw [hn']; exact bar_lt H.run hs H.tgt hy ha hka I.cap) H.call
  obtain ⟨-, op1, imm1, xs1, roots1, ws1, hr1⟩ :=
    hands_barrier H.call ne hop
  have last := lastOf_back sT I hr1 hop
  have ri := (I.lp _ _ H.call).2.ri
  have fr : cl.sp.val ≠ 0 ∨ P.prog.saved P.arch g = [] :=
    BeamcProofs.CertCheck.OpenTgt.framed_of_roots hcr noNone fun h => fc.noSave0 g (by rw [frame, h]; rfl)
  have pc : TgtPc (P.X g) (P.W g) pin ci (R.T.st kr) (restart ar2 st2 cur2) :=
    tgtPc_stepped tpc hs sT fwd last (by rw [ri, eA]; exact F.ri.1) (by rw [ri, eA]; exact F.ri.2) hr1
      (by rcases sc with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> exact id)
      (fun _ h => by rcases sc with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] at h <;> cases h)
      (fun _ h => by rcases sc with ⟨_, h'⟩ | ⟨_, h'⟩ <;> rw [h'] at h <;> cases h)
      (back_call (abi := mabi) (row := rowC) (by rw [eA, eP]; exact cb) (by rw [eA, eP, hf]; exact fr))
  exact ⟨pc, seen_back hs I ne fwd H.iter H.event H.call hop pc⟩

/-- **`barTgt_core` at a call that is no packed resolver's**: the machine is back at the op after the call, and the walk
reads it as it is. -/
theorem barTgt_back (R0 : Reads) (gcG : GcGrows) (S : ProgStat P mabi row sigs) (r : RunStat R)
    (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g)
    (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (epo : EpochOpens R) (pwo : RetsOpen R) {c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat} {p : CPath}
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {t : List (Nat × Nat)} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) (hop : CallOp cl.op) {n : U32} (sc : SafeCall cl.op n) (named : n ≠ opt_verify.seg.NONE) {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {op0 : U32} {imm0 : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (BS : BarStep P g ci y.2.2.1.step.val cl a op0 imm0 xs ro) {kr : Nat} (hk : k.1 ≤ kr) (hin : InLen R.T.len kr)
    (trav : R.ATrav k0 (i + 1) (kr, 0)) {rowC : MachEv.AbiRow}
    (cb : CallContract.CallBack P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) (R.T.st kr))
    (mv : CallContract.RootsMove P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) (R.T.st kr))
    (hv : (∃ v, LaneRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) .Term ((R.T.st kr).m.regs P.arch.retReg) v) ∨
      ((R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue ∧ ResNamed ar psT ps' step))
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
      ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term)
    (notMap : ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64))
    (stOk : BarStackOk P g cl.pos.val (R.T.st k.1)) :
    CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st kr) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
    (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
      HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st kr) ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m) ∧
    (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q, bar.results.val = [q] →
      ∃ x, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 x q.val) := by
  obtain ⟨pc, seenB⟩ := back_at S hg frame H hop sc ha BS.answer cb
  exact barTgt_core R0 gcG S r x86 hg G B hmf frame epo pwo H sc named ha BS hk hin trav pc cb mv (by rw [seenB]) rfl
    rfl (hv.imp id fun ⟨h1, h2⟩ => ⟨h1, h2, notMap⟩) resTy notMap stOk

/-- `barTgt_back` at a `CallFunc`: a compiled callee's or the direct builtin thunk's. -/
theorem barTgt_run (R0 : Reads) (gcG : GcGrows) (S : ProgStat P mabi row sigs) (r : RunStat R)
    (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g)
    (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (epo : EpochOpens R) (pwo : RetsOpen R) {c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat} {p : CPath}
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {t : List (Nat × Nat)} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms}
    (H : BarHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl) {f n : U32} (hop : cl.op = .CallFunc f n)
    (np : mach_verify.segprod.THUNK_APPLY_MFA_PACKED ≠ ok f) (named : n ≠ opt_verify.seg.NONE) {a : SymStep}
    (ha : ((P.X g).segs.val[ci.val]'H.hs).steps.val[y.2.2.1.step.val]? = some a) {op0 : U32} {imm0 : alloc.vec.Vec U64}
    {xs : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (BS : BarStep P g ci y.2.2.1.step.val cl a op0 imm0 xs ro) {kr : Nat} (hk : k.1 ≤ kr) (hin : InLen R.T.len kr)
    (trav : R.ATrav k0 (i + 1) (kr, 0)) {rowC : MachEv.AbiRow}
    (cb : CallContract.CallBack P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) (R.T.st kr))
    (mv : CallContract.RootsMove P.arch mabi P.prog rowC (movePc (R.T.st k.1) cl.pos.val) (R.T.st kr))
    (hv : (∃ v, LaneRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) .Term ((R.T.st kr).m.regs P.arch.retReg) v) ∨
      ((R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue ∧ ResNamed ar psT ps' step))
    (resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
      ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term)
    (notMap : ¬ (op = certcheck_mach.path_check.B_PRIM ∧ imm.val[0]? = some 11#u64))
    (stOk : BarStackOk P g cl.pos.val (R.T.st k.1)) :
    CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st kr) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
    (∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
      HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st kr) ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m) ∧
    (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q, bar.results.val = [q] →
      ∃ x, BeamcProofs.RouteB.Checker.MachInv.RegHolds st2 x q.val) :=
  barTgt_back R0 gcG S r x86 hg G B hmf frame epo pwo H (.inr ⟨f, n, hop, np⟩) (.inl ⟨f, hop⟩) named ha BS hk hin trav
    cb mv hv resTy notMap stOk

/-- **The target's half at the return of a call** (`CallTgt`: BAR-TGT), at one accepted run of the call's step, with the
prophecy of the returned word. `cb`: the machine back from the callee; `hv`: the returned word is a term's. -/
theorem callTgt_run (R0 : Reads) (gcG : GcGrows) (S : ProgStat P mabi row sigs) (r : RunStat R)
    (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g)
    (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (safeC : SafeCalls P g)
    (epo : EpochOpens R) (pwo : RetsOpen R) {c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat} {p : CPath}
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {t : List (Nat × Nat)} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {f n : U32}
    (H : CallHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl f n) {kr : Nat} (ret : R.Returns k kr) (trav : R.Trav g c k0 (i + 1) (kr, 0))
    (cb : CallContract.CallBack P.arch mabi P.prog row (movePc (R.T.st k.1) cl.pos.val) (R.T.st kr))
    (hretW : (∃ v : FullVal, LaneRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) .Term
        ((R.T.st kr).m.regs P.arch.retReg) v) ∨
      ((R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue ∧
        BeamcProofs.RouteB.Checker.CutUnwind.LocalCheck P g cl.pos.val))
    (stOk : BarStackOk P g cl.pos.val (R.T.st k.1)) :
    CallTgt (P.X g) eC (homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g) σs
      (R.T.st k.1) (R.T.st kr) pi ci ar0 w0 ((P.X g).segs.val[ci.val]'H.hs) y psT ps' ar st cur step ar2 st2 cur2 ∧
    ∃ RR HH, P.pw g k0 pi = pwOf (P.X g) RR HH ci pi ∧
      HH (i + 1) = MachEv.heapView (P.X g).arch (P.X g).prog (R.T.st kr) ∧
      RR ar0 w0 (i + 1) = Reads.ofState (seen (P.X g) (P.W g) ci (R.T.st kr) (restart ar2 st2 cur2)).m := by
  have hs := H.hs
  have F := S.fn g hg
  have I := F.table.inv ci hs
  have ne := F.table.noErr ci hs
  have fwd := F.fwd ci hs
  obtain ⟨eA, -, -, e4, e5, -⟩ := S.shared g hg
  have hA := H.path.2.1
  have ct := H.path.2.2.1
  have pre := F.grow i pi ci ar0 w0 y psT lits hA H.tgt
  have gEv : Grow (ar, st) (ar2, st2) := tgt_event_grow (barGrows gcG) H.event
  have hin0 : InLen R.T.len k.1 := fun m hm => by
    have h1 := ret.2.1
    have h2 := ret.2.2.2.2.2 (kr - 1) (by omega) m hm
    omega
  -- the source's row there gives one term
  obtain ⟨σ1, tr1, b, j, sb, ds, us, fail, tm, ps, rts, -, -, -, md, -, hpcs, hsb, hins, low, hstep, hxt, safe, -,
    hrets, tyd, -, ⟨arS0, psS0, wS0, hsS, preS, rowD⟩, -⟩ := call_vals R0 gcG hA H.tgt H.hpc hs H.iter H.event H.body
      H.facts H.noNew F.call.lk F.call.lf F.edge.stat I ne F.room pre H.call H.isCall H.direct F.call.small F.edge.wf F.edge.heap
      (by rw [eA]; exact (r.mem k.1 hin0).al8)
      (by
        have hm := r.mem k.1 hin0
        rw [eA]
        exact fun a h1 h2 y hy1 hy2 => hm.sep.2.2.2.2.2 y (Nat.le_trans h1 hy1) (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hy2 h2) hm.sep.1))
  have L := F.callees
  obtain ⟨cf, pcf, hcal, -⟩ := BeamcProofs.CertCheck.CallVals.call_lower low
  obtain ⟨hf', nt, -, rfl, -, -, -, -, sigr⟩ := L.fn f cf pcf hcal
  have ert : rts = [.Term] := (Option.some.inj (hrets.symm.trans sigr)).trans (S.rets f.val hf')
  subst ert
  obtain ⟨cret, hcret, onlyR⟩ := call_onlyR I ne H.call H.isCall H.direct
    (fun np nr h => Nat.le_of_eq (F.tie f np nr _ h hrets))
    (by obtain ⟨r0, h0, h1, -⟩ := F.rets _ _ _ H.call; exact ⟨r0, h0, h1⟩)
  have resTy : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ q ∈ bar.results.val, ∀ u,
      ar.nodes.val[q.val]? = some (.Val u) → (P.X g).f.val_types.val[u.val]? = some .Term := by
    intro bar hbar q hq u hu
    obtain ⟨-, res, h1, h2, -⟩ := tgt_bar_pend R0 gcG H.tgt hsS H.hpc hs fwd ct H.iter H.event H.facts2.2.2.1 preS
    rw [h2] at hbar
    cases Option.some.inj hbar
    have hm := rowD _ h1 q hq u (prefix_getElem? (gEv.1.trans preS) hu)
    generalize ds.val = l at tyd hm
    cases tyd with
    | cons h t' =>
      cases t'
      rw [List.mem_singleton.mp hm]
      exact h
  have named : n ≠ opt_verify.seg.NONE := safeC cl.pos.val f n (by
    simp only [MachEv.Prog.opAt, F.table.code, Option.bind_eq_bind, Option.bind_some]
    exact cl.atOp.trans (congrArg some H.isCall)) nt
  obtain ⟨-, a, ha⟩ := barrier_at H.iter
  obtain ⟨imm0, xs, ro, rets, arc, arc2, hk, hcc, hcr, gA, noNone⟩ :=
    direct_step I ne H.call H.isCall H.direct ha (G.chk ci hs)
  have hin : InLen R.T.len kr := fun m hm => by
    have h1 := ret.2.1
    have h2 := ret.2.2.2.2.2 (kr - 1) (by omega) m hm
    omega
  have hretN : (∃ v : FullVal, LaneRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) .Term
        ((R.T.st kr).m.regs P.arch.retReg) v) ∨
      ((R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue ∧ ResNamed ar psT ps' step) := by
    rcases hretW with h | ⟨hnv, hlc⟩
    · exact .inl h
    · cases fail with
      | none =>
        have hownF := (hstep rfl).1
        exact absurd hlc (BeamcProofs.RouteB.Checker.OwnCheck.not_localCheck_of_own ((I.ok _ cl H.call).pb.2) hownF
          (fun _ _ he => by rw [(I.ok _ cl H.call).op, H.isCall] at he; cases he))
      | some edge =>
        exact .inr ⟨hnv, (hxt edge rfl).2.1⟩
  have T := barTgt_run R0 gcG S r x86 hg G B hmf frame epo pwo H.toBarHere H.isCall (packed_ne H.direct) named ha
    ⟨hk, BeamcProofs.CertCheck.BarrierRow.collects_direct,
      .inl (by unfold mach_verify.segprod.B_CALL_DIRECT certcheck_mach.path_check.B_PRIM; decide),
      ⟨cl.pB, _, arc, arc2, cl.arA, rfl, hcc, hcr, gA⟩, noNone, cret, hcret, onlyR a ha⟩
    (by have := ret.2.1; omega) hin trav.1 cb (cb.rootsMove S.ret.row.collects) hretN resTy (by
      intro ⟨hopB, _⟩
      obtain ⟨est, -⟩ := barrier_at H.iter
      have ha' : (P.X g).segs.val[ci.val].steps.val[step.val]? = some a := by rw [est]; exact ha
      have eop := BeamcProofs.CertCheck.CutEndLabel.barrierEv_op H.iter ha' hk
      rw [← eop] at hopB
      have : mach_verify.segprod.B_CALL_DIRECT ≠ certcheck_mach.path_check.B_PRIM := by
        unfold mach_verify.segprod.B_CALL_DIRECT certcheck_mach.path_check.B_PRIM
        decide
      exact this hopB) stOk
  exact ⟨T.1, T.2.1⟩

/-- **`StepFacts.resume`**: what the walk after a call of a compiled function holds at the return, at every accepted run
of the call's step (normal return with `RetRepr`, or raised return with `theNonValue`). -/
theorem resume_run (R0 : Reads) (gcG : GcGrows) (S : ProgStat P mabi row sigs) (r : RunStat R)
    (x86 : P.arch = Arch.x86) {g : Nat} (hg : g < P.nfun) (G : MoveStat P g) (B : BifStat P g)
    (hmf : MfIn P.arch.csrs P.prog g (P.W g).mf) (frame : P.prog.frameSize g = (P.W g).mf.frame_size.val)
    (safeC : SafeCalls P g)
    (epo : EpochOpens R) (pwo : RetsOpen R) {c k0 i : Nat} {k : Nat × Nat} {π : Nat → Nat} {p : CPath}
    {eC : Nat → BitVec 64} {pin : EntryPin} {σs : State World} {pi ci : Usize} {ar0 : Arena} {w0 : U64}
    {t : List (Nat × Nat)} {y : WState} {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    {ar ar2 : Arena} {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor} {step op : U32}
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {cl : Call (P.W g).mf (P.W g).sigs (P.W g).atoms} {f n : U32}
    (H : CallHere P g c k0 π i p eC pin σs (R.T.st k.1) pi ci ar0 w0 t y psT ps' lits ar ar2 st st2 cur cur2 step op imm
      args cl f n) {ch : List Nat} {ct : Continuation} {kr : Nat} (ret : R.Returns k kr)
    (trav : R.Trav g c k0 (i + 1) (kr, 0))
    (back : TgtBack P mabi row ⟨g, c, ch, eC, pin, k0, k, movePc (R.T.st k.1) cl.pos.val, ct⟩ (R.T.st kr))
    {ts : List BeamcCore.Opt.ssa.ValType} {vs : List FullVal} (one : ts = [.Term])
    (hretW : RetRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) ((R.T.st kr).m.regs P.arch.retReg) ts vs ∨
      ((R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue ∧
        BeamcProofs.RouteB.Checker.CutUnwind.LocalCheck P g cl.pos.val))
    (stOk : BarStackOk P g cl.pos.val (R.T.st k.1)) :
    TgtRuns (P.X g) eC (homeCsr P.arch P.prog (R.T.st kr)) pin c (P.cm g k0) (P.ma g k0) (P.pw g k0) (P.W g)
      (push π i (p.choice i)) i σs (R.T.st k.1) (R.T.st kr) := by
  subst one
  have hw : (∃ v : FullVal, LaneRepr (MachEv.heapView P.arch P.prog (R.T.st kr)) .Term
      ((R.T.st kr).m.regs P.arch.retReg) v) ∨
      ((R.T.st kr).m.regs P.arch.retReg = MachEv.theNonValue ∧
        BeamcProofs.RouteB.Checker.CutUnwind.LocalCheck P g cl.pos.val) := by
    rcases hretW with repr | hnv
    · unfold RetRepr at repr
      cases repr with
      | cons h _ => exact .inl ⟨_, h⟩
    · exact .inr hnv
  intro pi' ci' ar1 w1 tr hr hpc hs y' psT' lits' arE stE curE stepE opE immE argsE psE arE2 stE2 curE2 ht hb hi hte fa2
  exact callTgt_run R0 gcG S r x86 hg G B hmf frame safeC epo pwo
    ⟨barHere_of_run R0 gcG (S.fn g hg).table H.toBarHere hr hpc hs ht hb hi hte fa2, H.isCall, H.direct⟩ ret trav
    back.2.1 hw stOk

end Run

end BeamcProofs.RouteB.Checker.BarTgtRun
