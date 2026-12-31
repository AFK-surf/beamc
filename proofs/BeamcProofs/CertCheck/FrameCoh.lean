import BeamcProofs.CertCheck.SegprodSound
import BeamcProofs.CertCheck.RegsIn
import BeamcProofs.CertCheck.SegprodLand
import BeamcProofs.RouteB.Checker.Walk

/-! # A frame op's step keeps the walk's coherence (SEGPROD, P4)

A `FrameEnter` / `FrameExit` step moves SP, which no segment write says: the producer tracks it
by its offset (`PinInv`), so the step's effect is `StepEffectPin`, not the `StepEffect` the walk's
step lemma (`Walk.cohAtP_iter`) asks. When the checker's state holds no node in SP or `ctx`, a
coherent valuation does not read them. Two named premises, side by side: `free`, no node of the state
after the step is in SP or `ctx`, and `nw`, no write of the step names either. The producer reads SP
and `ctx` as `SpEntry` / `Ctx` and never writes them; acceptance gives both (`RegsIn.regsIn_run`,
`RegRoles.checkMach_segWrites`), since `segprod::reg_roles` lists neither (`FreeAccepted`, `RolesFree`;
RULES.md FRAME-STEP-PIN):

* `StepEffectPin.pinned`: the step has the full `StepEffect` to the reads with SP / `ctx` put back;
* `CohAtP.congrReads`: coherence reads only the registers that hold a node, the flags, the memory;
* `CohAtP.unpin`: so coherence at the reads with SP / `ctx` put back is coherence at the machine's;
* `cohAtP_iterPin`: together, one iteration of the walk over a frame step.

For the `FrameExit` of a tail resolver call the walk reads the machine with the result in the
return register (`CutInv.seen`), so its effect is stated on reads (`exitWrites_effect`, from the
producer's `frame_exit_writes`) and on machine states with one kept register replaced
(`frameExit_set`). -/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.FrameCoh

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.SegprodSound (StepEffectPin XA CS ExitEntry exit_loop hcast_i64_small)
open BeamcProofs.RouteB.Checker.MachStepEffect (Writes)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.Sim.MachEv (Arch Abi Prog AbiTable)
open BeamcProofs.Sim (MachEvStep)

/-! ## SP and `ctx` put back -/

/-- The reads `R'` with registers `spR` and `ctxR` as in `R`. -/
def pinned (R R' : Reads) (spR ctxR : Nat) : Reads :=
  { R' with reg := fun r => if r = spR ∨ r = ctxR then R.reg r else R'.reg r }

theorem flagsW_congr {A : WArena} {E : WEnv} {R R1 R2 : Reads} {i : Nat} (h : FlagsW A E R i R1)
    (hf : R2.flags = R1.flags) (hx : R2.xflags = R1.xflags) (hm : R2.mulOverflow = R1.mulOverflow) :
    FlagsW A E R i R2 := by
  cases h with
  | cmp hn ha hb h1 h2 => exact .cmp hn ha hb (hf.trans h1) (hm.trans h2)
  | add hn ha hb h1 h2 h3 => exact .add hn ha hb (hf.trans h1) (hx.trans h2) (hm.trans h3)
  | mul hn ha hb h1 h2 h3 => exact .mul hn ha hb (hf.trans h1) (hx.trans h2) (hm.trans h3)
  | same hn h1 h2 h3 => exact .same hn (hf.trans h1) (hx.trans h2) (hm.trans h3)
  | clobber hn => exact .clobber hn

/-- **A frame step's effect with SP / `ctx` put back is a full `StepEffect`** (the step writes
neither). -/
theorem _root_.BeamcProofs.CertCheck.SegprodSound.StepEffectPin.pinned {A : WArena} {E : WEnv}
    {R R' : Reads} {ws : List SegWrite} {spR ctxR : Nat} (e : StepEffectPin A E R R' ws spR ctxR)
    (nw : ∀ r : U32, r.val = spR ∨ r.val = ctxR → NoWrite ws (.Reg r)) :
    StepEffect A E R (FrameCoh.pinned R R' spR ctxR) ws where
  regW r i hw ρ pv := by
    have hr : ¬ (r.val = spR ∨ r.val = ctxR) := fun h => by
      obtain ⟨k, hk, hl, -⟩ := hw
      exact nw r h _ (List.getElem_mem hk) hl
    show (if r.val = spR ∨ r.val = ctxR then R.reg r.val else R'.reg r.val) = _
    rw [if_neg hr]
    exact e.regW r i hw ρ pv
  regK r hn := by
    show (if r.val = spR ∨ r.val = ctxR then R.reg r.val else R'.reg r.val) = _
    by_cases hr : r.val = spR ∨ r.val = ctxR
    · rw [if_pos hr]
    · rw [if_neg hr]
      exact e.regK r (fun h => hr (.inl h)) (fun h => hr (.inr h)) hn
  flagsW i hw := flagsW_congr (e.flagsW i hw) rfl rfl rfl
  flagsK hn := e.flagsK hn
  mem ρ pv := e.mem ρ pv

variable {P : WEnv → Prop} {Zn Zn' : BeamcProofs.CertCheck.Region.Zones} {R R' R1 : Reads}
  {hv hv' : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
  {ma : BeamcProofs.SsaSym.W.Openings}
  {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
  {pin pin' : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}

/-- **Coherence reads only the registers that hold a node**, the flags and the memory. -/
theorem _root_.BeamcProofs.CertCheck.Walk.CohAtP.congrReads {a : Arena × MState}
    (c : CohAtP P Zn R hv cm ma vn pin lits a)
    (hr : ∀ r x, RegHolds a.2 r x → R1.reg r = R.reg r) (hf : R1.flagState = R.flagState)
    (hm : R1.mem = R.mem) : CohAtP P Zn R1 hv cm ma vn pin lits a := by
  obtain ⟨ba, bm, rb, lb, E, ρ, φ, hc, rest⟩ := c
  refine ⟨ba, bm, rb, lb, E, ρ, φ, ?_, rest⟩
  have h0 := hc.hm
  exact ⟨hc.pv, hc.fv,
    ⟨fun r x h => (hr r x h).trans (h0.regs r x h),
      fun h c => by rw [R1.condition_eq_all c, hf, ← R.condition_eq_all c]; exact h0.flags h c,
      by rw [hm]; exact h0.mem, h0.facts, h0.view⟩,
    hc.noOvf, hc.small, hc.mem8, hc.region, hc.memSpCtx⟩

/-- **From the reads with SP / `ctx` put back to the machine's own**: a state that holds no node in
SP or `ctx` is coherent at both. -/
theorem _root_.BeamcProofs.CertCheck.Walk.CohAtP.unpin {a : Arena × MState} {spR ctxR : Nat}
    (c : CohAtP P Zn (pinned R R' spR ctxR) hv cm ma vn pin lits a)
    (free : BeamcProofs.CertCheck.RegsIn.RegsIn (fun r => r ≠ spR ∧ r ≠ ctxR) a.2) :
    CohAtP P Zn R' hv cm ma vn pin lits a := by
  refine CohAtP.congrReads c (fun r y hy => ?_) rfl rfl
  obtain ⟨h1, h2⟩ := free r y hy
  show R'.reg r = (if r = spR ∨ r = ctxR then R.reg r else R'.reg r)
  rw [if_neg (fun h => h.elim h1 h2)]

/-- **One iteration of the walk over a frame step**: the step's premises (`StepPrem`) at the reads
with SP / `ctx` put back, and a state after it that holds no node in SP or `ctx` (`free`), keep the coherent valuation at the machine's own reads. -/
theorem cohAtP_iterPin (hP : FrameStable P) {s : opt_verify.seg.Segment} {choices : Slice U32}
    {x x' : BeamcProofs.RouteB.Checker.Walk.WState} {stp : opt_verify.seg.SymStep}
    (h : BeamcProofs.RouteB.Checker.Walk.Iter s choices x x') {spR ctxR : Nat}
    (p : BeamcProofs.RouteB.Checker.Walk.StepPrem Zn Zn' R (pinned R R' spR ctxR) hv hv' ma pin pin'
      vn lits s x x' stp P) (fa : Facts x'.1)
    (cmp : BeamcProofs.CertCheck.TermCmpSubst.CmpWrites (wArena x.1)
        (alloc.vec.Vec.deref stp.writes).val →
      BeamcProofs.CertCheck.TermCmpSubst.CmpAt cm R x.2.1)
    (free : BeamcProofs.CertCheck.RegsIn.RegsIn (fun r => r ≠ spR ∧ r ≠ ctxR) x'.2.1)
    (c : CohAtP P Zn R hv cm ma vn pin lits (x.1, x.2.1)) :
    CohAtP P Zn' R' hv' cm ma vn pin' lits (x'.1, x'.2.1) :=
  CohAtP.unpin (BeamcProofs.RouteB.Checker.Walk.cohAtP_iter hP h p fa cmp c) free

/-! ## The `FrameExit`'s writes -/

/-- What a `FrameExit frame` does to the reads (`sv` the function's saved CSRs, `spw` the SP word
before it): each saved CSR reloaded from its slot, every register but SP kept, the memory kept.
The flags are left out: the step clobbers them. -/
structure ExitReads (sv : List U32) (frame : Nat) (spw : BitVec 64) (spR : Nat) (R R' : Reads) :
    Prop where
  room : 8 * sv.length ≤ frame
  reload : ∀ j (hj : j < sv.length), R'.reg sv[j].val =
    R.mem.read64 (spw + BitVec.ofNat 64 (frame - 8 * (sv.length - j)))
  keep : ∀ r, r ≠ spR → r ∉ sv.map (·.val) → R'.reg r = R.reg r
  mem : R'.mem = R.mem

/-- **The producer's frame-exit writes are the `FrameExit`'s effect** (`e2_frameExit`'s register
half, on reads; also the `Float` a tail resolver call pushes for its `FrameExit`): the flags
clobber, then one reload per saved CSR. The writes name saved CSRs only. -/
theorem exitWrites_effect {mf : BeamcCore.Mach.mach.PhysMachFunction} {ar ar' : XA} {frame : U32}
    {sp : I64} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.frame_exit_writes mf ar sp (UScalar.hcast .I64 frame) = ok (ws, ar'))
    {E : WEnv} {ρ : Nat → BitVec 64} {T : XA} (c : CS E ρ T)
    (pre : ar'.nodes.val <+: T.nodes.val) (no : ar'.overflow = false) {spR : Nat} (ctxR : Nat)
    {sv : alloc.vec.Vec U32} (hsv : mach_verify.segprod.saved_csrs mf = ok sv)
    (x : ExitReads sv.val frame.val (E.spEntry + sp.bv) spR R R') :
    StepEffectPin (wArena T) E R R' ws.val spR ctxR ∧
      ∀ r : U32, r.val ∉ sv.val.map (·.val) → NoWrite ws.val (.Reg r) := by
  unfold mach_verify.segprod.frame_exit_writes at h
  obtain ⟨sv', hsv', h⟩ := (bind_eq_ok _ _ _).mp h
  rw [hsv] at hsv'
  obtain rfl := Result.ok_injective hsv'
  obtain ⟨n, hn, h⟩ := (bind_eq_ok _ _ _).mp h
  try simp only [mach_verify.segprod.flags_none, bind_ok] at h
  obtain ⟨ws0, hws0, hl⟩ := (bind_eq_ok _ _ _).mp h
  have h0 : ws0.val = [{ loc := .Flags, val := opt_verify.seg.NONE }] := by
    rw [BeamcProofs.Ssa.push_ok _ _ _ hws0]; simp
  have hroom := x.room
  have hfb : frame.val ≤ 4294967295 := by scalar_tac
  have hfv : (UScalar.hcast .I64 frame).val = (frame.val : Int) := hcast_i64_small (by omega)
  have hnv : n.val = (sv.val.length : Int) := by
    have e := (Result.ok_injective hn).symm; subst e
    have hl0 : (alloc.vec.Vec.len sv).val = sv.val.length := by simp
    exact (hcast_i64_small (by omega)).trans (by rw [hl0])
  obtain ⟨-, hlen, hz, hall⟩ := exit_loop hfv hnv hroom h0 hl
  -- every write past the first is a reload of a saved CSR
  have entry : ∀ k (hk : k < ws.val.length), 0 < k →
      ∃ j, ∃ hj : j < sv.val.length, k = j + 1 ∧ ws.val[k].loc = .Reg sv.val[j] ∧
        Writes (wArena T) E R ws.val[k].val
          (R.mem.read64 (E.spEntry + sp.bv + BitVec.ofNat 64 (frame.val - 8 * (sv.val.length - j)))) := by
    intro k hk hpos
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨hs, hloc, hw⟩ := hall j hk
    exact ⟨j, hs, rfl, hloc, hw E ρ T c pre no R⟩
  have w0 : ∀ hk : 0 < ws.val.length, ws.val[0] = { loc := .Flags, val := opt_verify.seg.NONE } := by
    intro hk; rw [List.getElem?_eq_getElem hk] at hz; exact Option.some.inj hz
  have hpos : 0 < ws.val.length := by omega
  have names : ∀ r : U32, r.val ∉ sv.val.map (·.val) → NoWrite ws.val (.Reg r) := by
    intro r hr w hw hl'
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · rw [w0 hk] at hl'; cases hl'
    · obtain ⟨j, hj, rfl, hloc, -⟩ := entry k hk kp
      rw [hloc] at hl'
      cases hl'
      exact hr (List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, names⟩
  · -- regW
    intro r i hw ρ' pv'
    obtain ⟨k, hk, hl', hv', -, -⟩ := hw
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · rw [w0 hk] at hl'; cases hl'
    obtain ⟨j, hj, rfl, hloc, W⟩ := entry k hk kp
    rw [hloc] at hl'
    cases hl'
    rw [← hv', W.eval pv']
    exact x.reload j hj
  · -- regK
    intro r hr1 _ hnw
    refine x.keep r.val hr1 fun hm => ?_
    obtain ⟨j, hj, hjv⟩ := List.mem_iff_getElem.mp hm
    simp only [List.length_map] at hj
    simp only [List.getElem_map] at hjv
    obtain ⟨hs, hloc, -⟩ := hall j (by omega)
    have e : sv.val[j] = r := UScalar.eq_of_val_eq hjv
    exact hnw _ (List.getElem_mem (show j + 1 < ws.val.length by omega)) (by rw [hloc, e])
  · -- flagsW: the flags write is `NONE`
    intro i hw
    obtain ⟨k, hk, hl', hv', hne, -⟩ := hw
    rcases Nat.eq_zero_or_pos k with rfl | kp
    · rw [w0 hk] at hv'
      exact absurd (hv' ▸ BeamcProofs.CertCheck.SegprodSound.seg_none_val) hne
    · obtain ⟨j, hj, rfl, hloc, -⟩ := entry k hk kp
      rw [hloc] at hl'; cases hl'
  · -- flagsK: the flags are written
    intro hnw
    exact absurd (by rw [w0 hpos]) (hnw _ (List.getElem_mem hpos))
  · -- memory: no memory write
    intro ρ' _
    have hmw : memW ws.val = [] := by
      unfold memW
      rw [List.filterMap_eq_nil_iff]
      intro w hw
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
      rcases Nat.eq_zero_or_pos k with rfl | kp
      · rw [w0 hk]
      · obtain ⟨j, hj, rfl, hloc, -⟩ := entry k hk kp
        simp only [hloc]
    refine ⟨[], by simp [hmw], by simp [hmw], ?_⟩
    simp [hmw, x.mem]

/-! ## The machine's `FrameExit`, one kept register replaced -/

variable {W : Type} {abi : Abi} {prog : Prog} {tbl : AbiTable W} {runtime : BeamcProofs.Spec.Runtime W}

/-- **A `FrameExit` step's reads, the same word `v` in a kept register `r0` before and after**
(x86; `r0` neither SP nor a saved CSR). With `r0` the return register and `v` the resolver's
result, these are the reads `CutInv.seen` gives at a tail resolver's `FrameExit`. The memory, the
process and the world stay, so `ctx` words read before the step are those after it. -/
theorem frameExit_set {s s' : BeamcProofs.Sim.MachEv.State W} {tr : BeamcProofs.Spec.Trace}
    {f : U32} (h : MachEvStep Arch.x86 abi prog tbl runtime s tr s')
    (hop : prog.opAt s.func s.m.pc = some (.FrameExit f)) {sv : List U32}
    (hsv : prog.saved Arch.x86 s.func = sv.map (·.val)) (room : 8 * sv.length ≤ f.val)
    {r0 : Nat} (h0 : r0 ≠ Arch.x86.spReg) (h1 : r0 ∉ sv.map (·.val)) (v : BitVec 64) :
    ExitReads sv f.val (s.m.regs Arch.x86.spReg) Arch.x86.spReg
        (Reads.ofState (s.m.set r0 v)) (Reads.ofState (s'.m.set r0 v)) ∧
      s'.m.mem = s.m.mem ∧ s'.proc = s.proc ∧ s'.m.regs r0 = s.m.regs r0 := by
  have ne : ∀ (m : BeamcProofs.Sim.MState) r, r ≠ r0 → (m.set r0 v).regs r = m.regs r :=
    fun m r hr => Function.update_of_ne hr _ _
  have eq : ∀ m : BeamcProofs.Sim.MState, (m.set r0 v).regs r0 = v :=
    fun m => Function.update_self _ _ _
  have mk : ∀ m' : BeamcProofs.Sim.MState,
      (∀ j (hj : j < sv.length), m'.regs sv[j].val = s.m.mem.read64
        (s.m.regs Arch.x86.spReg + BitVec.ofNat 64 (f.val - 8 * (sv.length - j)))) →
      (∀ r, r ≠ Arch.x86.spReg → r ∉ sv.map (·.val) → m'.regs r = s.m.regs r) →
      m'.mem = s.m.mem →
      ExitReads sv f.val (s.m.regs Arch.x86.spReg) Arch.x86.spReg
        (Reads.ofState (s.m.set r0 v)) (Reads.ofState (m'.set r0 v)) := by
    intro m' hrel hkeep hmem
    refine ⟨room, fun j hj => ?_, fun r hr1 hr2 => ?_, hmem⟩
    · have hjr : sv[j].val ≠ r0 := fun e => h1 (e ▸ List.mem_map.mpr ⟨_, List.getElem_mem hj, rfl⟩)
      show (m'.set r0 v).regs sv[j].val = s.m.mem.read64 _
      rw [ne _ _ hjr]
      exact hrel j hj
    · show (m'.set r0 v).regs r = (s.m.set r0 v).regs r
      by_cases hr : r = r0
      · rw [hr, eq, eq]
      · rw [ne _ _ hr, ne _ _ hr]
        exact hkeep r hr1 hr2
  cases h with
  | localOp _ hfun st _ =>
    exfalso
    refine BeamcProofs.RouteB.E2.machStep_not_frame st (frame := f) (.inr ?_)
    rw [Prog.opAt, hfun] at hop
    exact hop
  | rtCall _ hc _ _ =>
    unfold AbiTable.calleeAt at hc; rw [hop] at hc; simp at hc
  | callFunc _ h2 => rw [hop] at h2; cases h2
  | callInd _ h2 => rw [hop] at h2; cases h2
  | ret _ h2 => rw [hop] at h2; cases h2
  | retTop _ h2 => rw [hop] at h2; cases h2
  | tailFunc _ h2 => rw [hop] at h2; cases h2
  | tailInd _ h2 => rw [hop] at h2; cases h2
  | xret _ h2 => rw [hop] at h2; cases h2
  | xretTop _ h2 => rw [hop] at h2; cases h2
  | callXret _ h2 => rw [hop] at h2; cases h2
  | frameNop _ h2 hz =>
    rcases h2 with h2 | h2 <;> rw [hop] at h2 <;> cases h2
    -- a zero frame saves no register
    refine ⟨mk _ (fun j hj => absurd hj (by omega)) (fun r _ _ => rfl) rfl, rfl, rfl, rfl⟩
  | frameEnter _ h2 _ _ _ => rw [hop] at h2; cases h2
  | frameExit _ h2 _ post =>
    rw [hop] at h2; cases h2
    rw [hsv] at post
    obtain ⟨-, rld, -, hk, hmem, -⟩ := post
    refine ⟨mk _ (fun j hj => ?_) (fun r hr1 hr2 => hk r hr1 hr2 (fun lr slot hlr => ?_)) hmem,
      hmem, rfl, hk r0 h0 h1 (fun lr slot hlr => ?_)⟩
    · have := rld j (by simpa using hj)
      simpa [Arch.x86] using this
    · simp [Arch.x86] at hlr
    · simp [Arch.x86] at hlr
  | trap _ h2 => rw [hop] at h2; cases h2
  | jumpTable _ h2 => rw [hop] at h2; cases h2

end BeamcProofs.CertCheck.FrameCoh
