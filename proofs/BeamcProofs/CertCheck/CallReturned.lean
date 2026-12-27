import BeamcProofs.RouteB.E2.ApplyMfaProd
import BeamcProofs.CertCheck.BarRetReg
import BeamcProofs.CertCheck.BifReturn
import BeamcProofs.CertCheck.EventStep
import BeamcProofs.CertCheck.SrcRaised
import BeamcProofs.CertCheck.TailFirst
import BeamcProofs.RouteB.E2.Barrier
import BeamcProofs.RouteB.E2.RtRow

/-!
# The src part of the invariant when a paired call has returned (SRC-RET, PW-VAL, SRC-TAIL-LEFT; LV)

`srcPart_barrier` asks, at every path and register, how the call returned. Every path of one machine state stops
its silent source run in the same state `σ1` (`sil_det`, P2), so one fact answers it, `CallBack`: the source's step
from `σ1` to one `σ'`, and that every register holding a result of the barrier represents the source's value of it.

* `srcPart_barrier_back`: `SrcPart` after the barrier, with the run's own prophecy `pwOf`, from `CallEnd`
  (`CallBack`, or `CallRaised`: `SrcRaised.srcPart_barrier_raised`);
* `callBack_callBif`, `callBack_tailBif`: `CallBack` at a builtin's call that came back with a value
  (`BifReturn.BifBack`), at a `CallBif` row and at a `TailCallBif`. `held`: a register holding a result holds the
  returned word (`BarRetReg.result_ret`: it is the call's one return register).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts ValUniq)
open BeamcProofs.CertCheck.PendPin (Pend PendFree PendVal ValAt)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.SubstState (Below)
open BeamcProofs.CertCheck.RetWord (pwOf pwVal_at pwVal_place wordAt not_pend_of_reg)
open BeamcProofs.CertCheck.ResVal (ResVal)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env EnvTyped valLane valType valTypeCode)
open BeamcProofs.SsaSym.Ext (ResVia Quiet AtBarrier RowsAt)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim (HeapView LaneRepr)

variable {World : Type}

/-- **A paired `GetException` has returned**: the source landed with its three values, and each result of the barrier
is at a place (a register or a `ctx` word) whose word represents its destination's value. -/
def ExcRow (X : CutCtx World) (A : WArena) (hv' : HeapView) (R' : Reads) (st2 : certcheck_mach.MState)
    (res : List Std.U32) (ins : BeamcCore.Opt.ssa.SsaInstr) (σ1 σ' : State World) : Prop :=
  ∃ vs, ExcLand X ins σ1 σ' vs ∧ ∀ (j : Nat) d r v, (verifierDestinations ins)[j]? = some d → res[j]? = some r →
    vs[j]? = some v → ∃ t p y, X.f.val_types.val[d.val]? = some t ∧ BeamcProofs.CertCheck.BarPlace.Has A st2 p r.val ∧
      LaneRepr hv' t (wordAt X R' p) y ∧ SameVal X d y v

/-- **A paired call has returned**: the source stepped from the row at `σ1` to `σ'`, and a register that holds a
result `r` of the barrier (`res`) after it represents, in the machine's heap view `hv'`, the source's value of it.
`row`: a call with a next row; `tail`: a `LeftTerm`, where the source waits (`σ' = σ1`: its step is owed until
the target's `Return`).
Only for a call that **returned normally**: one that raised to a block of the function is `CallRaised`; one that
raised out of it has no such `σ'` (TAIL-BIF-RAISE, CC_COVER). `A`: the walk's nodes after the barrier, which a `ctx`
word's address is read in (`ExcRow`). -/
structure CallBack (X : CutCtx World) (A : WArena) (hv' : HeapView) (R' : Reads) (st2 : certcheck_mach.MState)
    (res : List Std.U32) (σ1 σ' : State World) : Prop where
  row : ∀ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) ins key, X.f.blocks.val[b]? = some sb →
    sb.instrs.val[k]? = some ins → certcheck_mach.path_check.barrier_key ins = ok (some key) →
    σ1.frame.point.pc = blockPc X.f X.base b + k →
    (SrcRet X.runtime X.code X.entry ins σ1 σ' ∧
      ∀ d r, (∀ a b c e, ins ≠ .Send a b c e) → verifierDestinations ins = [d] → res = [r] →
        ∀ q, RegHolds st2 q r.val → ∃ t v, X.f.val_types.val[d.val]? = some t ∧
          σ'.frame.regs (slot X.entry d) = some v ∧ LaneRepr hv' t (R'.reg q) v) ∨
      ExcRow X A hv' R' st2 res ins σ1 σ'
  /-- A `Send`'s answer is its message and a builtin's is a value: both are terms. -/
  term : ∀ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) ins, X.f.blocks.val[b]? = some sb →
    sb.instrs.val[k]? = some ins → σ1.frame.point.pc = blockPc X.f X.base b + k →
    (∃ a b c e, ins = .Send a b c e) ∨ (∃ d m fn xs t, ins = .CallBif d m fn xs t) →
    ∀ r, res = [r] → ∀ q, RegHolds st2 q r.val → R'.reg q ≠ BeamcProofs.Sim.MachEv.theNonValue
  not_mapGet : ∀ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) ds pa t,
    X.f.blocks.val[b]? = some sb → sb.instrs.val[k]? = some (.Prim ds .MapGetElements pa (some t)) →
    σ1.frame.point.pc = blockPc X.f X.base b + k → False
  tail : ∀ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock), X.f.blocks.val[b]? = some sb →
    BeamcProofs.SsaSym.Ext.LeftTerm sb.term → σ1.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length →
    BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' ∧
      σ'.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length ∧ SrcLeaves X σ' fun v =>
      ∀ r, res = [r] → ∀ q, RegHolds st2 q r.val → LaneRepr hv' .Term (R'.reg q) v

/-- **A paired call has raised** (U1): the source's `CallBif` left by its exception edge, from `σ1` to `σ'`, and a
register that holds the call's result after it has `THE_NON_VALUE`. -/
structure CallRaised (X : CutCtx World) (R' : Reads) (st2 : certcheck_mach.MState) (res : List Std.U32)
    (σ1 σ' : State World) : Prop where
  row : RaisedStep X σ1 σ'
  word : ∀ r, res = [r] → ∀ q, RegHolds st2 q r.val → R'.reg q = BeamcProofs.Sim.MachEv.theNonValue

/-- **A paired `MapPut*` (or `GetException`) returned via `ExcRow`**, without needing a register holding its result. -/
def CallExc (X : CutCtx World) (A : WArena) (hv' : HeapView) (R' : Reads) (st2 : certcheck_mach.MState)
    (res : List Std.U32) (σ1 σ' : State World) : Prop :=
  ∃ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (ins : BeamcCore.Opt.ssa.SsaInstr)
    (key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
    X.f.blocks.val[b]? = some sb ∧
    sb.instrs.val[k]? = some ins ∧
    certcheck_mach.path_check.barrier_key ins = ok (some key) ∧
    σ1.frame.point.pc = blockPc X.f X.base b + k ∧
    ExcRow X A hv' R' st2 res ins σ1 σ' ∧
    (∀ ds pa t, ins ≠ .Prim ds .MapGetElements pa (some t))

/-- **How a paired call ended** at the row that has it: it came back or raised to a block of the function (with a
register holding a single result), or it returned via `ExcRow` (without needing a register holding its result). -/
def CallEnd (X : CutCtx World) (A : WArena) (hv' : HeapView) (R' : Reads) (st2 : certcheck_mach.MState)
    (res : List Std.U32) (σ1 σ' : State World) : Prop :=
  ((CallBack X A hv' R' st2 res σ1 σ' ∨ CallRaised X R' st2 res σ1 σ') ∧
    ∀ r, res = [r] → ∃ q, RegHolds st2 q r.val) ∨
  CallExc X A hv' R' st2 res σ1 σ'

/-- **A held result's pin after the barrier is a register's word.** -/
theorem barPin_held {ps' : certcheck_mach.path_check.P}
    {st2 : certcheck_mach.MState} {npin fz : Nat → Option (BitVec 64)}
    {R' : Reads} {r : Std.U32} (np : ¬ Pend ps' r.val)
    (held : ∃ q, RegHolds st2 q r.val) :
    ∃ q, RegHolds st2 q r.val ∧ barPin ps' npin fz st2 R' r.val = some (R'.reg q) :=
  ⟨_, Classical.choose_spec held, by unfold barPin; rw [if_neg np, dif_pos held]⟩

/-- It represents what the call's register does (`LeftWord`). -/
theorem leftWord_of_row {ps' : certcheck_mach.path_check.P}
    {st2 : certcheck_mach.MState} {npin fz : Nat → Option (BitVec 64)}
    {R' : Reads} {hv' : HeapView} {r : Std.U32} {v : FullVal} (np : ¬ Pend ps' r.val)
    (held : ∃ q, RegHolds st2 q r.val)
    (row : ∀ q, RegHolds st2 q r.val → LaneRepr hv' .Term (R'.reg q) v) :
    LeftWord hv' (barPin ps' npin fz st2 R') r v := by
  obtain ⟨q, hq, hpin⟩ := barPin_held (npin := npin) (fz := fz) (R' := R') np held
  exact ⟨_, hpin, row q hq⟩

set_option maxHeartbeats 1000000 in
/-- **`SrcPart` across a paired barrier whose call has ended.** `run`, `stop`: the source's silent run to the
row, one for every path; `back`: how the call ended there, back with a value or raised (`CallEnd`); `one`: a register
holds the result of a call with one. -/
theorem srcPart_barrier_back (R0 : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : SegFwd X.segs.val[ci.val]) {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (fa2 : Facts ar2) (uq : ValUniq ar2) (ba : Below (ar, st)) (pfB : PendFree psT psT.lits (ar, st))
    (pf' : PendFree ps' ps'.lits (ar2, st2))
    -- the prophecy, read off the target's run
    {RR : BeamcCore.Opt.ssa_sym.sym.Arena → Std.U64 → Nat → Reads} {H : Nat → HeapView}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {σs σ1 σ' : State World}
    {rv : Std.U32 → FullVal → Prop}
    (src : SrcPart X c σs pi ci ar0 w0 psT vn (pwOf X RR H ci pi ar0 w0) y.2.1.epoch.val rv)
    -- the target's valuation before the step
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {Vw : HeapView → Prop}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {npin fz : Nat → Option (BitVec 64)}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnv X entryCsr pin ma Vw y psT) Zn RT hv cm ma vn npin
      psT.lits (y.1, y.2.1)) (fa : Facts ar) (lk : X.LinkOk) (lf : X.LitFacts)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (termL : ∀ w v, LaneRepr hv .Term w v → valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    -- the pending results are pinned to the prophecy's words
    (pp : BeamcProofs.CertCheck.PendPin.PendPinned (pwOf X RR H ci pi ar0 w0).word ar psT npin)
    -- the call
    {trs : BeamcProofs.Spec.Trace} (run : ResVia (Quiet X.f X.base X.m) X.runtime X.code σs trs σ1)
    (stop : AtBarrier X.f X.base σ1)
    (back : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
      CallEnd X (wArena ar2) (H (i + 1)) (RR ar0 w0 (i + 1)) st2 bar.results.val σ1 σ')
    -- a path on which the row raised, at a call that returned
    (off : RaisedOff X) (small : X.f.blocks.val.length < 2 ^ 32) :
    SrcPart X c σ' pi ci ar0 w0 ps' (excVn psT ps' npin vn) (pwOf X RR H ci pi ar0 w0) st2.epoch.val
        (LeftWord (H (i + 1)) (barPin ps' npin fz st2 (RR ar0 w0 (i + 1)))) ∨
      SrcOff X pi ci ar0 w0 ps' st2.epoch.val (barPin ps' npin fz st2 (RR ar0 w0 (i + 1))) := by
  have no2 : ar2.overflow = false := fa2.2.2.1
  obtain ⟨vals, ar1, res, terms, hv, L1, hfin, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
  obtain ⟨bar0, hbar0⟩ : ∃ bar, ps'.bars.val[psT.bars.val.length]? = some bar := by
    rw [hbars]; exact ⟨_, List.getElem?_concat_length⟩
  have B := back bar0 hbar0
  have hbar0_eq : bar0 = { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [hbars] at hbar0
    exact Option.some.inj (hbar0.symm.trans List.getElem?_concat_length)
  have gF := finishBarrier_grow gcG.2 hfin
  have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gF no2
  have ht_copy := ht
  unfold TgtAt at ht
  obtain ⟨_, _, _, w1, ar3, st0, env, rd, ar4, br, bf, tr, al_t, -, -, hpr, -, -, hw⟩ := ht
  have ht := ht_copy
  have hbr_eq : psT.bar_res = br := by
    have := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
    simpa [startP] using this
  have hbr_eq' : ps'.bar_res = psT.bar_res := BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte
  have no4 : ar4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
    (walkRun_grow R0 gcG (barGrows gcG) ((hw.iter hi).event hte) (.inl rfl)) no2
  have resV_ar : ResVal psT ar := BeamcProofs.CertCheck.ResVal.resVal_run R0 gcG (hw.iter hi)
    (.inr fun _ h => by cases h)
    (BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP env rd lits bf br tr al_t) rfl hpr no4)
  have notPend_res : ∀ r ∈ bar0.results.val, ¬ Pend ps' r.val := by
    intro r hr hp
    rw [hbar0_eq] at hr
    obtain ⟨e', he', hnb, u, hu, hur⟩ := hp
    rw [hbr_eq'] at he'
    have hstep_ne : e'.1 ≠ step := by
      have hmem : { step, op, imm, args, results := res, epoch := st.epoch } ∈ ps'.bars.val := by
        rw [hbars]; simp
      exact fun h => hnb _ hmem h.symm
    rcases L1.2.2.2 r hr with hmem_v | hnew
    · rcases hv with hnil | ⟨e, he, hes, hev⟩
      · rw [hnil] at hmem_v; cases hmem_v
      · rw [← hev] at hmem_v
        have hdisj := BeamcProofs.CertCheck.PairedVal.paired_results_disj hpr no4
          e (by rw [← hbr_eq]; exact he) e' (by rw [← hbr_eq]; exact he') r hmem_v
          (by have := UScalar.eq_of_val_eq hur; rw [← this]; exact hu)
        exact hstep_ne (by rw [← hdisj, hes])
    · obtain ⟨hge, -⟩ := hnew no1
      have hlt : u.val < ar.nodes.val.length := by
        rcases resV_ar e' he' u hu with ⟨k, hk⟩ | ⟨j, hj⟩
        · exact (List.getElem?_eq_some_iff.mp hk).1
        · exact (List.getElem?_eq_some_iff.mp hj).1
      omega
  rcases B with ⟨B, one⟩ | B
  swap
  · -- returned via `ExcRow` (`GetException` / `MapPutAssoc` / `MapPutExact`): `one` is never needed
    obtain ⟨bE, kE, sbE, insE, keyE, hEb, hEk, hEkey, hEpc, hEexc, hEnmg⟩ := B
    refine srcPart_barrier R0 gcG hA ht hpc hsg sf ct hi hte no2 src coh fa lk lf al nnv termL stat
      ?_ ?_ ?_
    · -- cannot be a `TailCallBif`
      intro arS0 psS0 wS0 _ _ x' b' sb bu fr z arm ts ar' ps1 w' _ h2 hk hbif _ _ _ Es σ2 tr2 _ _ _ _ _ _
        run2 _ at2
      obtain ⟨rfl, -⟩ := sil_det run run2 stop
        ⟨b', sb, h2.hsb, .inr ⟨by rw [at2.pc, hk], hbif⟩⟩
      exfalso
      have hlt := (List.getElem?_eq_some_iff.mp hEk).1
      obtain ⟨eb, h⟩ := pos_uniq hEb h2.hsb (Nat.le_of_lt hlt) (Nat.le_refl _) (hEpc.symm.trans (by rw [at2.pc, hk]))
      subst eb
      omega
    · -- the row
      intro Es b' sb z σ2 tr2 run2 _ at2 hsb _ ins key hins hkey hna
      obtain ⟨rfl, -⟩ := sil_det run run2 stop (at2.atRow hsb hins hkey hna)
      have hlt := (List.getElem?_eq_some_iff.mp hEk).1
      obtain ⟨rfl, rfl⟩ := pos_uniq hEb hsb (Nat.le_of_lt hlt)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hEpc.symm.trans at2.pc)
      obtain rfl := Option.some.inj (hEk.symm.trans hins)
      obtain ⟨vs, L, vals⟩ := hEexc
      refine .inr ⟨vs, L, fun bar hbar j d r v hd hr hv hp hnp hva => ?_⟩
      obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hbar)
      obtain ⟨t, q, w, ht', hh, rep, sv⟩ := vals j d r v hd hr hv
      exact ⟨w, pwVal_place hpc hsg ht hi hte fa2 uq ba pfB (regs := fun _ => some w) hp hnp hva hh
        ⟨t, w, ht', rfl, rep⟩, sv⟩
    · -- cannot be a raised row (except `MapGetElements` with failure edge, excluded by `hEnmg`)
      intro arS0 psS0 wS0 hs hpx x' b' sb bu fr z σ2 tr2 Es h1 h2 hrais hn run2 at2
      obtain ⟨ins, key, hins, hkey⟩ := raisedAt_row h2 hrais
      have hrc := raised_callBif (hpc := hpc) (hpx := hpx) hA hs h1 h2 hrais
      have hna : BeamcProofs.SsaSym.Ext.addSub ins = false := by
        rcases hrc with ⟨d, m, fn, xs, t, hcb⟩ | ⟨ds, pa, t, hpr⟩
        · obtain rfl := Option.some.inj (hins.symm.trans hcb); rfl
        · obtain rfl := Option.some.inj (hins.symm.trans hpr); rfl
      obtain ⟨rfl, -⟩ := sil_det run run2 stop (at2.atRow h2.hsb hins hkey hna)
      obtain ⟨rfl, rfl⟩ := pos_uniq hEb h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hEk).1)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hEpc.symm.trans at2.pc)
      obtain rfl := Option.some.inj (hEk.symm.trans hins)
      rcases hrc with ⟨d, m, fn, xs, t, hcb⟩ | ⟨ds, pa, t, hpr⟩
      · exfalso
        obtain ⟨vs, L, -⟩ := hEexc
        obtain ⟨⟨_, _, _, _, he, -⟩, -⟩ := L
        cases he.symm.trans (Option.some.inj (hEk.symm.trans hcb))
      · exact absurd (Option.some.inj (hins.symm.trans hpr)) (hEnmg ds pa t)
  rcases B with B | B
  swap
  · -- the call raised
    refine srcPart_barrier_raised R0 gcG hA ht hpc hsg sf ct hi hte no2 src coh fa lk lf al nnv termL stat small run stop
      B.row fun bar r hbar hr => ?_
    obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hbar)
    obtain ⟨q, hq, hpin⟩ := barPin_held (npin := npin) (fz := fz) (R' := RR ar0 w0 (i + 1))
      (notPend_res r (by rw [hr]; simp)) (one r hr)
    rw [hpin, B.word r hr q hq]
  refine srcPart_barrier R0 gcG hA ht hpc hsg sf ct hi hte no2 src coh fa lk lf al nnv termL stat
    ?_ ?_ ?_
  · -- a `TailCallBif`
    intro arS0 psS0 wS0 _ _ x' b' sb bu fr z arm ts ar' ps1 w' _ h2 hk hbif _ _ _ Es σ2 tr2 _ _ _ _ _ _
      run2 _ at2
    obtain ⟨rfl, -⟩ := sil_det run run2 stop
      ⟨b', sb, h2.hsb, .inr ⟨by rw [at2.pc, hk], hbif⟩⟩
    obtain ⟨h4, hp, h3⟩ := B.tail b' sb h2.hsb hbif (by rw [at2.pc, hk])
    refine ⟨h4, hp, h3.imp fun v h5 bar r hbar hr => ?_⟩
    obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hbar)
    exact leftWord_of_row (notPend_res r (by rw [hr]; simp))
      (one r hr) (h5 r hr)
  · -- a row
    intro Es b' sb z σ2 tr2 run2 _ at2 hsb _ ins key hins hkey hna
    obtain ⟨rfl, -⟩ := sil_det run run2 stop (at2.atRow hsb hins hkey hna)
    rcases B.row b' _ sb ins key hsb hins hkey at2.pc with ⟨h3, h4⟩ | ⟨vs, L, vals⟩
    swap
    · -- a `GetException`
      refine .inr ⟨vs, L, fun bar hbar j d r v hd hr hv hp hnp hva => ?_⟩
      obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hbar)
      obtain ⟨t, q, w, ht', hh, rep, sv⟩ := vals j d r v hd hr hv
      exact ⟨w, pwVal_place hpc hsg ht hi hte fa2 uq ba pfB (regs := fun _ => some w) hp hnp hva hh
        ⟨t, w, ht', rfl, rep⟩, sv⟩
    refine .inl ⟨h3, fun d r ns hd hbar hp hnp hv => ?_⟩
    obtain ⟨bar, hbar, hr⟩ := hbar
    obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hbar)
    exact pwVal_at hpc hsg ht hi hte fa2 uq ba pfB hp hnp hv (one r hr)
      (h4 d r ns hd hr)
  · -- a raised row
    intro arS0 psS0 wS0 hs hpx x' b' sb bu fr z σ2 tr2 Es h1 h2 hrais hn run2 at2
    obtain ⟨ins, key, hins, hkey⟩ := raisedAt_row h2 hrais
    obtain ⟨d, m, fn, xs, t, hcb⟩ := (raised_callBif (hpc := hpc) (hpx := hpx) hA hs h1 h2 hrais).resolve_right
      fun ⟨ds, pa, t, hpr⟩ => by
        obtain rfl := Option.some.inj (hins.symm.trans hpr)
        obtain ⟨rfl, -⟩ := sil_det run run2 stop (at2.atRow h2.hsb hins hkey rfl)
        exact B.not_mapGet b' _ sb ds pa t h2.hsb hpr at2.pc
    have hna : BeamcProofs.SsaSym.Ext.addSub ins = false := by
      obtain rfl := Option.some.inj (hins.symm.trans hcb)
      rfl
    obtain ⟨rfl, -⟩ := sil_det run run2 stop (at2.atRow h2.hsb hins hkey hna)
    refine off hA ht hpc hsg hi hte _ (fun bar r hbar hr => ?_) arS0 psS0 wS0 hs hpx x' b' sb bu fr z h1 h2 hrais hn
      (fun ds pa t hpr => by rw [hcb] at hpr; cases hpr)
    obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hbar)
    obtain ⟨q, hq, hpin⟩ := barPin_held (npin := npin) (fz := fz) (R' := RR ar0 w0 (i + 1))
      (notPend_res r (by rw [hr]; simp)) (one r hr)
    exact ⟨_, hpin, B.term b' _ sb _ h2.hsb hcb at2.pc (.inr ⟨d, m, fn, xs, _, rfl⟩) r hr q hq⟩

/-! ## A builtin's call -/

section
variable {X : CutCtx World} {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}

/-- **`CallBack` at a row with one term destination** that came back with a value. `held`: a register that holds a result
holds the returned word. -/
theorem callBack_row {A : WArena} {hv' : HeapView} {R' : Reads} {st2 : certcheck_mach.MState} {res : List Std.U32}
    {σ1 σ' : State World} (hb : X.f.blocks.val[b]? = some sb)
    (pc : σ1.frame.point.pc = blockPc X.f X.base b + k) {ins : BeamcCore.Opt.ssa.SsaInstr}
    (hk : sb.instrs.val[k]? = some ins) {dst : BeamcCore.Opt.ssa.ValId} (one : verifierDestinations ins = [dst])
    (term : X.f.val_types.val[dst.val]? = some .Term) {ret : BitVec 64}
    (held : ∀ r, res = [r] → ∀ q, RegHolds st2 q r.val → R'.reg q = ret)
    (land : SrcRet X.runtime X.code X.entry ins σ1 σ')
    (repr : ∃ v, σ'.frame.regs (slot X.entry dst) = some v ∧ LaneRepr hv' .Term ret v)
    (notMapGet : ∀ ds pa t, ins ≠ .Prim ds .MapGetElements pa (some t) := by intro _ _ _ e; cases e) :
    CallBack X A hv' R' st2 res σ1 σ' := by
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  refine ⟨fun b' k' sb' ins key hb' hins _ pc' => ?_,
    fun b' k' sb' ins hb' hins pc' _ r hr q hq hnv => by
      obtain ⟨v, -, h2⟩ := repr
      rw [held r hr q hq] at hnv
      rw [hnv] at h2
      exact BeamcProofs.Sim.FullRepr.not_theNonValue h2,
    fun b' k' sb' ds pa t hb' hins pc' => by
      obtain ⟨rfl, rfl⟩ := pos_uniq hb hb' (Nat.le_of_lt hlt)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (pc.symm.trans pc')
      exact notMapGet ds pa t (Option.some.inj (hk.symm.trans hins)),
    fun b' sb' hb' _ pc' => ?_⟩
  · obtain ⟨rfl, rfl⟩ := pos_uniq hb hb' (Nat.le_of_lt hlt)
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (pc.symm.trans pc')
    obtain rfl := Option.some.inj (hk.symm.trans hins)
    refine .inl ⟨land, fun d r _ hd hr q hq => ?_⟩
    obtain rfl : dst = d := by simpa using one.symm.trans hd
    obtain ⟨v, h1, h2⟩ := repr
    exact ⟨.Term, v, term, h1, by rw [held r hr q hq]; exact h2⟩
  · exfalso
    obtain ⟨rfl, h⟩ := pos_uniq hb hb' (Nat.le_of_lt hlt) (Nat.le_refl _) (pc.symm.trans pc')
    omega

/-- **`CallBack` at a `GetException` row** that came back (`back`). -/
theorem callBack_exc {A : WArena} {hv' : HeapView} {R' : Reads} {st2 : certcheck_mach.MState} {res : List Std.U32}
    {σ1 σ' : State World} (hb : X.f.blocks.val[b]? = some sb)
    (pc : σ1.frame.point.pc = blockPc X.f X.base b + k) {ins : BeamcCore.Opt.ssa.SsaInstr}
    (hk : sb.instrs.val[k]? = some ins) (back : ExcRow X A hv' R' st2 res ins σ1 σ') :
    CallBack X A hv' R' st2 res σ1 σ' := by
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  refine ⟨fun b' k' sb' ins' key hb' hins _ pc' => ?_, fun b' k' sb' ins' hb' hins pc' ho => ?_,
    (fun b' k' sb' ds pa t hb' hins pc' => by
      obtain ⟨rfl, rfl⟩ := pos_uniq hb hb' (Nat.le_of_lt hlt)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (pc.symm.trans pc')
      obtain rfl := Option.some.inj (hk.symm.trans hins)
      obtain ⟨_, L, -⟩ := back
      obtain ⟨_, _, _, _, e, hnm⟩ := L.exc
      cases e
      cases hnm rfl),
    fun b' sb' hb' _ pc' => ?_⟩
  · obtain ⟨rfl, rfl⟩ := pos_uniq hb hb' (Nat.le_of_lt hlt)
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (pc.symm.trans pc')
    obtain rfl := Option.some.inj (hk.symm.trans hins)
    exact .inr back
  · obtain ⟨rfl, rfl⟩ := pos_uniq hb hb' (Nat.le_of_lt hlt)
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (pc.symm.trans pc')
    obtain rfl := Option.some.inj (hk.symm.trans hins)
    obtain ⟨_, L, -⟩ := back
    obtain ⟨_, _, _, _, e, -⟩ := L.exc
    rw [e] at ho
    rcases ho with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;> cases h
  · exfalso
    obtain ⟨rfl, h⟩ := pos_uniq hb hb' (Nat.le_of_lt hlt) (Nat.le_refl _) (pc.symm.trans pc')
    omega

/-- **`CallBack` at a `CallBif` row** that came back with a value: from `BifReturn.callBif_both`'s conclusion.
`term`: the destination is a `Term` (`SameArgs.callBif_types`, from `wf`'s acceptance); `held`: a register that holds a result holds the returned word. -/
theorem callBack_callBif {A : WArena} {hv' : HeapView} {R' : Reads} {st2 : certcheck_mach.MState} {res : List Std.U32}
    {σ1 σ' : State World} (hb : X.f.blocks.val[b]? = some sb)
    (pc : σ1.frame.point.pc = blockPc X.f X.base b + k) {dst : BeamcCore.Opt.ssa.ValId} {m fn : Std.U32}
    {args : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {edge : Option BeamcCore.Opt.ssa.BlockId} (hk : sb.instrs.val[k]? = some (.CallBif dst m fn args edge))
    (term : X.f.val_types.val[dst.val]? = some .Term) {ret : BitVec 64}
    (held : ∀ r, res = [r] → ∀ q, RegHolds st2 q r.val → R'.reg q = ret)
    (land : SrcRet X.runtime X.code X.entry (.CallBif dst m fn args edge) σ1 σ')
    (repr : ∃ v, σ'.frame.regs (slot X.entry dst) = some v ∧ LaneRepr hv' .Term ret v) :
    CallBack X A hv' R' st2 res σ1 σ' :=
  callBack_row hb pc hk rfl term held land repr

/-- **`CallBack` at a `TailCallBif`** that came back with a value: from `BifReturn.tailBif_both`'s conclusion. -/
theorem callBack_tailBif {A : WArena} {hv' : HeapView} {R' : Reads} {st2 : certcheck_mach.MState} {res : List Std.U32}
    {σ1 : State World} (hb : X.f.blocks.val[b]? = some sb)
    (pc : σ1.frame.point.pc = blockPc X.f X.base b + sb.instrs.val.length) {ret : BitVec 64}
    (held : ∀ r, res = [r] → ∀ q, RegHolds st2 q r.val → R'.reg q = ret)
    (gone : ∃ v, SrcGone X σ1 v ∧ BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1 ∧
      LaneRepr hv' .Term ret v) :
    CallBack X A hv' R' st2 res σ1 σ1 := by
  refine ⟨fun b' k' sb' ins key hb' hins _ pc' => ?_,
    fun b' k' sb' ins hb' hins pc' => by
      have hlt := (List.getElem?_eq_some_iff.mp hins).1
      obtain ⟨rfl, h⟩ := pos_uniq hb hb' (Nat.le_refl _) (Nat.le_of_lt hlt) (pc.symm.trans pc')
      omega,
    fun b' k' sb' ds pa t hb' hins pc' => by
      have hlt := (List.getElem?_eq_some_iff.mp hins).1
      obtain ⟨rfl, h⟩ := pos_uniq hb hb' (Nat.le_refl _) (Nat.le_of_lt hlt) (pc.symm.trans pc')
      omega,
    fun b' sb' _ _ pc' => ?_⟩
  · exfalso
    have hlt := (List.getElem?_eq_some_iff.mp hins).1
    obtain ⟨rfl, h⟩ := pos_uniq hb hb' (Nat.le_refl _) (Nat.le_of_lt hlt) (pc.symm.trans pc')
    omega
  · obtain ⟨v, h1, h2, h3⟩ := gone
    exact ⟨h2, pc', .inl ⟨v, h1, fun r hr q hq => by rw [held r hr q hq]; exact h3⟩⟩

end

/-- **A direct builtin call's step** gives a value to the call's return register only (`onlyR` below). -/
theorem onlyRet_bifDirect {p : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {pos : Std.Usize} {s : Std.I64}
    {kind : opt_verify.seg.StepKind} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (h : mach_verify.segprod.call_bif_direct p mf atoms ar pos s = ok (.Ok (.Step kind ws), ar')) :
    BarRetReg.OnlyRets [UScalar.cast .U32 p.ri.cret] ws.val := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, ws', _, _, _, hcc, _, _, e⟩ :=
    BeamcProofs.RouteB.E2.call_bif_direct_ok h
  cases e
  exact BarRetReg.callClobbers_onlyRets hcc

/-- **The non-tail packed resolver's step** gives a value to the first return register only. -/
theorem onlyRet_applyMfa {p p' : mach_verify.segprod.Prod} {mf : BeamcCore.Mach.mach.PhysMachFunction}
    {sigs : Slice (Std.U32 × Std.U32)} {atoms : Slice String} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {pos : Std.Usize} {sp sp' : Std.I64} {start : Std.Usize} {on_path on' : alloc.vec.Vec Std.U32}
    {first prev first' prev' : Std.U32} {sub sub' : alloc.vec.Vec mach_verify.segprod.Task}
    {func k0 op : Std.U32} {imm : alloc.vec.Vec Std.U64} {args : alloc.vec.Vec Std.U32}
    {roots : alloc.vec.Vec opt_verify.seg.Loc} {ws : alloc.vec.Vec opt_verify.seg.Write}
    (hf : mach_verify.segprod.THUNK_APPLY_MFA_PACKED = ok func)
    (h : mach_verify.segprod.one_op p mf sigs atoms ar (.CallFunc func k0) pos sp start on_path first prev sub =
      ok (.Ok (.Step (.Barrier op imm args roots) ws), p', ar', sp', on', first', prev', sub')) :
    ∃ r0, p.ri.rets.val[0]? = some r0 ∧ BarRetReg.OnlyRets [UScalar.cast .U32 r0] ws.val := by
  obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, ⟨_, r0, _, rs, -, hr0, hrs, hcc⟩, -, -⟩ :=
    BeamcProofs.RouteB.E2.one_op_applyMfaPacked_barrier hf h
  exact ⟨r0, hr0, hrs ▸ BarRetReg.callClobbers_onlyRets hcc⟩

/-- **A tail resolver's barrier step** gives a value to the first return register only (`tail_barrier`, P4). -/
theorem onlyRet_tailMfa {mf : BeamcCore.Mach.mach.PhysMachFunction} {sigs : Slice (Std.U32 × Std.U32)}
    {atoms : Slice String} {p0 : mach_verify.segprod.Prod} {steps : List opt_verify.seg.SymStep}
    {arF : BeamcCore.Opt.ssa_sym.sym.Arena}
    {C : Nat → Option (BeamcProofs.CertCheck.SegprodTrace.Call mf sigs atoms)}
    (I : BeamcProofs.CertCheck.SegprodTrace.Inv mf sigs atoms p0 steps arF C)
    {c : BeamcProofs.CertCheck.SegprodTrace.Call mf sigs atoms} (hc : C c.pB.steps.val.length = some c)
    (ht : BeamcProofs.CertCheck.SegprodTrace.TailCall c) :
    ∃ a r0, steps[c.pB.steps.val.length]? = some a ∧ c.pB.ri.rets.val[0]? = some r0 ∧
      BarRetReg.OnlyRets [UScalar.cast .U32 r0] a.writes.val := by
  obtain ⟨a, _, _, _, _, r0, _, _, ha, -, -, hr0, hws⟩ :=
    BeamcProofs.CertCheck.SegprodTrace.tail_barrier I hc ht
  exact ⟨a, r0, ha, hr0, BarRetReg.callClobbers_onlyRets hws⟩

/-- **After a tail resolver's barrier the walk reads the answer in the return register** (`held_of_onlyRet`'s `hret`):
the machine still has a builtin's in `x_regs[0]` (`tailResult`, `seen`). After the non-tail resolver the machine has it
there itself (`E2.xret_tail`). -/
theorem seen_tailRet {X : CutCtx World} {W : SegCalls} {ci : Std.Usize}
    {σt : BeamcProofs.Sim.MachEv.State World} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {c : BeamcProofs.CertCheck.SegprodTrace.Call W.mf W.sigs W.atoms} (hc : W.C ci y.2.2.1.step.val = some c)
    (tl : TailRes W c) (past : c.pB.steps.val.length < y.2.2.1.step.val) :
    (Reads.ofState (seen X W ci σt y).m).reg X.arch.retReg = tailResult X σt := by
  have h : TailStep W ci y := ⟨c, hc, tl, past⟩
  unfold seen
  rw [if_pos h]
  simp [resultIn, Reads.ofState, BeamcProofs.Sim.MState.set]

/-- **`held`, from the call's writes**: a call with one return register `cret` (`onlyR`). -/
theorem held_of_onlyRet (R : Reads) {s : opt_verify.seg.Segment} {ar1 ar2 arA : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 stA stN st3 : certcheck_mach.MState} {step : Std.U32} {results terms : Slice Std.U32}
    {stp : opt_verify.seg.SymStep} {ws : alloc.vec.Vec SegWrite}
    {c : alloc.vec.Vec (Std.U32 × Std.U8 × Std.U32)} {v : alloc.vec.Vec Std.U32} {cret : Std.U32}
    (run : BeamcProofs.CertCheck.FinishBarrierRun.FinishRun s ar1 st step results terms ar2 st2 stp ws c arA stA
      stN v st3)
    (onlyR : BarRetReg.OnlyRets [cret] stp.writes.val) (no2 : ar2.overflow = false) (ba : Below (ar1, st))
    (sm : ar1.nodes.val.length ≤ 4294967295) {res : List Std.U32}
    (new : ∀ r ∈ res, r.val < ar1.nodes.val.length ∧ ∀ q, ¬ RegHolds st q r.val) {R' : Reads} {ret : BitVec 64}
    (hret : R'.reg cret.val = ret) : ∀ r, res = [r] → ∀ q, RegHolds st2 q r.val → R'.reg q = ret := by
  intro r hr q hq
  obtain ⟨h1, h2⟩ := new r (by rw [hr]; exact List.mem_singleton_self _)
  obtain ⟨q', hq', rfl⟩ := BarRetReg.result_ret R run onlyR no2 ba sm (h2 q) h1 hq
  rw [List.mem_singleton.mp hq']
  exact hret

end BeamcProofs.CertCheck.CutWalk
