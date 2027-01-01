import BeamcProofs.RouteB.E2.ApplyMfaProd
import BeamcProofs.CertCheck.BarRetReg
import BeamcProofs.CertCheck.BifReturn
import BeamcProofs.CertCheck.EventStep
import BeamcProofs.CertCheck.SrcRaised
import BeamcProofs.CertCheck.RaisedOff
import BeamcProofs.CertCheck.TailFirst
import BeamcProofs.RouteB.E2.Barrier
import BeamcProofs.RouteB.E2.RtRow
import BeamcProofs.CertCheck.NoFresh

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
      ∀ d r, verifierDestinations ins = [d] → res = [r] →
        ∀ q, RegHolds st2 q r.val → ∃ t v, X.f.val_types.val[d.val]? = some t ∧
          σ'.frame.regs (slot X.entry d) = some v ∧ LaneRepr hv' t (R'.reg q) v) ∨
      ExcRow X A hv' R' st2 res ins σ1 σ'
  /-- A builtin's answer is a value, a term. -/
  term : ∀ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) ins, X.f.blocks.val[b]? = some sb →
    sb.instrs.val[k]? = some ins → σ1.frame.point.pc = blockPc X.f X.base b + k →
    (∃ d m fn xs t, ins = .CallBif d m fn xs t) →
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

/-- **A paired branch-only `MapGetElements` (`fl = some t`) ended**: either hit (`flag = 1`, `vs` bound to `ds`,
`Next`), or miss (`flag = 0`, jump to `(t, 0)` with 0 params). -/
def CallMapGet (X : CutCtx World) (A : WArena) (hv' : HeapView) (R' : Reads) (st2 : certcheck_mach.MState)
    (res : List Std.U32) (σ1 σ' : State World) : Prop :=
  ∃ (b k : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
    (pa : alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (t : BeamcCore.Opt.ssa.BlockId)
    (key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
    (flag : Std.U32),
    X.f.blocks.val[b]? = some sb ∧
    sb.instrs.val[k]? = some (.Prim ds .MapGetElements pa (some t)) ∧
    certcheck_mach.path_check.barrier_key (.Prim ds .MapGetElements pa (some t)) = ok (some key) ∧
    σ1.frame.point.pc = blockPc X.f X.base b + k ∧
    res[0]? = some flag ∧
    (∃ kf, A[flag.val]? = some (.Fresh kf)) ∧
    (∀ d ∈ ds.val, X.f.val_types.val[d.val]? = some .Term) ∧
    ((∃ vs,
      σ'.currentModule = σ1.currentModule ∧
      σ'.frame.point.pc = σ1.frame.point.pc + 1 ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' ∧
      ds.val.length = vs.length ∧
      σ'.frame.regs = BeamcProofs.SsaSym.Ext.writesOf X.entry ds.val vs σ1.frame.regs ∧
      (∀ q, RegHolds st2 q flag.val → R'.reg q = BitVec.ofNat 64 1) ∧
      (∃ q, RegHolds st2 q flag.val) ∧
      (∀ j d r v, ds.val[j]? = some d → res[j + 1]? = some r → vs[j]? = some v →
        ∃ p, X.f.val_types.val[d.val]? = some .Term ∧ BeamcProofs.CertCheck.BarPlace.Has A st2 p r.val ∧
          LaneRepr hv' .Term (wordAt X R' p) v)) ∨
    (σ'.currentModule = σ1.currentModule ∧
      σ'.frame.point.pc = blockPc X.f X.base t.val ∧
      σ'.frame.regs = σ1.frame.regs ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ' ∧
      (∃ sbT, X.f.blocks.val[t.val]? = some sbT ∧ sbT.params.val = []) ∧
      (∀ q, RegHolds st2 q flag.val → R'.reg q = BitVec.ofNat 64 0) ∧
      (∃ q, RegHolds st2 q flag.val)))

/-- **How a paired call ended** at the row that has it: it came back or raised to a block of the function (with a
register holding a single result), or it returned via `ExcRow` (without needing a register holding its result),
or it is a branch-only `MapGetElements` (`CallMapGet`). -/
def CallEnd (X : CutCtx World) (A : WArena) (hv' : HeapView) (R' : Reads) (st2 : certcheck_mach.MState)
    (res : List Std.U32) (σ1 σ' : State World) : Prop :=
  ((CallBack X A hv' R' st2 res σ1 σ' ∨ CallRaised X R' st2 res σ1 σ') ∧
    ∀ r, res = [r] → ∃ q, RegHolds st2 q r.val) ∨
  CallExc X A hv' R' st2 res σ1 σ' ∨
  CallMapGet X A hv' R' st2 res σ1 σ'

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

private theorem pair_barrier_op_cr {f : BeamcCore.Opt.ssa.SsaFunction} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {px : BeamcCore.Opt.certfmt.PathExt} {ps ps' : certcheck_mach.path_check.P}
    {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {work work' : Std.U64} {res : alloc.vec.Vec Std.U32}
    (h : certcheck_mach.path_check.pair_barrier ar f px ps key work = ok (some res, ar', ps', work')) :
    ∃ bar, ps.bars.val[ps.next_bar.val]? = some bar ∧ bar.op = key.1 ∧ bar.imm.val = key.2.1.val := by
  obtain ⟨kop, kimm, kvs⟩ := key
  unfold certcheck_mach.path_check.pair_barrier at h
  simp only [uncurry_apply_pair] at h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  obtain ⟨⟨ts, ss⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨bar, hbarIdx, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨blt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hbarIdx
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  split at h
  · cases Result.ok_injective h
  rename_i opEq
  obtain ⟨bimm, himm, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  split at h
  · cases Result.ok_injective h
  rename_i immNe
  exact ⟨_, List.getElem?_eq_getElem blt, UScalar.eq_of_val_eq (by simpa using opEq),
    BeamcProofs.RouteB.Checker.Rule6Args.imm_eq_of_ne_false himm immNe⟩

private theorem src_row_mapGet_some_len {ar ar' ara arb : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {px : BeamcCore.Opt.certfmt.PathExt}
    {ps ps' ps1 : certcheck_mach.path_check.P} {b k : Std.Usize} {w w' w1 : Std.U64}
    {sb : BeamcCore.Opt.ssa.SsaBlock} {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {pa0 : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {t : BeamcCore.Opt.ssa.BlockId}
    {uses : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {args2 : alloc.vec.Vec Std.U32}
    {s3 : BeamcCore.Opt.ssa_sym.ssa.InstrSym} {key} {r : alloc.vec.Vec Std.U32} {ar3}
    (h : certcheck_mach.path_check.src_row ar f px ps b k false w = ok (.Next, ar', ps', w'))
    (hsb : f.blocks.val[b.val]? = some sb)
    (hins : sb.instrs.val[k.val]? = some (.Prim ds .MapGetElements pa0 (some t)))
    (hu : BeamcCore.CertCheck.ssa.verify.instr_uses (.Prim ds .MapGetElements pa0 (some t))
      (alloc.vec.Vec.new BeamcCore.Opt.ssa.ValId) = ok uses)
    (hsy : certcheck_mach.path_check.syms ar f ps uses.deref = ok (args2, ara))
    (hsym : certcheck_mach.path_check.instr_sym ara f (.Prim ds .MapGetElements pa0 (some t)) args2.deref = ok (s3, arb))
    (hk1b : s3.kind = .Raising ∨ s3.kind = .Effect)
    (hkey : certcheck_mach.path_check.barrier_key (.Prim ds .MapGetElements pa0 (some t)) = ok (some key))
    (hpb : certcheck_mach.path_check.pair_barrier arb f px ps key w = ok (some r, ar3, ps1, w1))
    (hexit : s3.exit = some t)
    (htne : (t : Std.U32) ≠ ssa_sym.sym.NONE) :
    r.val.length = s3.defs.val.length + 1 := by
  unfold certcheck_mach.path_check.src_row at h
  obtain ⟨blk0, hb_ok, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt_b, hb_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb_ok
  have hsb' : blk0 = sb := by
    rw [List.getElem?_eq_getElem hlt_b] at hsb; exact hb_eq.trans (Option.some.inj hsb)
  subst hsb'
  obtain ⟨ins0, hi_ok, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨hlt_i, hi_eq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi_ok
  have hins' : ins0 = .Prim ds .MapGetElements pa0 (some t) := by
    rw [List.getElem?_eq_getElem hlt_i] at hins; exact hi_eq.trans (Option.some.inj hins)
  subst hins'
  rw [hu, Std.bind_ok] at h
  dsimp only at h
  obtain ⟨⟨args1, ar1⟩, hsy1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hsy.symm.trans hsy1))
  cases hov1 : ara.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov1 h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov1 h
  obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hb1t : b1
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb1t h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hb1t h
  obtain ⟨b2, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases hb2t : b2
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb2t h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hb2t h
  obtain ⟨⟨s3', arb'⟩, hsym1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hsym.symm.trans hsym1))
  cases hov2 : arb.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov2 h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov2 h
  obtain ⟨k1, hk1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hk1_eq : k1 = s3.kind := by
    rcases BeamcProofs.SsaSym.Ext.arith_kind_cases hk1 with h' | ⟨-, has, -⟩
    · exact h'
    · simp [BeamcProofs.SsaSym.Ext.addSub] at has
  rw [hk1_eq] at h
  rcases hk1b with hk1e | hk1e <;> (rw [hk1e] at h; dsimp only at h)
  · -- Raising
    obtain ⟨handler, hhh, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨bt, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hbt : bt
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hbt h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hbt h
    simp only [hkey, Std.bind_ok, hpb, Std.bind_ok] at h
    cases hov3 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    simp only [Std.bind_ok, ↓reduceIte] at h
    obtain ⟨b4, hb4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hb4t : b4 = true := by
      unfold certcheck_mach.path_check.is_prim_branch_only at hb4
      have hk1' : key.1 = certcheck_mach.path_check.B_PRIM := by
        unfold certcheck_mach.path_check.barrier_key at hkey
        simp only [Std.bind_ok] at hkey
        obtain ⟨b0, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        split at h1
        · obtain ⟨o, -, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
          cases o with
          | none => cases Result.ok_injective h2
          | some pk =>
            obtain ⟨v, -, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
            have hpk := Option.some.inj (Result.ok_injective h3)
            rw [← hpk]
        · cases Result.ok_injective h1
      rw [if_pos hk1'] at hb4
      have hh' : handler = t := by
        unfold certcheck_mach.path_check.exit_block at hhh
        rw [hexit] at hhh
        exact (Result.ok_injective hhh).symm
      rw [hh'] at hb4
      have := Result.ok_injective hb4
      rw [this.symm]
      simp [htne]
    replace h := BeamcProofs.SsaSym.Ext.iteB_t hb4t h
    unfold certcheck_mach.path_check.prim_bo_row at h
    obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if (r.deref.len != i2) = true then _ else _) = _ at h
    cases hlr : (r.deref.len != i2)
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr h) (fun h => by have := Result.ok_injective h; cases this)
    have hrv : r.val.length = i2.val := by
      have : r.deref.len = i2 := by simpa [bne] using hlr
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.len] using congrArg (·.val) this
    have hi2v : i2.val = s3.defs.val.length + 1 := by
      have := UScalar.add_equiv s3.defs.deref.len 1#usize
      rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.deref, alloc.vec.Vec.len] using this.2.1
    omega
  · -- Effect
    obtain ⟨handler, hhh, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨bt, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hbt : bt
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hbt h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hbt h
    simp only [hkey, Std.bind_ok, hpb, Std.bind_ok] at h
    cases hov3 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    simp only [Std.bind_ok, ↓reduceIte] at h
    obtain ⟨b4, hb4, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have hb4t : b4 = true := by
      unfold certcheck_mach.path_check.is_prim_branch_only at hb4
      have hk1' : key.1 = certcheck_mach.path_check.B_PRIM := by
        unfold certcheck_mach.path_check.barrier_key at hkey
        simp only [Std.bind_ok] at hkey
        obtain ⟨b0, -, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hkey
        split at h1
        · obtain ⟨o, -, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
          cases o with
          | none => cases Result.ok_injective h2
          | some pk =>
            obtain ⟨v, -, h3⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
            have hpk := Option.some.inj (Result.ok_injective h3)
            rw [← hpk]
        · cases Result.ok_injective h1
      rw [if_pos hk1'] at hb4
      have hh' : handler = t := by
        unfold certcheck_mach.path_check.exit_block at hhh
        rw [hexit] at hhh
        exact (Result.ok_injective hhh).symm
      rw [hh'] at hb4
      have := Result.ok_injective hb4
      rw [this.symm]
      simp [htne]
    replace h := BeamcProofs.SsaSym.Ext.iteB_t hb4t h
    unfold certcheck_mach.path_check.prim_bo_row at h
    obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if (r.deref.len != i2) = true then _ else _) = _ at h
    cases hlr : (r.deref.len != i2)
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr h) (fun h => by have := Result.ok_injective h; cases this)
    have hrv : r.val.length = i2.val := by
      have : r.deref.len = i2 := by simpa [bne] using hlr
      simpa [alloc.vec.Vec.deref, alloc.vec.Vec.len] using congrArg (·.val) this
    have hi2v : i2.val = s3.defs.val.length + 1 := by
      have := UScalar.add_equiv s3.defs.deref.len 1#usize
      rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.deref, alloc.vec.Vec.len] using this.2.1
    omega

/-- `prim_bo_row` returning `RowOut.Next` (`takes = false`): result length is `defs.len + 1`,
`next_dec` is bumped, `env` binds `defs[d] := res[d + 1]`, and `ar'.overflow = false`. -/
private theorem prim_bo_row_next_facts {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)} {res : Slice Std.U32}
    {handler : Std.U32} {work w' : Std.U64}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs res handler false work =
      ok (.Next, ar', ps', w')) :
    res.val.length = defs.val.length + 1 ∧ ar'.overflow = false ∧
      ∃ nd, BeamcProofs.SsaSym.Ext.Binds { ps with next_dec := nd } ps' (defs.val.map (·.1)) (res.val.drop 1) ∧
        ps'.decided = ps.decided ∧ ps'.readable = ps.readable ∧ ps'.next_pair = ps.next_pair ∧
        ps'.next_bar = ps.next_bar ∧ ps'.bars = ps.bars := by
  unfold certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hi2v : i2.val = defs.val.length + 1 := by
    have := UScalar.add_equiv defs.len 1#usize
    rw [hi2] at this; simp at this; simpa using this.2.1
  change (if (res.len != i2) = true then _ else _) = _ at h
  cases hlr : (res.len != i2)
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr h) (fun h => by have := Result.ok_injective h; cases this)
  have hlen : res.val.length = defs.val.length + 1 := by
    have : res.len = i2 := by simpa [bne] using hlr
    have hv := congrArg (·.val) this
    simp at hv; omega
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hlr h
  obtain ⟨⟨zero, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨raised, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (if ar2.overflow = true then _ else _) = _ at h
  cases hov2 : ar2.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov2 h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov2 h
  obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases o with
  | none => exact absurd (Result.ok_injective h) (by simp)
  | some x =>
    obtain ⟨nd, hps1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
    obtain ⟨bc, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hbc : bc
    case false => exact absurd (BeamcProofs.SsaSym.Ext.iteB_f hbc h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_t hbc h
    obtain ⟨⟨just, ar3, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar3.overflow = true then _ else _) = _ at h
    cases hov3 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    cases hjt : just
    case false => exact absurd (BeamcProofs.SsaSym.Ext.iteB_f hjt h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_t hjt h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨ps2, hl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    have hbinds : BeamcProofs.SsaSym.Ext.Binds ps1 ps2 (defs.val.map (·.1)) (res.val.drop 1) := by
      unfold certcheck_mach.path_check.prim_bo_row_loop at hl
      refine BeamcProofs.SsaSym.Ext.binds_of_loop _ (fun st rr hs => ?_) hl
      rcases st with ⟨p1, d1⟩
      unfold certcheck_mach.path_check.prim_bo_row_loop.body at hs
      dsimp only at hs
      by_cases hlt : d1 < defs.len
      · rw [if_pos hlt] at hs
        have hltv : d1.val < defs.val.length := by simpa using hlt
        obtain ⟨i1, hi1, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        have hi1v : i1.val = d1.val + 1 := by
          have := UScalar.add_equiv d1 1#usize
          rw [hi1] at this; simp at this; exact this.2.1
        obtain ⟨rval, hrval, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨⟨vi, _⟩, hdef, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨i3, hi3, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        obtain ⟨⟨_, back⟩, hidx, hs⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hs
        cases Result.ok_injective hs
        obtain ⟨hr_lt, hr_eq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hrval
        obtain ⟨hd_lt, hd_eq⟩ := BeamcProofs.Ssa.sidx_ok _ _ _ hdef
        have hr1 : d1.val < (res.val.drop 1).length := by simp; omega
        refine ⟨by simp; omega, hr1, hi1v, ?_, rfl⟩
        simp only [List.getElem_map]
        have hrv : rval = (res.val.drop 1)[d1.val]'hr1 := by
          rw [List.getElem_drop]
          simpa [hi1v, Nat.add_comm] using hr_eq
        have hvi : vi = (defs.val[d1.val]'hd_lt).1 := by
          simpa using congrArg (·.1) hd_eq
        rw [← hrv, ← hvi]
        exact BeamcProofs.SsaSym.Ext.envOf_index_mut _ hi3 hidx
      · rw [if_neg hlt] at hs
        cases Result.ok_injective hs
        exact ⟨rfl, by simp only [List.length_map]; have h' : ¬ (d1.val < defs.val.length) := hlt; omega⟩
    have hshape := hbinds.2
    rw [hps1] at hbinds hshape
    exact ⟨hlen, by simpa using hov3, nd, hbinds,
      by rw [hshape], by rw [hshape], by rw [hshape], by rw [hshape], by rw [hshape]⟩

/-- `prim_bo_row` returning `RowOut.Left` (`takes = true`): result length is `defs.len + 1`,
`t = handler`, `a = []`, `ar'.overflow = false`, and `ps'` clears `defs` after bumping `next_dec`. -/
private theorem prim_bo_row_left_facts {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {ps ps' : certcheck_mach.path_check.P} {px : BeamcCore.Opt.certfmt.PathExt}
    {defs : Slice (BeamcCore.Opt.ssa.ValId × Std.U32)} {res : Slice Std.U32}
    {handler t : Std.U32} {a : alloc.vec.Vec Std.U32} {work w' : Std.U64}
    (h : certcheck_mach.path_check.prim_bo_row ar ps px defs res handler true work =
      ok (.Left t a, ar', ps', w')) :
    res.val.length = defs.val.length + 1 ∧ t = handler ∧ a = alloc.vec.Vec.new Std.U32 ∧
      ar'.overflow = false ∧
      (∀ r ∈ res.val.drop 1, ∃ k, ar'.nodes.val[r.val]? = some (.Fresh k)) ∧
      ∃ nd, BeamcProofs.SsaSym.Ext.Cleared { ps with next_dec := nd } ps' := by
  unfold certcheck_mach.path_check.prim_bo_row at h
  obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  have hi2v : i2.val = defs.val.length + 1 := by
    have := UScalar.add_equiv defs.len 1#usize
    rw [hi2] at this; simp at this; simpa using this.2.1
  change (if (res.len != i2) = true then _ else _) = _ at h
  cases hlr : (res.len != i2)
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr h) (fun h => by have := Result.ok_injective h; cases this)
  have hlen : res.val.length = defs.val.length + 1 := by
    have : res.len = i2 := by simpa [bne] using hlr
    have hv := congrArg (·.val) this
    simp at hv; omega
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hlr h
  obtain ⟨⟨zero, ar1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i3, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨i4, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  obtain ⟨⟨raised, ar2⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  change (if ar2.overflow = true then _ else _) = _ at h
  cases hov2 : ar2.overflow
  case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov2 h) (fun h => by have := Result.ok_injective h; cases this)
  replace h := BeamcProofs.SsaSym.Ext.iteB_f hov2 h
  obtain ⟨⟨o, ps1⟩, hnd, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
  cases o with
  | none => exact absurd (Result.ok_injective h) (by simp)
  | some x =>
    obtain ⟨nd, hps1⟩ := BeamcProofs.SsaSym.Ext.next_dec_shape hnd
    obtain ⟨bc, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hbc : bc
    case false => exact absurd (BeamcProofs.SsaSym.Ext.iteB_f hbc h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_t hbc h
    obtain ⟨⟨just, ar3, w1⟩, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    change (if ar3.overflow = true then _ else _) = _ at h
    cases hov3 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    cases hjt : just
    case false => exact absurd (BeamcProofs.SsaSym.Ext.iteB_f hjt h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_t hjt h
    simp only [↓reduceIte] at h
    obtain ⟨s, hs, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨b1, hb1, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hb1' : b1
    case false => exact absurd (BeamcProofs.SsaSym.Ext.iteB_f hb1' h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_t hb1' h
    obtain ⟨ps2, hcl, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq, certcheck_mach.path_check.RowOut.Left.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := e
    have hsval : s.val = res.val.drop 1 := by
      have sp := core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := 1#usize }
        res (by change 1 ≤ res.val.length; omega)
      unfold core.slice.index.Slice.index at hs
      rw [show (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U32).index { start := 1#usize } res =
        core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := 1#usize } res from rfl] at hs
      rw [hs] at sp
      simp only [Aeneas.Std.WP.spec_ok] at sp
      exact sp.1
    have hfresh : ∀ r ∈ res.val.drop 1, ∃ k, ar3.nodes.val[r.val]? = some (.Fresh k) := by
      rw [← hsval]
      exact all_fresh_spec (hb1' ▸ hb1)
    rw [hps1] at hcl
    exact ⟨hlen, rfl, rfl, by simpa using hov3, hfresh, nd, BeamcProofs.SsaSym.Ext.clear_defs_ok hcl⟩

set_option maxHeartbeats 1000000 in
private theorem step_pairs_uniq {World : Type} {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 wS0 : Std.U64}
    {psS0 : certcheck_mach.path_check.P} {step : Std.U32}
    (hA : Accepted X pi ci ar0 w0) (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [])
    (hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val)) :
    ∀ (j1 j2 : Nat) (x1 x2 : Std.U32),
      X.cert.paths.val[pi.val].pairs.val[j1]? = some (step, x1) →
      X.cert.paths.val[pi.val].pairs.val[j2]? = some (step, x2) → x1 = x2 := by
  intro j1 j2 x1 x2 h1' h2'
  obtain ⟨_, _, _, _, _, fo, arE, psE, wE, hs', hwalk', hbad', hall'⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs' hs
  have nbE : ∀ e', fo ≠ .Bad e' := by
    intro e' he'; have := hbad' e' he'; subst this; exact src_walk_nv hwalk' he'
  obtain ⟨-, hpairE⟩ := hall' nbE
  obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
  have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
    rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
  have hj1 : j1 < psE.next_pair.val := by rw [hpairE]; exact (List.getElem?_eq_some_iff.mp h1').1
  have hj2 : j2 < psE.next_pair.val := by rw [hpairE]; exact (List.getElem?_eq_some_iff.mp h2').1
  have hpairE_inv : ∀ idx < psE.next_pair.val, ∃ q b,
      (X.cert.paths.val[pi.val]).pairs.val[idx]? = some q ∧ psE.bars.val[idx]? = some b ∧ q.1 = b.step := by
    obtain ⟨biE, gE, chE', lastE'⟩ := src_walk_trace hwalk' nbE hne
    have paired0 : Paired X.cert.paths.val[pi.val] psS0 := ⟨by omega, fun idx hidx => by omega⟩
    cases hg : gE with
    | true =>
      intro idx hidx
      obtain ⟨q, b, hq, hb, hqb, -⟩ := (walk_count chE' nbE c0 paired0 .refl hg).2.2 idx hidx
      exact ⟨q, b, hq, hb, hqb⟩
    | false =>
      subst hg
      have hne_end : (arS0, psS0, wS0, .Bad certcheck.CC_END, (0#usize : Std.Usize), true) ≠
          (arE, psE, wE, fo, biE, false) := by intro heq; cases heq
      rcases Relation.ReflTransGen.cases_tail chE' with hrefl | ⟨xPrev, chPrev, stepLast⟩
      · exact absurd hrefl.symm hne_end
      · have gu : xPrev.2.2.2.2.2 = true := (walk_cont stepLast).1
        have hpPrev := (walk_count chPrev nbE c0 paired0 (.single stepLast) gu).2
        cases fo with
        | Edge tE aE =>
          intro idx hidx
          obtain ⟨q, b, hq, hb, hqb, -⟩ := (edge_paired stepLast nbE rfl hpPrev).2 idx hidx
          exact ⟨q, b, hq, hb, hqb⟩
        | Exit tsE =>
          obtain ⟨arP, psP, wP, outP, biP, gP⟩ := xPrev
          obtain ⟨-, -, o, more, ar1', ps1', w1', bi1', hblk', -, heq'⟩ := walk_cont stepLast
          simp only [Prod.mk.injEq] at heq'
          obtain ⟨_, heqE, _, heqO, _, _⟩ := heq'
          subst heqE; subst heqO
          obtain ⟨bu', ps2', ⟨_, arm', sb', fr', _, arR', psR', wR', left', k1', _, _, hsb', _, _, chR', _, tl'⟩, after'⟩ :=
            src_block_spec hblk' nbE
          have nbR' : ∀ e', left' ≠ some (.Bad e') := by
            intro e' he'
            rcases tl' with ⟨hl', -⟩ | ⟨hl', -⟩
            · rw [he'] at hl'; exact nbE e' (Option.some.inj hl').symm
            · rw [he'] at hl'; cases hl'
          obtain ⟨-, -, -, r4'⟩ := rows_count chR' rfl nbR'
          have hpR' := r4' hpPrev
          rcases after' with ⟨_, _, h', -⟩ | ⟨_, h', rfl⟩
          · cases h'
          · rcases tl' with ⟨_, -, rfl, -⟩ | ⟨_, -, ps3', st3', ⟨_, -, ht'⟩, _, rfl⟩
            · intro idx hidx
              obtain ⟨q, b, hq, hb, hqb, -⟩ := hpR'.2 idx hidx
              exact ⟨q, b, hq, hb, hqb⟩
            · rcases BeamcProofs.SsaSym.Ext.src_term_pair ht' hsb' nbE with kp' | ⟨c1', -, -, -, hbif'⟩
              · intro idx hidx
                have hp3 : Paired (X.cert.paths.val[pi.val]) ps3' :=
                  hpR'.keep (congrArg (·.2.2.1.1.1) kp') (congrArg (·.1) kp') (congrArg (·.2.1) kp')
                obtain ⟨q, b, hq, hb, hqb, -⟩ := hp3.2 idx hidx
                exact ⟨q, b, hq, hb, hqb⟩
              · obtain ⟨_, _, _, _, _, _, hpb', -⟩ := BeamcProofs.SsaSym.Ext.src_term_left ht' hsb' hbif'
                obtain ⟨bar', hb', hq', _⟩ := pair_barrier_pairs hpb'
                obtain ⟨-, hh'⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb'
                have eb' : ps3'.bars = psR'.bars := congrArg (·.1.1.1) hh'
                have e0' := hpR'.1
                intro idx hidx
                by_cases hlast : idx = psR'.next_pair.val
                · subst hlast
                  exact ⟨_, bar', hq', by rw [eb', ← e0']; exact hb', rfl⟩
                · have hltR : idx < psR'.next_pair.val := by
                    have hlt1 : idx < ps3'.next_pair.val := hidx
                    have hc1 : ps3'.next_pair.val = psR'.next_pair.val + 1 := c1'
                    omega
                  obtain ⟨q, b, hq, hb, hqb, -⟩ := hpR'.2 idx hltR
                  exact ⟨q, b, hq, by rw [eb']; exact hb, hqb⟩
        | Raise cR rR =>
          obtain ⟨arP, psP, wP, outP, biP, gP⟩ := xPrev
          obtain ⟨-, -, o, more, ar1', ps1', w1', bi1', hblk', -, heq'⟩ := walk_cont stepLast
          simp only [Prod.mk.injEq] at heq'
          obtain ⟨_, heqE, _, heqO, _, _⟩ := heq'
          subst heqE; subst heqO
          obtain ⟨bu', ps2', ⟨_, arm', sb', fr', _, arR', psR', wR', left', k1', _, _, hsb', _, _, chR', _, tl'⟩, after'⟩ :=
            src_block_spec hblk' nbE
          have nbR' : ∀ e', left' ≠ some (.Bad e') := by
            intro e' he'
            rcases tl' with ⟨hl', -⟩ | ⟨hl', -⟩
            · rw [he'] at hl'; exact nbE e' (Option.some.inj hl').symm
            · rw [he'] at hl'; cases hl'
          obtain ⟨-, -, -, r4'⟩ := rows_count chR' rfl nbR'
          have hpR' := r4' hpPrev
          rcases after' with ⟨_, _, h', -⟩ | ⟨_, h', rfl⟩
          · cases h'
          · rcases tl' with ⟨_, -, rfl, -⟩ | ⟨_, -, ps3', st3', ⟨_, -, ht'⟩, _, rfl⟩
            · intro idx hidx
              obtain ⟨q, b, hq, hb, hqb, -⟩ := hpR'.2 idx hidx
              exact ⟨q, b, hq, hb, hqb⟩
            · rcases BeamcProofs.SsaSym.Ext.src_term_pair ht' hsb' nbE with kp' | ⟨-, -, -, ⟨_, h'⟩, -⟩
              · intro idx hidx
                have hp3 : Paired (X.cert.paths.val[pi.val]) ps3' :=
                  hpR'.keep (congrArg (·.2.2.1.1.1) kp') (congrArg (·.1) kp') (congrArg (·.2.1) kp')
                obtain ⟨q, b, hq, hb, hqb, -⟩ := hp3.2 idx hidx
                exact ⟨q, b, hq, hb, hqb⟩
              · cases h'
        | Bad eE => exact absurd rfl (nbE eE)
  have hbarE_eq : psE.bars = psS0.bars := by
    obtain ⟨biE, gE, chE', _⟩ := src_walk_trace hwalk' nbE hne
    exact congrArg (·.1) (walk_cursors chE' nbE).log
  obtain ⟨q1, b1, hq1, hb1, hqb1⟩ := hpairE_inv j1 hj1
  obtain ⟨q2, b2, hq2, hb2, hqb2⟩ := hpairE_inv j2 hj2
  have eq1 : q1 = (step, x1) := Option.some.inj (hq1.symm.trans h1')
  have eq2 : q2 = (step, x2) := Option.some.inj (hq2.symm.trans h2')
  rw [eq1] at hqb1; rw [eq2] at hqb2
  rw [hbarE_eq] at hb1 hb2
  have hl1 := (List.getElem?_eq_some_iff.mp hb1).1
  have hl2 := (List.getElem?_eq_some_iff.mp hb2).1
  have hpw := List.pairwise_iff_getElem.mp hpwS
  have e_eq : j1 = j2 := by
    by_contra hne_j
    rcases Nat.lt_or_gt_of_ne hne_j with lt | gt
    · have := hpw j1 j2 hl1 hl2 lt
      have hb1' : psS0.bars.val[j1]'hl1 = b1 := Option.some.inj ((List.getElem?_eq_getElem hl1).symm.trans hb1)
      have hb2' : psS0.bars.val[j2]'hl2 = b2 := Option.some.inj ((List.getElem?_eq_getElem hl2).symm.trans hb2)
      rw [hb1', hb2'] at this; rw [← hqb1, ← hqb2] at this; exact Nat.lt_irrefl _ this
    · have := hpw j2 j1 hl2 hl1 gt
      have hb1' : psS0.bars.val[j1]'hl1 = b1 := Option.some.inj ((List.getElem?_eq_getElem hl1).symm.trans hb1)
      have hb2' : psS0.bars.val[j2]'hl2 = b2 := Option.some.inj ((List.getElem?_eq_getElem hl2).symm.trans hb2)
      rw [hb1', hb2'] at this; rw [← hqb1, ← hqb2] at this; exact Nat.lt_irrefl _ this
  subst e_eq
  exact congrArg Prod.snd (Option.some.inj (h1'.symm.trans h2'))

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
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL)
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
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {npin fz : Nat → Option (BitVec 64)}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnv X entryCsr pin ma Vw y psT) Zn RT hv cm ma vn npin
      psT.lits (y.1, y.2.1)) (fa : Facts ar) (lk : X.LinkOk) (lf : X.LitFacts)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (termL : ∀ w v, LaneRepr hv .Term w v → valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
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
  have resV : ResVal ps' ar2 := by
    unfold TgtAt at ht
    obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, al, bar_cont, smf_allow, hsr, hal, hpr, htr, hsm, hbf, hbc, hsmf, hw⟩ := ht
    have g0 := walkRun_grow R0 gcG (barGrows gcG) hw (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running hi))
    have gy : BeamcProofs.CertCheck.Walk.Grow (y.1, y.2.1) (ar, st) := by
      have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
      rcases y with ⟨ay, sy, cy, ey, ry⟩
      simp only at hy; subst hy
      rcases hs0 : X.segs.val[ci.val].steps.val[cy.step.val]? with _ | stp0
      · obtain ⟨rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.iter_nostep hi hs0
        exact ⟨List.prefix_refl _, id⟩
      · exact BeamcProofs.CertCheck.Walk.iter_grows_v R0 _ _ stp0 hi hs0
          (fun _ k hk => by cases hk)
          (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)
    have g1 := tgt_event_grow (barGrows gcG) hte
    have no4 : ar4.overflow = false :=
      BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
        (BeamcProofs.CertCheck.Walk.grow_trans g0 (BeamcProofs.CertCheck.Walk.grow_trans gy g1)) no2
    have r0 := BeamcProofs.CertCheck.ResVal.resVal_run R0 gcG hw (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running hi))
      (BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP env rd lits bf br tr al) rfl hpr no4)
    intro e he
    rw [BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte] at he
    exact (r0.mono (gy.1.trans g1.1)) e he
  have hbar0_eq : bar0 = { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [hbars] at hbar0
    exact Option.some.inj (hbar0.symm.trans List.getElem?_concat_length)
  have gF := finishBarrier_grow gcG.2 hfin
  have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows gF no2
  have ht_copy := ht
  unfold TgtAt at ht
  obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr_t, al_t, bar_cont, smf_allow, hsr', hal', hpr, htr', hsm, hbf', hbc', hsmf', hw⟩ := ht
  have ht := ht_copy
  have hbr_eq : psT.bar_res = br := by
    have := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
    simpa [startP] using this
  have hbr_eq' : ps'.bar_res = psT.bar_res := BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte
  have gy := BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow hi
    (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte)
  have g4y := walkRun_grow R0 gcG (barGrows gcG) hw (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running hi))
  have gEv := BeamcProofs.CertCheck.CutWalk.tgt_event_grow (barGrows gcG) hte
  have no4 : ar4.overflow = false := by
    cases h0 : ar4.overflow
    · rfl
    · exfalso; have := gEv.2 (gy.2 (g4y.2 h0)); simp [no2] at this
  have resV_ar : ResVal psT ar := BeamcProofs.CertCheck.ResVal.resVal_run R0 gcG (hw.iter hi)
    (.inr fun _ h => by cases h)
    (BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP env rd lits bf br tr_t al_t) rfl hpr no4)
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
  rcases B with ⟨B, one⟩ | B | B
  · -- `CallBack` or `CallRaised`
    rcases B with B | B
    swap
    · -- the call raised
      refine srcPart_barrier_raised R0 gcG hA ht hpc hsg sf ct hi hte no2 na nm src coh fa lk lf al nnv termL stat small run stop
        B.row fun bar r hbar hr => ?_
      obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hbar)
      obtain ⟨q, hq, hpin⟩ := barPin_held (npin := npin) (fz := fz) (R' := RR ar0 w0 (i + 1))
        (notPend_res r (by rw [hr]; simp)) (one r hr)
      rw [hpin, B.word r hr q hq]
    refine srcPart_barrier R0 gcG hA ht hpc hsg sf ct hi hte na nm no2 src coh fa lk lf al nnv termL stat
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
      refine .inl ⟨h3, fun d r hd hbar hp hnp hv => ?_⟩
      obtain ⟨bar, hbar, hr⟩ := hbar
      obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hbar)
      exact pwVal_at hpc hsg ht hi hte fa2 uq ba pfB hp hnp hv (one r hr)
        (h4 d r hd hr)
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
      exact ⟨_, hpin, B.term b' _ sb _ h2.hsb hcb at2.pc ⟨d, m, fn, xs, _, rfl⟩ r hr q hq⟩
  · -- returned via `ExcRow` (`GetException` / `MapPutAssoc` / `MapPutExact`): `one` is never needed
    obtain ⟨bE, kE, sbE, insE, keyE, hEb, hEk, hEkey, hEpc, hEexc, hEnmg⟩ := B
    refine srcPart_barrier R0 gcG hA ht hpc hsg sf ct hi hte na nm no2 src coh fa lk lf al nnv termL stat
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
  · -- branch-only `MapGetElements` (`fl = some t`)
    obtain ⟨bM, kM, sbM, dsM, paM, tM, keyM, flagM, hMb, hMk, hMkey, hMpc, hMflag0, hMflagF, hMdsTy, hMcase⟩ := B
    have hnotPend_flag : ¬ Pend ps' flagM.val :=
      notPend_res flagM (List.mem_of_getElem? hMflag0)
    have hps_b := BeamcProofs.CertCheck.EventBarrier.tgtEvent_barrier_ps hte
    have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    have hep : st.epoch = y.2.1.epoch := by
      have ev := BeamcProofs.CertCheck.WalkRecord.iter_evEp R0 hi (.inr (fun k hk => by cases hk))
        (.inr ⟨.inl hy, rfl⟩)
      rcases ev with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
      · cases hk
      · exact UScalar.eq_of_val_eq h
    have pre : y.1.nodes.val <+: ar.nodes.val :=
      rtg_grow R0 gcG (f := X.f) (bar_cont := alloc.vec.Vec.deref (alloc.vec.Vec.new _)) (smf_allow := alloc.vec.Vec.deref (alloc.vec.Vec.new _))
        (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
        (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
    by_cases hoff : SrcOff X pi ci ar0 w0 ps' st2.epoch.val (barPin ps' npin fz st2 (RR ar0 w0 (i + 1)))
    · exact .inr hoff
    · refine .inl ?_
      intro arS0 psS0 wS0 hs
      obtain ⟨-, hep2, ⟨-, pre2⟩, hnb0, ⟨resB, hbarB⟩, -⟩ := barrier_epochs R0 gcG ht hy hs hpc hsg hi hte
      obtain ⟨hlen', resB2, hbarS, hbar', pendR⟩ := tgt_bar_pend R0 gcG ht hs hpc hsg sf ct hi hte no2 pre2
      have hresB_eq : resB2 = resB := by
        have := Option.some.inj (hbarS.symm.trans hbarB); exact congrArg (·.results) this
      have hbar0_eq' : bar0 = { step, op, imm, args, results := resB2, epoch := st.epoch } :=
        Option.some.inj (hbar0.symm.trans hbar')
      rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, σp, sil, sy, hnp, hmod, hpcσ, env, envT, hlit, hnames,
        ⟨link, vin⟩, hnd, pend, eps, reach, safe⟩ |
        ⟨-, -, -, -, -, -, psS, -, -, -, -, -, -, -, -, -, -, g5, g6, -, -, -, g10, -⟩
      swap
      · exfalso
        have hlt := (List.getElem?_eq_some_iff.mp hbarB).1
        have hbars' : psS.bars = psS0.bars := congrArg (·.1) g10
        rw [hbars'] at g6
        omega
      have S := stat Es envT hlit hnames
      obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma) (Vw := Vw)
        hep al pre hlit hnames
      obtain ⟨hpx, x', b', sb, bu, fr, z, σ1', tr1, h1, h2, h5, hn, st1, er1, at1, -, g, pk1, hreadZ⟩ :=
        barrier_ready R0 gcG hA ht hy hpc hsg hi hte
          (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh fa side aliveLt nnv termL hs sy hnp
          hmod hpcσ env S link eps reach safe (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
      obtain ⟨tr1, st1, -, -⟩ := sil.1.andThen st1 er1 pk1
      have syZ : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
        srcSync_row (hpc := hpc) (hpx := hpx) h1 h2
      have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
        intro he; have := h2.blk; rw [he] at this; simp at this
      obtain ⟨⟨novZ, bdZ, -⟩, preZ, logZ, curZ, -⟩ := src_sync_facts_of hA hs syZ hnb0 (fun _ he => absurd he hne)
      have gz : arS.nodes.val <+: z.1.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix (g.2 novZ (by omega))
      obtain ⟨link', vin'⟩ := ValLinkV.grow gz vin link
      have pendZ : PendVal (pwOf X RR H ci pi ar0 w0) z.1 psT vn Es := pend.of_push gz rfl fun _ hb => hb
      rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, ar', ps1, w', hterm, hst, hnp1⟩ | hrais
      · -- `Next` row (`PrimBarNext`)
        have h2' : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z' :=
          { h2 with rows := h2.rows.tail hstep, left := hl }
        have syZ' : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b' z'.2.2.2.1.val z'.1 z'.2.1 :=
          srcSync_row (hpc := hpc) (hpx := hpx) h1 h2'
        obtain ⟨okZ', preZ', logZ', -⟩ := src_sync_facts_of hA hs syZ' hnb0 (fun _ he => absurd he hne)
        have hkn : z.2.2.2.1.val < sb.instrs.val.length := by
          obtain ⟨a, p, w, k, l⟩ := z; simpa using (blk_cont hstep).1
        obtain ⟨arz, ps, w, k, left⟩ := z
        have hleft0 := h2.left; simp only at hleft0; subst hleft0
        obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1', k1, htakes, hrow, hleft, hst1', hk1, rfl⟩ := blk_cont hstep
        simp only at hl; subst hl
        have hr := row_left_none hleft; subst hr
        cases takes with
        | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
        | false =>
        simp only at hq hn at1 link' vin' pendZ preZ logZ curZ logZ' okZ' preZ' hkn syZ'
        have hk1v : k1.val = k.val + 1 := by
          have := UScalar.add_equiv k 1#usize
          rw [hk1] at this; simp at this; simpa using this.2.1
        obtain ⟨blk, ins, uses, argsv, ara, hb, hins, huses, hsy, nova, -, -, s3, arb, hsym, novb, hbn⟩ :=
          BeamcProofs.SsaSym.Ext.src_row_barrier hrow (fun e => by rw [e] at hq; omega)
        rw [h2.hbu, h2.hsb] at hb; cases hb
        have hkey_any : ∃ key, certcheck_mach.path_check.barrier_key ins = ok (some key) := by
          rcases hbn with ⟨-, key, -, -, -, -, -, -, hkey, -⟩ | ⟨-, key, -, -, -, -, -, hkey, -⟩ <;>
            exact ⟨key, hkey⟩
        obtain ⟨key_any, hkey_any⟩ := hkey_any
        have haddsub : BeamcProofs.SsaSym.Ext.addSub ins = false := by
          have hbz : ps.bars.val[ps.next_bar.val]? = some { step, op, imm, args, results := resB2, epoch := st.epoch } := by
            rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbarS
          rcases hbn with ⟨-, key, ps11, ar31, r1, w11, -, -, hkey, hpb1, -⟩ |
            ⟨-, key, ps11, ar31, r1, w11, -, hkey, hpb1, -⟩
          · cases ins <;> first
              | rfl
              | exact absurd (pair_notArith hpb1 hkey hbz na nm) (by simp [BeamcProofs.SsaSym.Ext.addSub])
          · cases ins <;> first
              | rfl
              | exact absurd (pair_notArith hpb1 hkey hbz na nm) (by simp [BeamcProofs.SsaSym.Ext.addSub])
        obtain ⟨rfl, rfl⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey_any haddsub)
        obtain ⟨rfl, rfl⟩ := pos_uniq hMb h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hMk).1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hMpc.symm.trans at1.pc)
        obtain rfl := Option.some.inj (hMk.symm.trans hins)
        rcases hbn with hbn1 | ⟨hbn_kind, key, psp, arp, rr, w1p, handler, hkey, hpb, novp, hhh, his, hbo⟩
        · exfalso
          obtain ⟨hk1b, key1, ps11, ar31, r1, w11, ps21, ar41, hkey1, hpb1, -, hlen1, -, -⟩ := hbn1
          have htne := (prim_handler_ok S.struct small hMb hMk).1
          have hexit : s3.exit = some tM := by
            unfold certcheck_mach.path_check.instr_sym at hsym
            simp only [Std.bind_ok] at hsym
            obtain ⟨b1, -, hsym⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
            cases b1
            · rw [if_neg Bool.false_ne_true] at hsym
              unfold ssa_sym.ssa.instr_sym_ext ssa_sym.ssa.instr_sym at hsym
              simp [core.option.Option.is_some, ssa_sym.ssa.other] at hsym
              exact absurd hk1b (by rw [← hsym.1]; simp)
            · rw [if_pos rfl] at hsym
              obtain ⟨b2, -, hsym⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
              cases b2
              · rw [if_neg Bool.false_ne_true] at hsym
                unfold ssa_sym.ssa.instr_sym_ext ssa_sym.ssa.instr_sym at hsym
                simp [core.option.Option.is_some, ssa_sym.ssa.other] at hsym
                exact absurd hk1b (by rw [← hsym.1]; simp)
              · rw [if_pos rfl] at hsym
                obtain ⟨v, -, hsym⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
                obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hsym)
                rfl
          have hpair_eq := src_row_mapGet_some_len hrow (by rw [h2.hbu]; exact h2.hsb) hMk huses hsy hsym
            hk1b hkey1 hpb1 hexit htne
          omega
        obtain ⟨hlen, hnov_bo, nd, hbinds, hdec_bo, -, -, -, -⟩ := prim_bo_row_next_facts hbo
        obtain ⟨bar1, hb1, hrr, henv, hread, hdec⟩ := pair_barrier_shape hpb
        have hbz : ps.bars.val[ps.next_bar.val]? = some { step, op, imm, args, results := resB2, epoch := st.epoch } := by
          rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbarS
        rw [hb1] at hbz; cases hbz
        simp only at hrr
        have hMflag0' : rr.val[0]? = some flagM := by
          rw [hrr]; rw [hbar0_eq'] at hMflag0; exact hMflag0
        rcases hMcase with ⟨vs, hmd, hpc', hsafe', hlen_vs, hregs', hflag1, hflag_held, hvals⟩ |
          ⟨-, -, -, -, -, hflag0', hflag_held⟩
        · -- Hit (`flag = 1`, `Next`): `envDenote_writes` + `excVn = vn` + `SrcPart`
          obtain ⟨nov1, bd1, fu1⟩ := okZ'
          obtain ⟨kids1, wf1⟩ := fu1 _ (List.prefix_refl _)
          have Fa : BeamcProofs.RouteB.Checker.ArenaFrame.Fr arz ara := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy
          have Fb : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ara arb := BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym
          have Fc : BeamcProofs.RouteB.Checker.ArenaFrame.Fr arb ar1 := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans
            (BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_bo_row _ hbo)
          have pc3 : BeamcProofs.SsaSym.Ext.absArena arz <+: BeamcProofs.SsaSym.Ext.absArena ar1 :=
            (Fa.trans (Fb.trans Fc)).2 nov1 (by omega)
          have pbc := Fc.2 nov1 (by omega)
          have bdb : (BeamcProofs.SsaSym.Ext.absArena arb).length < BeamcProofs.SsaSym.NONE := by
            have := pbc.length_le; omega
          have p01 : BeamcProofs.SsaSym.Ext.absArena arz <+: BeamcProofs.SsaSym.Ext.absArena ar1 := pc3
          have n01 : arz.nodes.val <+: ar1.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix p01
          obtain ⟨d1, -, -, d4⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym novb bdb hbn_kind hkey
          have dlen : (BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations (.Prim dsM .MapGetElements paM (some tM))).length = (rr.val.drop 1).length := by
            simp only [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, List.length_drop]
            have : s3.defs.val.length = dsM.val.length := by
              have := congrArg List.length d1; simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using this
            have hrr_len : rr.val.length = s3.defs.val.length + 1 := by
              simpa [alloc.vec.Vec.deref] using hlen
            omega
          have hdefs_eq : s3.defs.val.map (·.1) = dsM.val := by
            simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using d1
          have hdst1 : ∀ (j : Nat) d (x : Std.U32), dsM.val[j]? = some d → (rr.val.drop 1)[j]? = some x →
              ar1.nodes.val[x.val]? = some (.Val d) := by
            intro j d x hd hx
            rw [List.getElem?_drop, show 1 + j = j + 1 by omega] at hx
            have hres_rr : rr.val = res.val := by
              rw [hrr]; exact congrArg (·.results.val) (hbar0_eq'.symm.trans hbar0_eq)
            obtain ⟨bar_pb, hb_pb, hq_pb, _⟩ := pair_barrier_pairs hpb
            have hbq : bar_pb = { step, op, imm, args, results := resB2, epoch := st.epoch } := by
              rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbarS] at hb_pb
              exact Option.some.inj hb_pb.symm
            have hpair_ss : ∀ px', X.cert.paths.val[pi.val]? = some px' →
                px'.pairs.val[psT.bars.val.length]? = some (step, ps.step) := by
              intro px' hpx'
              have hpx_eq : px' = X.cert.paths.val[pi.val] := Option.some.inj (hpx'.symm.trans (List.getElem?_eq_getElem hpx))
              subst hpx_eq
              rw [← hn]; rw [hbq] at hq_pb; exact hq_pb
            have hpz_mem : (step, ps.step) ∈ X.cert.paths.val[pi.val].pairs.val := by
              rw [← hn] at hpair_ss
              exact List.mem_of_getElem? (hpair_ss _ (List.getElem?_eq_getElem hpx))
            obtain ⟨o_sr, ho_sr⟩ := BeamcProofs.CertCheck.CutWalk.paired_results_src_row_ok hpr hpz_mem
            obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
            have rest := rtg_to_last h1 chE last
            obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
            have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
              rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
            obtain ⟨c, paired⟩ := walk_count h1 nb c0
              ⟨by dsimp only; omega, fun jj hjj => by dsimp only at hjj; omega⟩ rest h2.going
            obtain ⟨arm, harm, hfr⟩ := h2.harm
            obtain ⟨r1, r2, -, r4⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
            have runs : fr ≠ ssa_sym.sym.NONE → k.val ≤ fr.val := fun hneF =>
              Nat.le_of_not_lt fun hlt => r2 h2.left fr.val (Nat.zero_le _) hlt ⟨hneF, rfl⟩
            obtain ⟨iw, hiw, hbw⟩ := Option.map_eq_some_iff.mp h2.blk
            obtain ⟨b0, k0, l0, e_sr, eb0, ek0, hl0⟩ :=
              BeamcProofs.CertCheck.CutWalk.src_row_at_row_left c hiw (by rw [hbw]; exact h2.hsb) harm hfr
                (by simpa using r1) (List.getElem?_eq_some_iff.mp hins).1 runs ho_sr
            have hl0_false : l0 = false := by
              cases hltf : l0 with
              | false => rfl
              | true =>
                have hkf : k.val = fr.val := hl0.mp hltf
                have hfr_ne : fr ≠ ssa_sym.sym.NONE := by
                  intro hfrN
                  have hnn : ssa_sym.sym.NONE.val = 4294967295 := by unfold ssa_sym.sym.NONE; rfl
                  have hst1_lt : ps.step.val < 4294967295 := by
                    have hps_eq : ps1.step = ps.step := by
                      have h1_eq : ps1.step = psp.step := congrArg (·.step) hbinds.2
                      have h2_eq : psp.step = ps.step := by
                        obtain ⟨-, hh⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb
                        exact congrArg Prod.snd hh
                      exact h1_eq.trans h2_eq
                    have := UScalar.add_equiv ps1.step 1#u32
                    rw [hst1'] at this; simp at this
                    rw [hps_eq] at this; omega
                  have hr1' : ps.step.val = x'.2.1.step.val + k.val := by simpa using r1
                  rw [hfrN, hnn] at hkf
                  omega
                have htk := htakes.mpr ⟨hfr_ne, hkf.symm⟩
                cases htk
            subst hl0_false
            have hsr : certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ps.step =
                ok (some (b0, k0, false)) := by rw [ho_sr, e_sr]
            have hbw_eq : b0.val = b' := eb0.trans hbw
            have hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
              have hs_copy := hs
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, psET, _, _, _, _, _, _, _, _, _, _, _, _, bar_contS, smf_allowS, hsrS, halS, hprS, htrS, hsmS, hbcS, hsmfS, hbfS, hloopS, -, -, -, -, -, -, hpsS0_eq⟩ := hs_copy
              obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.startRun_det hsrS hsr'
              obtain rfl := AliveRun.det hal' halS
              rw [hpr] at hprS
              simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hprS
              obtain ⟨rfl, rfl⟩ := hprS
              rw [htr'] at htrS; obtain rfl := Result.ok_injective htrS
              rw [hsm] at hsmS; obtain rfl := Result.ok_injective hsmS
              rw [hbf'] at hbfS; obtain rfl := Result.ok_injective hbfS
              rw [hbc'] at hbcS; obtain rfl := Result.ok_injective hbcS
              obtain ⟨nET, _, _, -, wET⟩ := BeamcProofs.CertCheck.CutWalk.path_loop1_walk hloopS
              obtain ⟨_, _, crun⟩ := ct
              have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
                  { step := 0#u32, choice := 0#u32 } tr := by
                unfold CurRun; simpa [BeamcProofs.Ssa.deref_val] using crun
              rw [show psS0.bars = psET.bars from congrArg (·.bars) hpsS0_eq]
              exact BeamcProofs.CertCheck.CutWalk.bars_pairwise_lt sf wET rfl cr0 rfl
            have huniq := step_pairs_uniq (step := step) hA hs hpc hpx hne hpwS
            have hbr := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
            obtain ⟨⟨e0, he0, hst0⟩, he_len⟩ := BeamcProofs.CertCheck.CutWalk.paired_results_mapGet_entry
              hpr hpz_mem huniq hsr (by rw [hbw_eq]; exact h2.hsb) (by rw [ek0]; exact hMk) ⟨_, hMkey⟩
            dsimp only [BeamcProofs.CertCheck.CutWalk.startP] at hbr
            rw [← hbr] at he0 he_len
            obtain ⟨v0, hv0⟩ := BeamcProofs.CertCheck.CutWalk.lastAt_some ⟨e0, he0, hst0⟩
            obtain ⟨e, he, hes, he2⟩ := BeamcProofs.CertCheck.CutWalk.lastAt_mem hv0
            have hv0_len : v0.val.length = dsM.val.length + 1 := by
              have := he_len e he hes; rwa [he2] at this
            obtain ⟨vals0, nres0, ar10, res0, hlast0, heq_len0, hres0_len, hb10⟩ :=
              BeamcProofs.CertCheck.CutWalk.tgt_event_bar_vals hte
            have hbar_res_eq : res.val = res0.val := by
              have hb20 : ps'.bars.val[psT.bars.val.length]? =
                  some { step, op, imm, args, results := res0, epoch := st.epoch } := by rw [hb10]; simp
              have h1 := congrArg (·.results.val) (Option.some.inj (hbar0.symm.trans hb20))
              exact (congrArg (·.results.val) hbar0_eq).symm.trans h1
            have hres0_len_eq : res0.val.length = dsM.val.length + 1 := by
              rw [← hbar_res_eq, ← hres_rr]
              have : rr.val.length = s3.defs.val.length + 1 := by simpa [alloc.vec.Vec.deref] using hlen
              have hds_l : s3.defs.val.length = dsM.val.length := by
                have := congrArg List.length d1
                simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using this
              omega
            have hres_eq_v0 : res0.val = v0.val := by
              rw [heq_len0 (by rw [hlast0 v0 hv0, hv0_len, ← hres0_len_eq, hres0_len]), hlast0 v0 hv0]
            have hev_eq : e.2.val = res.val := by rw [he2, ← hres_eq_v0, ← hbar_res_eq]
            have hshape := BeamcProofs.CertCheck.NoFresh.mapGet_shape_of_accepted
              R0 gcG ct hA ht_copy hpc hsg sf hi hte fa2 he hes hpair_ss hsr
              (by rw [hbw_eq]; exact h2.hsb) (by rw [ek0]; exact hMk)
            have hx_val : e.2.val[j + 1]? = some x := by rw [hev_eq, ← hres_rr]; exact hx
            exact BeamcProofs.CertCheck.AddSound.prefix_getElem? ((tgt_event_grow (barGrows gcG) hte).1.trans (pre2.trans (preZ.trans n01))) (hshape.2 j d x hd hx_val)
          have hbinds' : BeamcProofs.SsaSym.Ext.Binds { psp with next_dec := nd } ps1 dsM.val (rr.val.drop 1) := by
            rw [← hdefs_eq]; simpa [alloc.vec.Vec.deref] using hbinds
          have envN : BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena ar1) Es X.f X.entry ps1 σ'.frame.regs (b', k.val + 1) := by
            rw [hregs']
            refine BeamcProofs.SsaSym.Ext.envDenote_writes (ps1 := { psp with next_dec := nd }) at1.env p01 h2.hsb hins S.uniq
              dlen hlen_vs d4 ⟨henv, hread⟩ hbinds' (fun j d r v hd hr hv => ?_)
            have hr_drop := hr
            rw [List.getElem?_drop, show 1 + j = j + 1 by omega] at hr
            have node1 : ar1.nodes.val[r.val]? = some (.Val d) := hdst1 j d r hd hr_drop
            have hr_res : resB2.val[j + 1]? = some r := by rw [← hrr]; exact hr
            obtain ⟨l3, l3n, l3v⟩ := pendR r (List.mem_of_getElem? hr_res) preZ' d node1
            obtain ⟨k', ⟨v2, hv2, rfl⟩, hEs, -⟩ := (pendZ r.val l3).resolve_left fun ⟨j', hj'⟩ => by
              have := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj'
              rw [node1] at this; cases this
            have node := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hv2
            rw [node1] at node
            simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at node
            subst node
            have hr_bar : bar0.results.val[j + 1]? = some r := by rw [hbar0_eq']; exact hr_res
            obtain ⟨p, ht', hh, rep⟩ := hvals j d r v hd hr_bar hv
            have hy : (pwOf X RR H ci pi ar0 w0).val d.val = some v :=
              pwVal_place hpc hsg ht hi hte fa2 uq ba pfB (regs := fun _ => some v)
                l3 l3n l3v hh ⟨.Term, v, ht', rfl, rep⟩
            have hA1 : (BeamcProofs.SsaSym.Ext.absArena ar1)[r.val]? = some (.val d.val) := by
              simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, node1]; rfl
            have hlt := (List.getElem?_eq_some_iff.mp hA1).1
            have den : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena ar1) Es r.val = some v := by
              rw [BeamcProofs.SsaSym.denote.eq_def, hA1]; show Es.val d.val = some v; rw [hEs, hy]
            refine ⟨hlt, by omega, ?_, ?_⟩
            · rw [den]
              refine ⟨fun _ => rfl, fun hraw => ?_⟩
              exfalso
              have here : BeamcProofs.Opt.Extracted.SinkLayout.Defines X.f d b' (some k.val) :=
                ⟨sb, _, h2.hsb, hMk, List.mem_of_getElem? hd⟩
              cases hraw with
              | @get blk2 ds2 ar2 x2 _ hb2 hi2 hv2 =>
                obtain ⟨b2, hb2'⟩ := List.getElem?_of_mem hb2
                obtain ⟨k2, hk2⟩ := List.getElem?_of_mem hi2
                have there : BeamcProofs.Opt.Extracted.SinkLayout.Defines X.f d b2 (some k2) :=
                  ⟨blk2, _, hb2', hk2, List.mem_of_getElem? hv2⟩
                obtain ⟨eb, ek⟩ := BeamcProofs.Opt.Extracted.SinkLayout.Defines.unique S.uniq here there
                cases ek; subst eb
                obtain rfl := Option.some.inj (h2.hsb.symm.trans hb2')
                have e := Option.some.inj (hMk.symm.trans hk2)
                cases e
              | param _ _ ht _ hp _ =>
                have there : BeamcProofs.Opt.Extracted.SinkLayout.Defines X.f d _ none := ⟨_, ht, List.mem_of_getElem? hp⟩
                cases (BeamcProofs.Opt.Extracted.SinkLayout.Defines.unique S.uniq here there).2
            · unfold BeamcProofs.SsaSym.laneOf; rw [hA1]; rfl
          have pendZ' : BeamcProofs.CertCheck.PendPin.PendVal (pwOf X RR H ci pi ar0 w0) ar1 ps'
              (excVn psT ps' npin vn) Es := by
            intro y hy
            have hnb : ¬ BarRes psT ps' y := by
              rintro ⟨bar, hb, r, hr, rfl⟩
              obtain rfl := Option.some.inj (hbar0.symm.trans hb)
              exact notPend_res r hr hy
            have heq : excVn psT ps' npin vn y = vn y := by
              unfold excVn; rw [ite_eq_right (fun c => hnb c.2.1)]
            rw [heq]
            exact (pendZ.of_push n01 hps_b.1 hps_b.2) y hy
          have typed1 := typed_of_accepted hA _ _ _ hs _ _ _ _ (by rw [hk1v] at syZ'; exact syZ')
          have hdec1 : ps1.decided = ps.decided := by
            rw [hdec_bo]; exact hdec
          have hmg_link_hit : BeamcProofs.CertCheck.CutWalk.ValLinkV ar1 ar1 (excVn psT ps' npin vn) Es ∧
              BeamcProofs.CertCheck.CutWalk.VnIn ar1 (excVn psT ps' npin vn) := by
            obtain ⟨gl, gv⟩ := ValLinkV.grow n01 vin' link'
            refine ⟨fun i t v hi hv => ?_, fun i x hv => ?_⟩
            · unfold excVn at hv
              split at hv
              · rename_i hc
                simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hv
                obtain ⟨w, -, rfl, rfl⟩ := hv
                obtain ⟨bar, hb, r, hr, rfl⟩ := hc.2.1
                obtain rfl := Option.some.inj (hbar0.symm.trans hb)
                refine .inr ⟨rfl, ⟨_, rfl⟩, ?_⟩
                rcases pendZ r.val hc.1 with ⟨j, hj⟩ | ⟨k', ⟨u, hu, rfl⟩, hEs, hvn_eq⟩
                · exact .inr ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj, hnames.2.1 j.val⟩
                · have hvnr := hc.2.2.1
                  rw [hvnr] at hvn_eq
                  have hpw0 : (pwOf X RR H ci pi ar0 w0).val u.val = none := by
                    cases h : (pwOf X RR H ci pi ar0 w0).val u.val <;> simp [h] at hvn_eq ⊢
                  exact .inl ⟨u, BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hu, hEs.trans hpw0⟩
              · exact gl i t v hi hv
            · unfold excVn at hv
              split at hv
              · rename_i hc
                obtain ⟨bar, hb, r, hr, rfl⟩ := hc.2.1
                obtain rfl := Option.some.inj (hbar0.symm.trans hb)
                rcases pendZ r.val hc.1 with ⟨j, hj⟩ | ⟨k', ⟨u, hu, rfl⟩, -, -⟩
                · exact (List.getElem?_eq_some_iff.mp (BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj)).1
                · exact (List.getElem?_eq_some_iff.mp (BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hu)).1
              · exact gv i x hv
          have hndZ : DeadIsMapGet arz ps psT vn Es :=
            deadIsMapGet_of_env gz vin hnd hreadZ (by
              have hlen : (BeamcProofs.SsaSym.Ext.absArena arz).length = arz.nodes.val.length := List.length_map _
              have hnone : BeamcProofs.SsaSym.NONE = 4294967295 := rfl
              simp only at bdZ
              omega) at1.env
          have hnd_hit : DeadIsMapGet ar1 { ps1 with step := st1' } ps' (excVn psT ps' npin vn) Es := by
            intro i t v hd hv
            have hi_lt : i < ar1.nodes.val.length := hmg_link_hit.2 i _ hv
            have hread_hit : ReadableSub { ps1 with step := st1' } ps := fun w hw => by
              have hw' : ps1.readable.val[w]? = some true := hw
              rw [hbinds.2] at hw'
              dsimp only at hw'
              rw [hread] at hw'
              exact hw'
            have hbar_op : ∃ bar, ps'.bars.val[psT.bars.val.length]? = some bar ∧
                bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64 := by
              obtain ⟨bar, hb, hop, himm⟩ := pair_barrier_op_cr hpb
              obtain ⟨bkey_op, bkey_imm⟩ := mapGet_barrier_key hkey
              have hbq : bar = bar0 := by
                have hb' := hb
                rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbarS] at hb'
                have h := Option.some.inj hb'.symm
                rw [hbar0_eq']
                exact h
              subst hbq
              refine ⟨bar, hbar0, hop.trans bkey_op, by rw [himm]; exact bkey_imm⟩
            by_cases hbr_i : BarRes psT ps' i
            · obtain ⟨bar, hb, r, hr, rfl⟩ := hbr_i
              obtain ⟨bar', hb', hop, himm⟩ := hbar_op
              obtain rfl := Option.some.inj (hb.symm.trans hb')
              refine ⟨⟨bar, List.mem_of_getElem? hb, hop, himm, r, hr, rfl⟩, fun u hu => ?_⟩
              · have hbar_eq : bar = bar0 := Option.some.inj (hb.symm.trans hbar0)
                rw [hbar_eq] at hr
                obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
                cases idx with
                | zero =>
                  have h0 : bar0.results.val[0]? = some (bar0.results.val[0]'hidx) := List.getElem?_eq_getElem hidx
                  obtain ⟨kf, hkf⟩ := hMflagF
                  have hfl0 : bar0.results.val[0]? = some flagM := hMflag0
                  have hfl_eq : bar0.results.val[0]'hidx = flagM := Option.some.inj (h0.symm.trans hfl0)
                  rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hkf
                  have h0' : ar1.nodes.val[flagM.val]? = some (.Val u) := by rw [← hfl_eq]; exact hu
                  have hkf' : ∃ nd, ar2.nodes.val[flagM.val]? = some nd ∧
                      BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf nd = .Fresh kf := by
                    simpa [Option.map_eq_some_iff] using hkf
                  obtain ⟨nd, hnd', hof⟩ := hkf'
                  have h0'' := BeamcProofs.CertCheck.AddSound.prefix_getElem? (pre2.trans preZ') hnd'
                  rw [h0'] at h0''; obtain rfl := Option.some.inj h0''
                  cases hof
                | succ j =>
                  exfalso
                  have hrr_eq : rr.val = bar0.results.val := by rw [hrr, hbar0_eq']
                  have hj_ds : j < dsM.val.length := by
                    have hlen_b : bar0.results.val.length = (rr.val.drop 1).length + 1 := by
                      rw [hrr_eq]; simp only [List.length_drop]
                      have : 0 < bar0.results.val.length := by omega
                      omega
                    have hdl : dsM.val.length = (rr.val.drop 1).length := by
                      simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using dlen
                    omega
                  have hj_vs : j < vs.length := by
                    have hdl : dsM.val.length = vs.length := by
                      simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using hlen_vs
                    omega
                  have hdrop_eq : (rr.val.drop 1)[j]? = some (bar0.results.val[j + 1]'hidx) := by
                    rw [List.getElem?_drop, show 1 + j = j + 1 by omega, hrr_eq]
                    exact List.getElem?_eq_getElem hidx
                  have hnode_j := hdst1 j (dsM.val[j]'hj_ds) (bar0.results.val[j + 1]'hidx)
                    (List.getElem?_eq_getElem hj_ds) hdrop_eq
                  have hr_res : resB2.val[j + 1]? = some (bar0.results.val[j + 1]'hidx) := by
                    have hres : bar0.results.val = resB2.val := congrArg (·.results.val) hbar0_eq'
                    exact (congrArg (·[j + 1]?) hres.symm).trans (List.getElem?_eq_getElem hidx)
                  obtain ⟨l3, l3n, l3v⟩ := pendR (bar0.results.val[j + 1]'hidx) (List.mem_of_getElem? hr_res) preZ'
                    (dsM.val[j]'hj_ds) hnode_j
                  obtain ⟨k', ⟨v2, hv2, rfl⟩, hEs, -⟩ := (pendZ (bar0.results.val[j + 1]'hidx).val l3).resolve_left
                    fun ⟨j', hj'⟩ => by
                      have := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj'
                      rw [hnode_j] at this; cases this
                  have node := BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hv2
                  rw [hnode_j] at node
                  simp only [Option.some.injEq, BeamcCore.Opt.ssa_sym.sym.Node.Val.injEq] at node
                  subst node
                  have hr_bar : bar0.results.val[j + 1]? = some (bar0.results.val[j + 1]'hidx) :=
                    List.getElem?_eq_getElem hidx
                  obtain ⟨p, ht', hh, rep⟩ := hvals j (dsM.val[j]'hj_ds) (bar0.results.val[j + 1]'hidx) (vs[j]'hj_vs)
                    (List.getElem?_eq_getElem hj_ds) hr_bar (List.getElem?_eq_getElem hj_vs)
                  have hy : (pwOf X RR H ci pi ar0 w0).val (dsM.val[j]'hj_ds).val = some (vs[j]'hj_vs) :=
                    pwVal_place hpc hsg ht hi hte fa2 uq ba pfB (regs := fun _ => some (vs[j]'hj_vs))
                      l3 l3n l3v hh ⟨.Term, vs[j]'hj_vs, ht', rfl, rep⟩
                  have hA1 : (BeamcProofs.SsaSym.Ext.absArena ar1)[(bar0.results.val[j + 1]'hidx).val]? =
                      some (.val (dsM.val[j]'hj_ds).val) := by
                    simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hnode_j]; rfl
                  have den : BeamcProofs.SsaSym.denote (BeamcProofs.SsaSym.Ext.absArena ar1) Es
                      (bar0.results.val[j + 1]'hidx).val = some (vs[j]'hj_vs) := by
                    rw [BeamcProofs.SsaSym.denote.eq_def, hA1]; show Es.val (dsM.val[j]'hj_ds).val = some (vs[j]'hj_vs); rw [hEs, hy]
                  exact deadRaw_not_denote hd den
            · have hv_old : vn i = some (t, v) := by
                unfold excVn at hv; rw [ite_eq_right (fun c => hbr_i c.2.1)] at hv; exact hv
              have h0 := deadIsMapGet_of_env n01 vin' hndZ hread_hit (by
                have hlen : (BeamcProofs.SsaSym.Ext.absArena ar1).length = ar1.nodes.val.length := List.length_map _
                have hnone : BeamcProofs.SsaSym.NONE = 4294967295 := rfl
                omega) envN i t v hd hv_old
              exact ⟨by obtain ⟨bar, hb, hop, hi', r, hr, rfl⟩ := h0.1
                        exact ⟨bar, by rw [hbars]; exact List.mem_append_left _ hb, hop, hi', r, hr, rfl⟩, h0.2⟩
          refine .inl ⟨b', k.val + 1, ar1, { ps1 with step := st1' }, Es, σ', Lag.refl σ', by rw [hk1v] at syZ'; exact syZ',
            by rw [hbars, hq, hn]; simp,
            hmd.trans at1.md, by rw [hpc', at1.pc]; omega, envN, S.envT, S.literals, hnames,
            hmg_link_hit, hnd_hit, pendZ', ?_,
            at1.reach.tail ⟨sb, h2.hsb, .inl ⟨hkn, rfl⟩⟩, hsafe'⟩
          refine ⟨(at1.ok.2.2.2.1.«prefix» p01).dec (BeamcProofs.SsaSym.Ext.NewDec.of_eq hdec1), ?_⟩
          intro s0 lit pol ep hle hlt
          have lg : BeamcProofs.SsaSym.Ext.Log ps1 = BeamcProofs.SsaSym.Ext.Log ps := logZ'.trans logZ.symm
          simp only [Prod.mk.injEq] at lg
          have hle' : certcheck_mach.path_check.lit_ep_of ps s0 = ok (some (lit, pol, ep)) := by
            rw [← hle]
            simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
              certcheck_mach.path_check.lit_ep_of_loop.body, lg.2.2.1]
          exact EpochOk.lits lg.2.1 lg.2.2.1 lg.2.2.2.1 lg.2.2.2.2.1 lg.2.2.2.2.2
            ((epochOk_at at1.ok hb1 hle' (by dsimp only; omega)).extend n01 at1.ok.1 kids1 wf1.1 typed1 S.envT)
        · -- Miss (`flag = 0`, `Next`): contradicts `hoff` via `RaisedOff.srcOff_of_prim_branch`!
          exfalso
          apply hoff
          have logP : BeamcProofs.SsaSym.Ext.Log psp = BeamcProofs.SsaSym.Ext.Log ps := by
            obtain ⟨_, held⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb
            exact congrArg (·.1.1) held
          refine srcOff_of_prim_branch R0 ht hy hs hpc hsg hi hte hbo (by simpa [alloc.vec.Vec.deref] using hMflag0') (.inr rfl)
            (logP.trans logZ) (by
              have := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb
              omega) (fun bar hb => by
              rw [hbarS] at hb; obtain rfl := Option.some.inj hb; rw [← hrr]; exact hMflag0')
            preZ' (fun bar r hb hr => ?_)
          rw [hbar'] at hb; obtain rfl := Option.some.inj hb
          have hr' : r = flagM := Option.some.inj (hr.symm.trans (by rw [hbar0_eq'] at hMflag0; exact hMflag0))
          subst hr'
          obtain ⟨q, hq, hpin⟩ := barPin_held (npin := npin) (fz := fz) (R' := RR ar0 w0 (i + 1)) hnotPend_flag hflag_held
          exact ⟨BitVec.ofNat 64 0, by rw [hpin, hflag0' q hq], by decide⟩
      · -- `LeftTerm`: impossible
        exfalso
        obtain ⟨rfl, rfl⟩ := sil_det run st1 stop ⟨b', sb, h2.hsb, .inr ⟨by rw [at1.pc, hidx], hterm⟩⟩
        have hlt := (List.getElem?_eq_some_iff.mp hMk).1
        obtain ⟨eb, h⟩ := pos_uniq hMb h2.hsb (Nat.le_of_lt hlt) (Nat.le_refl _)
          (hMpc.symm.trans (at1.pc.trans (congrArg (blockPc X.f X.base b' + ·) hidx)))
        subst eb; omega
      · -- `RaisedAt` (`TakenPrim`)
        obtain ⟨z', t', a, hstep, hl, hq⟩ := id hrais
        obtain ⟨psr, st1', hzp, hrow, frn, frv⟩ := raisedAt_step hstep hl
        obtain ⟨t2, a2, ar2', ps2', w2', ins, uses, argsv, ara, arb, s3, -, hrow2, hins, huses, hsy, nov1, hnn, hec,
          hsym, nov2, tk, ha⟩ := raisedAt_exc h2 hrais
        rw [hrow] at hrow2
        have er := Result.ok_injective hrow2
        simp only [Prod.mk.injEq, certcheck_mach.path_check.RowOut.Left.injEq] at er
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := er
        have hnas : BeamcProofs.SsaSym.Ext.addSub ins = false := by
          rcases raised_callBif (hpc := hpc) (hpx := hpx) hA hs h1 h2 hrais with
            ⟨_, _, _, _, _, hcbR⟩ | ⟨_, _, _, hcbR⟩ <;>
          · obtain rfl := Option.some.inj (hins.symm.trans hcbR); rfl
        have hkey0 : ∃ key, certcheck_mach.path_check.barrier_key ins = ok (some key) := by
          rcases tk with ⟨-, -, key, -, -, -, -, -, hkey, -⟩ | ⟨-, -, key, -, -, -, -, hkey, -⟩ <;>
            exact ⟨key, hkey⟩
        obtain ⟨key0, hkey0⟩ := hkey0
        obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey0 hnas)
        obtain ⟨hse, hke⟩ := pos_uniq hMb h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hMk).1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hMpc.symm.trans at1.pc)
        have hins' := hins
        rw [hse, hke, hMk] at hins'
        obtain rfl := Option.some.inj hins'
        rcases tk with tkE | tkP
        · exfalso
          obtain ⟨hkE, hx, keyE, rE, ar3E, ps1E, w1E, ps2E, hkeyE, hpE, -, hlenE, -, hexE, -⟩ := tkE
          have htne := (prim_handler_ok S.struct small hMb hMk).1
          obtain ⟨bkey_op, -⟩ := mapGet_barrier_key hkeyE
          have hboE : certcheck_mach.path_check.is_prim_branch_only keyE.1 t' = ok true := by
            have hs3_ex : s3.exit = some tM := by
              unfold certcheck_mach.path_check.instr_sym at hsym
              simp only [Std.bind_ok] at hsym
              obtain ⟨b1, -, hsym⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
              cases b1
              · rw [if_neg Bool.false_ne_true] at hsym
                unfold ssa_sym.ssa.instr_sym_ext ssa_sym.ssa.instr_sym at hsym
                simp [core.option.Option.is_some, ssa_sym.ssa.other] at hsym
                rw [← hsym.1] at hx; cases hx
              · rw [if_pos rfl] at hsym
                obtain ⟨b2, -, hsym⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
                cases b2
                · rw [if_neg Bool.false_ne_true] at hsym
                  unfold ssa_sym.ssa.instr_sym_ext ssa_sym.ssa.instr_sym at hsym
                  simp [core.option.Option.is_some, ssa_sym.ssa.other] at hsym
                  rw [← hsym.1] at hx; cases hx
                · rw [if_pos rfl] at hsym
                  obtain ⟨v, -, hsym⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
                  obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hsym)
                  rfl
            have ht'_eq : t' = tM := Option.some.inj (hx.symm.trans hs3_ex)
            unfold certcheck_mach.path_check.is_prim_branch_only
            rw [bkey_op, if_pos rfl, ht'_eq]
            simp [bne, htne]
          -- `src_row` with `takes = true` routes `is_prim_branch_only = true` to `prim_bo_row`, not `exc_decide`.
          have hpair_eq : rE.val.length = s3.defs.val.length + 1 := by
            have h' := hrow
            unfold certcheck_mach.path_check.src_row at h'
            obtain ⟨blk0, hb0, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
            obtain ⟨hltb, hbeq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hb0
            have hsb0 : blk0 = sbM := by
              have hsb' := h2.hsb; rw [← h2.hbu, List.getElem?_eq_getElem hltb] at hsb'; exact hbeq.trans ((Option.some.inj hsb').trans hse)
            subst hsb0
            obtain ⟨ins0, hi0, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
            obtain ⟨hltk, hieq⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hi0
            have hi0' : ins0 = .Prim dsM .MapGetElements paM (some tM) := by
              have hMk' := hMk; rw [← hke] at hMk'; rw [List.getElem?_eq_getElem hltk] at hMk'; exact hieq.trans (Option.some.inj hMk')
            subst hi0'
            rw [huses, Std.bind_ok] at h'
            dsimp only at h'
            obtain ⟨⟨args1, ar1⟩, hsy1, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hsy.symm.trans hsy1))
            cases hov1 : ara.overflow
            case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov1 h') (fun e => by have := Result.ok_injective e; cases this)
            replace h' := BeamcProofs.SsaSym.Ext.iteB_f hov1 h'
            obtain ⟨b1, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
            cases hb1t : b1
            case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb1t h') (fun e => by have := Result.ok_injective e; cases this)
            replace h' := BeamcProofs.SsaSym.Ext.iteB_f hb1t h'
            obtain ⟨b2, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
            cases hb2t : b2
            case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hb2t h') (fun e => by have := Result.ok_injective e; cases this)
            replace h' := BeamcProofs.SsaSym.Ext.iteB_f hb2t h'
            obtain ⟨⟨s3', arb'⟩, hsym1, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (hsym.symm.trans hsym1))
            cases hov2 : arb.overflow
            case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov2 h') (fun e => by have := Result.ok_injective e; cases this)
            replace h' := BeamcProofs.SsaSym.Ext.iteB_f hov2 h'
            obtain ⟨k1, hk1, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
            have hk1_eq : k1 = s3.kind := by
              rcases BeamcProofs.SsaSym.Ext.arith_kind_cases hk1 with h'' | ⟨-, has, -⟩
              · exact h''
              · simp [BeamcProofs.SsaSym.Ext.addSub] at has
            rw [hk1_eq] at h'
            rcases hkE with hk1e | hk1e <;> (rw [hk1e] at h'; dsimp only at h')
            · obtain ⟨handler, hhh, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
              obtain ⟨bt, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
              cases hbt : bt
              case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hbt h') (fun e => by have := Result.ok_injective e; cases this)
              replace h' := BeamcProofs.SsaSym.Ext.iteB_f hbt h'
              simp only [hkeyE, Std.bind_ok, hpE, Std.bind_ok] at h'
              cases hov3 : ar3E.overflow
              case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h') (fun e => by have := Result.ok_injective e; cases this)
              replace h' := BeamcProofs.SsaSym.Ext.iteB_f hov3 h'
              have hhh' : handler = t' := by
                unfold certcheck_mach.path_check.exit_block at hhh
                rw [hx] at hhh
                exact (Result.ok_injective hhh).symm
              subst hhh'
              dsimp only at h'
              obtain ⟨b4, hb4, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
              rw [hboE] at hb4; cases Result.ok_injective hb4
              simp only [ite_true] at h'
              simpa [alloc.vec.Vec.deref] using (prim_bo_row_left_facts h').1
            · obtain ⟨handler, hhh, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
              obtain ⟨bt, -, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
              cases hbt : bt
              case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hbt h') (fun e => by have := Result.ok_injective e; cases this)
              replace h' := BeamcProofs.SsaSym.Ext.iteB_f hbt h'
              simp only [hkeyE, Std.bind_ok, hpE, Std.bind_ok] at h'
              cases hov3 : ar3E.overflow
              case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h') (fun e => by have := Result.ok_injective e; cases this)
              replace h' := BeamcProofs.SsaSym.Ext.iteB_f hov3 h'
              have hhh' : handler = t' := by
                unfold certcheck_mach.path_check.exit_block at hhh
                rw [hx] at hhh
                exact (Result.ok_injective hhh).symm
              subst hhh'
              dsimp only at h'
              obtain ⟨b4, hb4, h'⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h'
              rw [hboE] at hb4; cases Result.ok_injective hb4
              simp only [ite_true] at h'
              simpa [alloc.vec.Vec.deref] using (prim_bo_row_left_facts h').1
          have hlenE' : rE.val.length = s3.defs.val.length := by
            simpa [alloc.vec.Vec.len] using (congrArg UScalar.val hlenE).symm
          omega
        obtain ⟨-, hx, keyP, rP, ar3P, ps1P, w1P, hkeyP, hpP, nov3P, hisP, hboP⟩ := tkP
        obtain ⟨hlenP, -, -, -, hfreshP, ndP, hclP'⟩ := prim_bo_row_left_facts hboP
        have htt : tM = t' := by
          have hs3_ex : s3.exit = some tM := by
            unfold certcheck_mach.path_check.instr_sym at hsym
            simp only [Std.bind_ok] at hsym
            obtain ⟨b1, -, hsym⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
            cases b1
            · rw [if_neg Bool.false_ne_true] at hsym
              unfold ssa_sym.ssa.instr_sym_ext ssa_sym.ssa.instr_sym at hsym
              simp [core.option.Option.is_some, ssa_sym.ssa.other] at hsym
              rw [← hsym.1] at hx; cases hx
            · rw [if_pos rfl] at hsym
              obtain ⟨b2, -, hsym⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
              cases b2
              · rw [if_neg Bool.false_ne_true] at hsym
                unfold ssa_sym.ssa.instr_sym_ext ssa_sym.ssa.instr_sym at hsym
                simp [core.option.Option.is_some, ssa_sym.ssa.other] at hsym
                rw [← hsym.1] at hx; cases hx
              · rw [if_pos rfl] at hsym
                obtain ⟨v, -, hsym⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
                obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hsym)
                rfl
          exact Option.some.inj (hs3_ex.symm.trans hx)
        obtain ⟨bar1, hb1, hrrP, henvP, hreadP, hdecP⟩ := pair_barrier_shape hpP
        have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? = some { step, op, imm, args, results := resB2, epoch := st.epoch } := by
          rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbarS
        rw [hb1] at hbz; cases hbz
        have hmg_evn_unused : True := trivial
        simp only at hrrP
        have hflP1 : resB2.val[0]? = some flagM := by rw [hbar0_eq'] at hMflag0; exact hMflag0
        have hflP : rP.deref.val[0]? = some flagM := by simpa [alloc.vec.Vec.deref, hrrP] using hflP1
        rcases hMcase with ⟨-, -, -, -, -, -, hflag1, hflag_held, -⟩ |
          ⟨hmd, hpc', hregs', hsafe', ⟨sbT, htb, hpar⟩, hflag0', hflag_held⟩
        · -- Hit (`flag = 1`, `TakenPrim`): contradicts `hoff`!
          exfalso
          apply hoff
          obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
          have logP : BeamcProofs.SsaSym.Ext.Log ps1P = BeamcProofs.SsaSym.Ext.Log z.2.1 := by
            obtain ⟨_, held⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpP
            exact congrArg (·.1.1) held
          refine srcOff_of_prim_branch R0 ht hy hs hpc hsg hi hte hboP hflP (.inl rfl)
            (logP.trans logZ) (by
              have := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpP
              omega) (fun bar hb => by
              rw [hbarS] at hb; obtain rfl := Option.some.inj hb; rw [hbar0_eq'] at hMflag0; exact hMflag0)
            (by
              have F : BeamcProofs.RouteB.Checker.ArenaFrame.Fr z.1 ar3P :=
                (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
                  ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym).trans
                    (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpP))
              have F2 : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar3P z'.1 :=
                BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_bo_row _ hboP
              obtain ⟨_, _, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalkA, hbadA, -⟩ :=
                src_walk_of_accepted hA
              obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs' hs
              have nbE : ∀ e', fo ≠ .Bad e' := by
                intro e' he'; have := hbadA e' he'; subst this; exact src_walk_nv hwalkA he'
              obtain ⟨biE, gE, chE', last'⟩ := src_walk_trace hwalkA nbE hne
              have hno_bd := arOK_down (raised_fr (rtg_to_last h1 chE' last') last' nbE h2 hstep)
                (fin_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalkA)
              have gF : z.1.nodes.val <+: z'.1.nodes.val :=
                BeamcProofs.SsaSym.Ext.ext_prefix ((F.trans F2).2 hno_bd.1 (by have := hno_bd.2.1; omega))
              exact preZ.trans gF) (fun bar r hb hr => ?_)
          rw [hbar'] at hb; obtain rfl := Option.some.inj hb
          have hr' : r = flagM := Option.some.inj (hr.symm.trans (by rw [hbar0_eq'] at hMflag0; exact hMflag0))
          subst hr'
          obtain ⟨q, hq, hpin⟩ := barPin_held (npin := npin) (fz := fz) (R' := RR ar0 w0 (i + 1)) hnotPend_flag hflag_held
          exact ⟨BitVec.ofNat 64 1, by rw [hpin, hflag1 q hq], by decide⟩
        · -- Miss (`flag = 0`, `TakenPrim`): jump to `(tM.val, 0)` with `excVn = vn`
          have sync : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 t'.val 0 z'.1 z'.2.1 := by
            obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
            obtain ⟨bi1, ⟨psL, hs1, hbk, hbd⟩ | ⟨hs1, hbl⟩⟩ := raised_walk (rtg_to_last h1 chE last) last nb h2 hstep hl
            · rw [htt] at htb
              rw [bind_params_nil htb hpar ha] at hbd
              have hL : z'.2.1 = psL := by simpa using Result.ok_injective hbd
              rw [← hL] at hs1
              exact .inl ⟨hpc, hpx, .inr ⟨_, _, _, _, bi1, h1.tail hs1, hbk, .inl ⟨rfl, rfl, rfl⟩⟩⟩
            · obtain ⟨arm, harm, hfr⟩ := h2.harm
              obtain ⟨bb, hbb, hbv⟩ := Option.map_eq_some_iff.mp h2.blk
              rw [hbl] at harm hbb
              exact .inr ⟨hpc, hpx, _, t', a, bi1, false, h1.tail hs1,
                by unfold walkBody certcheck_mach.path_check.src_walk_loop1.body; simp, ha,
                ⟨bb, arm, fr, sb, t', hbb, harm, by rw [hbv]; exact h2.hsb, hfr, frn,
                  .inr ⟨dsM, paM, by rw [frv, ← htt]; exact hins⟩⟩, rfl, rfl⟩
          obtain ⟨⟨novL, bdL, fuL⟩, -, logL, -, -⟩ := src_sync_facts_of hA hs sync hnb0 (fun _ he => absurd he hne)
          obtain ⟨kids1, wf1, -⟩ := fuL _ (List.prefix_refl _)
          have p3 : BeamcProofs.SsaSym.Ext.absArena ar3P <+: BeamcProofs.SsaSym.Ext.absArena z'.1 :=
            (BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_bo_row _ hboP).2 novL (by simp only; omega)
          have pz3 : BeamcProofs.SsaSym.Ext.absArena z.1 <+: BeamcProofs.SsaSym.Ext.absArena ar3P :=
            ((BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
              ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym).trans
                (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpP))).2 nov3P
              (by have := p3.length_le; simp only; omega)
          have n01 : z.1.nodes.val <+: z'.1.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix (pz3.trans p3)
          have pendZ' : BeamcProofs.CertCheck.PendPin.PendVal (pwOf X RR H ci pi ar0 w0) z'.1 ps'
              (excVn psT ps' npin vn) Es := by
            intro y hy
            have hnb : ¬ BarRes psT ps' y := by
              rintro ⟨bar, hb, r, hr, rfl⟩
              obtain rfl := Option.some.inj (hbar0.symm.trans hb)
              exact notPend_res r hr hy
            have heq : excVn psT ps' npin vn y = vn y := by
              unfold excVn; rw [ite_eq_right (fun c => hnb c.2.1)]
            rw [heq]
            exact (pendZ.of_push n01 hps_b.1 hps_b.2) y hy
          have typed1 := typed_of_accepted hA _ _ _ hs _ _ _ _ sync
          have hmg_link_miss : BeamcProofs.CertCheck.CutWalk.ValLinkV z'.1 z'.1 (excVn psT ps' npin vn) Es ∧
              BeamcProofs.CertCheck.CutWalk.VnIn z'.1 (excVn psT ps' npin vn) := by
            obtain ⟨gl, gv⟩ := ValLinkV.grow n01 vin' link'
            refine ⟨fun i t v hi hv => ?_, fun i x hv => ?_⟩
            · unfold excVn at hv
              split at hv
              · rename_i hc
                simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hv
                obtain ⟨w, -, rfl, rfl⟩ := hv
                obtain ⟨bar, hb, r, hr, rfl⟩ := hc.2.1
                obtain rfl := Option.some.inj (hbar0.symm.trans hb)
                refine .inr ⟨rfl, ⟨_, rfl⟩, ?_⟩
                rcases pendZ r.val hc.1 with ⟨j, hj⟩ | ⟨k', ⟨u, hu, rfl⟩, hEs, hvn_eq⟩
                · exact .inr ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj, hnames.2.1 j.val⟩
                · have hvnr := hc.2.2.1
                  rw [hvnr] at hvn_eq
                  have hpw0 : (pwOf X RR H ci pi ar0 w0).val u.val = none := by
                    cases h : (pwOf X RR H ci pi ar0 w0).val u.val <;> simp [h] at hvn_eq ⊢
                  exact .inl ⟨u, BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hu, hEs.trans hpw0⟩
              · exact gl i t v hi hv
            · unfold excVn at hv
              split at hv
              · rename_i hc
                obtain ⟨bar, hb, r, hr, rfl⟩ := hc.2.1
                obtain rfl := Option.some.inj (hbar0.symm.trans hb)
                rcases pendZ r.val hc.1 with ⟨j, hj⟩ | ⟨k', ⟨u, hu, rfl⟩, -, -⟩
                · exact (List.getElem?_eq_some_iff.mp (BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hj)).1
                · exact (List.getElem?_eq_some_iff.mp (BeamcProofs.CertCheck.AddSound.prefix_getElem? n01 hu)).1
              · exact gv i x hv
          have hnd_miss : DeadIsMapGet z'.1 z'.2.1 ps' (excVn psT ps' npin vn) Es := by
            have hread_miss : ReadableSub z'.2.1 z.2.1 := fun w hw => by
              rw [hzp] at hw
              have hw' := (hclP'.2.2 w hw).1
              dsimp only at hw'
              rw [hreadP] at hw'
              exact hw'
            have hndZ : DeadIsMapGet z.1 z.2.1 psT vn Es :=
              deadIsMapGet_of_env gz vin hnd hreadZ (by
                have hlen : (BeamcProofs.SsaSym.Ext.absArena z.1).length = z.1.nodes.val.length := List.length_map _
                have hnone : BeamcProofs.SsaSym.NONE = 4294967295 := rfl
                omega) at1.env
            have hbar_op : ∃ bar, ps'.bars.val[psT.bars.val.length]? = some bar ∧
                bar.op = certcheck_mach.path_check.B_PRIM ∧ bar.imm.val[0]? = some 11#u64 := by
              obtain ⟨bar, hb, hop, himm⟩ := pair_barrier_op_cr hpP
              obtain ⟨bkey_op, bkey_imm⟩ := mapGet_barrier_key hkeyP
              have hbq : bar = bar0 := by
                have hb' := hb
                rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbarS] at hb'
                have h := Option.some.inj hb'.symm
                rw [hbar0_eq']
                exact h
              subst hbq
              refine ⟨bar, hbar0, hop.trans bkey_op, by rw [himm]; exact bkey_imm⟩
            have hres_fresh : ∀ r ∈ bar0.results.val, ∀ u, z'.1.nodes.val[r.val]? ≠ some (.Val u) := by
              intro r hr u hu
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
              cases idx with
              | zero =>
                obtain ⟨kf, hkf⟩ := hMflagF
                have hfl_eq : bar0.results.val[0]'hidx = flagM :=
                  Option.some.inj ((List.getElem?_eq_getElem hidx).symm.trans hMflag0)
                rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hkf
                obtain ⟨nd, hnd', hof⟩ := (by simpa [Option.map_eq_some_iff] using hkf :
                  ∃ nd, ar2.nodes.val[flagM.val]? = some nd ∧
                    BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf nd = .Fresh kf)
                have hpre21 : ar2.nodes.val <+: z'.1.nodes.val := pre2.trans (preZ.trans n01)
                have h0'' := BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre21 hnd'
                rw [hfl_eq] at hu
                rw [h0''] at hu; obtain rfl := Option.some.inj hu; cases hof
              | succ j =>
                have hres_eq : rP.deref.val = bar0.results.val := by
                  simp [alloc.vec.Vec.deref, hrrP, hbar0_eq']
                have hj_lt : j < (rP.deref.val.drop 1).length := by
                  simp only [List.length_drop, hres_eq]; omega
                have hmem : bar0.results.val[j + 1]'hidx ∈ rP.deref.val.drop 1 := by
                  have he : (rP.deref.val.drop 1)[j]'hj_lt = bar0.results.val[j + 1]'hidx := by
                    simp [hres_eq]
                  rw [← he]
                  exact List.getElem_mem hj_lt
                obtain ⟨k', hk'⟩ := hfreshP _ hmem
                rw [hk'] at hu; cases hu
            intro i t v hd hv
            by_cases hbr_i : BarRes psT ps' i
            · obtain ⟨bar, hb, r, hr, rfl⟩ := hbr_i
              obtain ⟨bar', hb', hop, himm⟩ := hbar_op
              obtain rfl : bar = bar' := Option.some.inj (hb.symm.trans hb')
              have hbq0 : bar = bar0 := Option.some.inj (hb.symm.trans hbar0)
              exact ⟨⟨bar, List.mem_of_getElem? hb, hop, himm, r, hr, rfl⟩,
                fun u hu => absurd hu (hres_fresh r (hbq0 ▸ hr) u)⟩
            · have hv_old : vn i = some (t, v) := by
                unfold excVn at hv; rw [ite_eq_right (fun c => hbr_i c.2.1)] at hv; exact hv
              have h0 := deadIsMapGet_of_env (regs := σ'.frame.regs) n01 vin' hndZ hread_miss (by
                have hlen : (BeamcProofs.SsaSym.Ext.absArena z'.1).length = z'.1.nodes.val.length := List.length_map _
                have hnone : BeamcProofs.SsaSym.NONE = 4294967295 := rfl
                omega) (by
                  rw [hzp]
                  exact BeamcProofs.SsaSym.Ext.envDenote_edge
                    (BeamcProofs.SsaSym.Ext.envDenote_cleared
                      (BeamcProofs.SsaSym.Ext.envDenote_keep (ps' := { ps1P with next_dec := ndP }) at1.env henvP hreadP)
                      hclP')
                    (pz3.trans p3)
                    ⟨sb, h2.hsb, .inr (.inl ⟨_, tM, by rw [← hse, ← hke] at hMk; exact hMk, rfl, by rw [htt],
                      (List.getElem?_eq_some_iff.mp htb).1⟩)⟩
                    (by rw [← htt]; exact htb) S.uniq
                    (by simp [hpar])
                    (fun w _ => ⟨rfl, by rw [hregs']⟩)
                    rfl
                    (by simp [hpar])) i t v hd hv_old
              exact ⟨by obtain ⟨bar, hb, hop, hi', r, hr, rfl⟩ := h0.1
                        exact ⟨bar, by rw [hbars]; exact List.mem_append_left _ hb, hop, hi', r, hr, rfl⟩, h0.2⟩
          refine .inl ⟨t'.val, 0, z'.1, z'.2.1, Es, σ', Lag.refl σ', sync, by rw [hbars, hq, hn]; simp,
            hmd.trans at1.md, by rw [← htt, hpc', Nat.add_zero], by
              rw [hzp]
              exact BeamcProofs.SsaSym.Ext.envDenote_edge
                (BeamcProofs.SsaSym.Ext.envDenote_cleared
                  (BeamcProofs.SsaSym.Ext.envDenote_keep (ps' := { ps1P with next_dec := ndP }) at1.env henvP hreadP)
                  hclP')
                (pz3.trans p3)
                ⟨sb, h2.hsb, .inr (.inl ⟨_, tM, by rw [← hse, ← hke] at hMk; exact hMk, rfl, by rw [htt],
                  (List.getElem?_eq_some_iff.mp htb).1⟩)⟩
                (by rw [← htt]; exact htb) S.uniq
                (by simp [hpar])
                (fun w _ => ⟨rfl, by rw [hregs']⟩)
                rfl
                (by simp [hpar]),
            S.envT, S.literals, hnames, hmg_link_miss, hnd_miss, pendZ', ?_,
            at1.reach.tail ⟨sb, h2.hsb, .inr (.inl ⟨_, tM, by rw [← hse, ← hke] at hMk; exact hMk, rfl, by rw [htt], (List.getElem?_eq_some_iff.mp htb).1⟩)⟩, hsafe'⟩
          have hdec1 : z'.2.1.decided = z.2.1.decided := by
            obtain ⟨⟨_, _, hc⟩, -⟩ := hclP'
            rw [hzp]; dsimp only; rw [hc]; exact hdecP
          refine ⟨(at1.ok.2.2.2.1.«prefix» (pz3.trans p3)).dec (BeamcProofs.SsaSym.Ext.NewDec.of_eq hdec1), ?_⟩
          intro s0 lit pol ep hle hlt
          have lg : BeamcProofs.SsaSym.Ext.Log z'.2.1 = BeamcProofs.SsaSym.Ext.Log z.2.1 := logL.trans logZ.symm
          simp only [Prod.mk.injEq] at lg
          have hle' : certcheck_mach.path_check.lit_ep_of z.2.1 s0 = ok (some (lit, pol, ep)) := by
            rw [← hle]
            simp only [certcheck_mach.path_check.lit_ep_of, certcheck_mach.path_check.lit_ep_of_loop,
              certcheck_mach.path_check.lit_ep_of_loop.body, lg.2.2.1]
          have ok1 := epochOk_at at1.ok hb1 hle' (by dsimp only; omega)
          exact EpochOk.lits lg.2.1 lg.2.2.1 lg.2.2.2.1 lg.2.2.2.2.1 lg.2.2.2.2.2
            (ok1.extend n01 at1.ok.1 kids1 wf1 typed1 S.envT)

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
    refine .inl ⟨land, fun d r hd hr q hq => ?_⟩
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
    obtain ⟨_, _, _, _, _, h⟩ := ho
    cases h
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

/-- A row whose instruction has `barrier_no_exc ins = ok true` cannot be a `RaisedAt` row. -/
theorem not_raised_of_no_exc {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 wS0 : Std.U64}
    {psS0 : certcheck_mach.path_check.P}
    (hA : Accepted X pi ci ar0 w0) (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    {hpc : pi.val < X.cert.cut.paths.val.length} {hpx : pi.val < X.cert.paths.val.length}
    {x' : WSt} {b' : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock} {bu : Std.Usize} {fr : Std.U32}
    {z : BState} {si : BeamcCore.Opt.ssa.SsaInstr}
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
      X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z)
    (hrais : RaisedAt X.f X.cert.paths.val[pi.val] sb bu fr z)
    (hins : sb.instrs.val[z.2.2.2.1.val]? = some si)
    (hno_exc : certcheck_mach.path_check.barrier_no_exc si = ok true) : False := by
  rcases raised_callBif (hpc := hpc) (hpx := hpx) hA hs h1 h2 hrais with
    ⟨d, m, fn, xs, t, hcb⟩ | ⟨ds, pa, t, hpr⟩
  · have := Option.some.inj (hins.symm.trans hcb); subst this
    simp [certcheck_mach.path_check.barrier_no_exc, _root_.core.option.Option.is_none] at hno_exc
  · have := Option.some.inj (hins.symm.trans hpr); subst this
    simp [certcheck_mach.path_check.barrier_no_exc, _root_.core.option.Option.is_none] at hno_exc

/-- Given a barrier step `(step, ss) ∈ px.pairs` with `src_row_at ss = some (b, k0, false)`,
any `RowAt` state `z` paired with `step` at `psT.bars.length` sits at `(b.val, k0.val)`. -/
theorem rowAt_pos_of_step {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 wS0 : Std.U64}
    {psS0 psT : certcheck_mach.path_check.P} {step ss : Std.U32}
    {b k0 : Std.Usize} {x' : WSt} {b' : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}
    {bu : Std.Usize} {fr : Std.U32} {z : BState}
    (hA : Accepted X pi ci ar0 w0) (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hpair : (step, ss) ∈ X.cert.paths.val[pi.val].pairs.val)
    (hrow : certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss =
      ok (some (b, k0, false)))
    (h1 : Relation.ReflTransGen (ContStep (walkBody X.f X.cert.paths.val[pi.val]
      X.cert.cut.paths.val[pi.val])) (arS0, psS0, wS0, .Bad certcheck.CC_END, 0#usize, true) x')
    (h2 : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z)
    (hpz : X.cert.paths.val[pi.val].pairs.val[psT.bars.val.length]? = some (step, z.2.1.step))
    (hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val))
    (hk : z.2.2.2.1.val < sb.instrs.val.length)
    (runs : fr ≠ ssa_sym.sym.NONE → z.2.2.2.1.val ≤ fr.val) :
    b' = b.val ∧ z.2.2.2.1.val = k0.val := by
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he; have := h2.blk; rw [he] at this; simp at this
  obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
  have rest := rtg_to_last h1 chE last
  have huniq := step_pairs_uniq (step := step) hA hs hpc hpx hne hpwS
  obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp hpair
  have hss_eq : z.2.1.step = ss :=
    huniq psT.bars.val.length j z.2.1.step ss hpz (by rw [List.getElem?_eq_getElem hj, hjp])
  rw [← hss_eq] at hrow
  obtain ⟨b'', k'', l'', heq, eb, ek⟩ := rowAt_pos_of_start hs h1 rest nb h2 hk runs hrow
  simp only [Option.some.injEq, Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl, _⟩ := heq
  exact ⟨eb.symm, ek.symm⟩

/-- **Post-barrier source witness at a non-exception paired barrier row** (`barrier_no_exc si0 = ok true`):
rules out `CallRaised`, `CallMapGet`, `LeftAt`, and `RaisedAt`, pins the barrier row to `(b0, k0)` via
`rowAt_pos_of_step`, and returns the `SrcRows` / `EnvDenote` / `ValLinkV` / `DeadIsMapGet` / `SafeFrom`
data at `(b0, k0 + 1)` directly from `SrcBarRow.srcPart_barrier_row` (plus `SrcPart`). -/
theorem srcPart_barrier_post_back (R0 : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length)
    (hsg : ci.val < X.segs.val.length)
    (sf : SegFwd X.segs.val[ci.val]) {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL)
    (fa2 : Facts ar2) (uq : ValUniq ar2) (ba : Below (ar, st)) (pfB : PendFree psT psT.lits (ar, st))
    (pf' : PendFree ps' ps'.lits (ar2, st2))
    {RR : BeamcCore.Opt.ssa_sym.sym.Arena → Std.U64 → Nat → Reads} {H : Nat → HeapView}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {σs σ1 σ' : State World}
    {rv : Std.U32 → FullVal → Prop}
    (src : SrcPart X c σs pi ci ar0 w0 psT vn (pwOf X RR H ci pi ar0 w0) y.2.1.epoch.val rv)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {Vw : HeapView → Prop}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {npin fz : Nat → Option (BitVec 64)}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnv X entryCsr pin ma Vw y psT) Zn RT hv cm ma vn npin
      psT.lits (y.1, y.2.1)) (fa : Facts ar) (lk : X.LinkOk) (lf : X.LitFacts)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (termL : ∀ w v, LaneRepr hv .Term w v → valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    {trs : BeamcProofs.Spec.Trace} (run : ResVia (Quiet X.f X.base X.m) X.runtime X.code σs trs σ1)
    (stop : AtBarrier X.f X.base σ1)
    (back : ∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar →
      CallEnd X (wArena ar2) (H (i + 1)) (RR ar0 w0 (i + 1)) st2 bar.results.val σ1 σ')
    {ss : Std.U32} {b0 k0 k_cont : Std.Usize} {sb0 : BeamcCore.Opt.ssa.SsaBlock}
    {si0 : BeamcCore.Opt.ssa.SsaInstr}
    {ok_k : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    (hpair : (step, ss) ∈ X.cert.paths.val[pi.val].pairs.val)
    (hrow : certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss =
      ok (some (b0, k0, false)))
    (hblk : X.f.blocks.val[b0.val]? = some sb0)
    (hinstr : sb0.instrs.val[k0.val]? = some si0)
    (hno_exc : certcheck_mach.path_check.barrier_no_exc si0 = ok true)
    (hbk : certcheck_mach.path_check.barrier_key si0 = ok (some ok_k))
    (hkval : k_cont.val = k0.val + 1) :
    SrcPart X c σ' pi ci ar0 w0 ps' (excVn psT ps' npin vn) (pwOf X RR H ci pi ar0 w0) st2.epoch.val
        (LeftWord (H (i + 1)) (barPin ps' npin fz st2 (RR ar0 w0 (i + 1)))) ∧
    ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∃ arS psS, ∃ (Es : Env) (σp : State World),
        SrcRows X pi (cutBlock X c) arS0 psS0 wS0 b0.val k_cont.val arS psS ∧
        psS.next_pair.val = ps'.bars.val.length ∧
        σp.currentModule = X.m ∧ σp.frame.point.pc = blockPc X.f X.base b0.val + k_cont.val ∧
        BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS) Es X.f X.entry psS σp.frame.regs (b0.val, k_cont.val) ∧
        EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
        (ValLinkV arS arS (excVn psT ps' npin vn) Es ∧ VnIn arS (excVn psT ps' npin vn)) ∧
        DeadIsMapGet arS psS ps' (excVn psT ps' npin vn) Es ∧
        BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σp := by
  have no2 : ar2.overflow = false := fa2.2.2.1
  obtain ⟨vals, ar1, res, terms, hv, L1, hfin, hbars⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
  obtain ⟨bar0, hbar0⟩ : ∃ bar, ps'.bars.val[psT.bars.val.length]? = some bar := by
    rw [hbars]; exact ⟨_, List.getElem?_concat_length⟩
  have B := back bar0 hbar0
  have core_row : ∀ (land : ∀ (Es : Env) (b' : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (z : BState)
      (σ1' : State World) (tr1 : BeamcProofs.Spec.Trace),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1' →
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] →
      SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1' →
      X.f.blocks.val[b']? = some sb → z.2.1.next_pair.val = psT.bars.val.length →
      b' = b0.val → z.2.2.2.1.val = k0.val →
      ∀ ins key, sb.instrs.val[z.2.2.2.1.val]? = some ins →
        certcheck_mach.path_check.barrier_key ins = ok (some key) →
        BeamcProofs.SsaSym.Ext.addSub ins = false →
        (SrcRet X.runtime X.code X.entry ins σ1' σ' ∧
          (∀ d r, verifierDestinations ins = [d] →
            (∃ bar, ps'.bars.val[psT.bars.val.length]? = some bar ∧ bar.results.val = [r]) →
            Pend psT r.val → ¬ Pend ps' r.val → ValAt ar r.val d.val →
            (pwOf X RR H ci pi ar0 w0).val d.val = σ'.frame.regs (slot X.entry d))) ∨
          ExcRet X psT ps' ar (pwOf X RR H ci pi ar0 w0) ins σ1' σ'),
      ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
      ∃ b k arS psS, ∃ (Es : Env) (σp : State World),
        Lag X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS σ' σp ∧
        SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS ∧
        psS.next_pair.val = ps'.bars.val.length ∧
        σp.currentModule = X.m ∧ σp.frame.point.pc = blockPc X.f X.base b + k ∧
        BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS) Es X.f X.entry psS σp.frame.regs (b, k) ∧
        EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
        (ValLinkV arS arS (excVn psT ps' npin vn) Es ∧ VnIn arS (excVn psT ps' npin vn)) ∧
        DeadIsMapGet arS psS ps' (excVn psT ps' npin vn) Es ∧
        PendVal (pwOf X RR H ci pi ar0 w0) arS ps' (excVn psT ps' npin vn) Es ∧
        EpsOk X.linked X.f Es arS psS st2.epoch.val ∧
        BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b, k) ∧
        BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σp ∧
        b = b0.val ∧ k = k_cont.val ∧
        SrcRows X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS := by
    intro land arS0 psS0 wS0 hs
    have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
    have hep : st.epoch = y.2.1.epoch := by
      have ev := BeamcProofs.CertCheck.WalkRecord.iter_evEp R0 hi (.inr (fun k hk => by cases hk))
        (.inr ⟨.inl hy, rfl⟩)
      rcases ev with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
      · cases hk
      · exact UScalar.eq_of_val_eq h
    have pre : y.1.nodes.val <+: ar.nodes.val :=
      rtg_grow R0 gcG (f := X.f) (bar_cont := alloc.vec.Vec.deref (alloc.vec.Vec.new _)) (smf_allow := alloc.vec.Vec.deref (alloc.vec.Vec.new _))
        (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
        (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
    obtain ⟨-, -, ⟨-, pre2⟩, hnb0, ⟨resB, hbarB⟩, -⟩ := barrier_epochs R0 gcG ht hy hs hpc hsg hi hte
    rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, σp, sil, sy, hnp, hmod, hpcσ, env, envT, hlit,
      hnames, ⟨link, vin⟩, hnd, pend, eps, reach, safe⟩ |
      ⟨-, -, -, -, -, -, psS, -, -, -, -, -, -, -, -, -, -, g5, g6, -, -, -, g10, -⟩
    swap
    · exfalso
      have hlt := (List.getElem?_eq_some_iff.mp hbarB).1
      have hbars_eq : psS.bars = psS0.bars := congrArg (·.1) g10
      rw [hbars_eq] at g6
      omega
    have S := stat Es envT hlit hnames
    obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma) (Vw := Vw) hep al pre
      hlit hnames
    obtain ⟨hpx', x', b', sb, bu, fr, z, σ1', tr1, h1, h2, h5, hn, st1, er1, at1, -, g, pk1, hreadZ⟩ :=
      barrier_ready R0 gcG hA ht hy hpc hsg hi hte
        (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh fa side aliveLt nnv termL hs sy hnp
        hmod hpcσ env S link eps reach safe (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
    obtain ⟨tr1', st1', er1', -⟩ := sil.1.andThen st1 er1 pk1
    have syZ : SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b' z.2.2.2.1.val z.1 z.2.1 :=
      srcSync_row (hpc := hpc) (hpx := hpx') h1 h2
    have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
      intro he; have := h2.blk; rw [he] at this; simp at this
    obtain ⟨⟨nov, bd, -⟩, -, logZ, curZ, -⟩ := src_sync_facts_of hA hs syZ hnb0 (fun _ he => absurd he hne)
    have gz : arS.nodes.val <+: z.1.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix (g.2 nov (by omega))
    obtain ⟨link', vin'⟩ := ValLinkV.grow gz vin link
    have hndZ : DeadIsMapGet z.1 z.2.1 psT vn Es :=
      deadIsMapGet_of_env gz vin hnd hreadZ (by
        have hlen : (BeamcProofs.SsaSym.Ext.absArena z.1).length = z.1.nodes.val.length := List.length_map _
        have hnone : BeamcProofs.SsaSym.NONE = 4294967295 := rfl
        omega) at1.env
    have hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
      have ht_cp := ht; unfold TgtAt at ht_cp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _bc, _sa, hsr', hal', hpr', htr', hsm', hbf', hbc', _hsa', _hwS⟩ := ht_cp
      have hs_cp := hs
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, psET, _, _, _, _, _, _, _, _, _, _, _, _, _bcS, _saS, hsrS, halS, hprS, htrS, hsmS, hbcS, _hsaS, hbfS, hloopS, -, -, -, -, -, -, hpsS0_eq⟩ := hs_cp
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.startRun_det hsrS hsr'
      obtain rfl := AliveRun.det hal' halS
      rw [hpr'] at hprS; simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hprS
      obtain ⟨rfl, rfl⟩ := hprS
      rw [htr'] at htrS; obtain rfl := Result.ok_injective htrS
      rw [hsm'] at hsmS; obtain rfl := Result.ok_injective hsmS
      rw [hbf'] at hbfS; obtain rfl := Result.ok_injective hbfS
      rw [hbc'] at hbcS; obtain rfl := Result.ok_injective hbcS
      obtain ⟨nET, _, _, -, wET⟩ := BeamcProofs.CertCheck.CutWalk.path_loop1_walk hloopS
      obtain ⟨_, _, crun⟩ := ct
      have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
          { step := 0#u32, choice := 0#u32 } tr := by
        unfold CurRun; simpa [BeamcProofs.Ssa.deref_val] using crun
      rw [show psS0.bars = psET.bars from congrArg (·.bars) hpsS0_eq]
      exact BeamcProofs.CertCheck.CutWalk.bars_pairwise_lt sf wET rfl cr0 rfl
    rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, ar', ps1, w', hterm, hst, hnp1⟩ | hrais
    · have hpos : b' = b0.val ∧ z.2.2.2.1.val = k0.val := by
        have hleft := h2.left; obtain ⟨az, pz, wz, kz, lz⟩ := z; simp only at hleft; subst hleft
        obtain ⟨-, -, takes, r, a, ps1, w1, left1, st1', k1, -, hrowZ, hl1, -, hk1, rfl⟩ := blk_cont hstep
        simp only at hl; subst hl
        obtain rfl := row_left_none hl1
        cases takes with
        | true => exact absurd hrowZ BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
        | false =>
          obtain ⟨blk, ins', uses, argsv, a1, hbk', hins', -, -, -, -, -, s3, a2, -, -, hresB⟩ :=
            BeamcProofs.SsaSym.Ext.src_row_barrier hrowZ (fun e => by rw [e] at hq; simp at hq)
          have hsb_eq : blk = sb := Option.some.inj (hbk'.symm.trans (by rw [h2.hbu]; exact h2.hsb))
          subst hsb_eq
          have hpb_ex : ∃ (a_m : BeamcCore.Opt.ssa_sym.sym.Arena) (rr : alloc.vec.Vec Std.U32)
              (a3 : BeamcCore.Opt.ssa_sym.sym.Arena) (q : certcheck_mach.path_check.P) (w2 : Std.U64)
              (key' : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId) (wm : Std.U64),
              certcheck_mach.path_check.pair_barrier a_m X.f X.cert.paths.val[pi.val] pz key' wm =
                ok (some rr, a3, q, w2) := by
            rcases hresB with ⟨_, key', psp, a3p, rr, w1p, psq, a3, _, hpb, _⟩ | ⟨_, key', psp, a3p, rr, w1p, _, _, hpb, _⟩
            · exact ⟨_, rr, a3p, psp, w1p, key', _, hpb⟩
            · exact ⟨_, rr, a3p, psp, w1p, key', _, hpb⟩
          obtain ⟨a_m, rr, a3, q, w2, key', wm, hpb⟩ := hpb_ex
          obtain ⟨barz, hbz, hpz, -⟩ := pair_barrier_pairs hpb
          have est : barz.step = step := by
            rw [show pz.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbarB] at hbz
            have hbeq := Option.some.inj hbz
            exact congrArg (·.step) hbeq.symm
          rw [est, hn] at hpz
          obtain ⟨r1, r2, -, -⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
          have runs : fr ≠ ssa_sym.sym.NONE → kz.val ≤ fr.val := fun hneF =>
            Nat.le_of_not_lt fun hlt => r2 h2.left fr.val (Nat.zero_le _) hlt ⟨hneF, rfl⟩
          exact rowAt_pos_of_step hA hs hpc hpx' hpair hrow h1 h2 hpz hpwS
            (List.getElem?_eq_some_iff.mp hins').1 runs
      have hres_row := srcPart_barrier_row (c := c) (npin := npin) R0 gcG hA ht hpc hsg sf ct hi hte no2 hs
        S hnames (.refl _) h1 h2 hstep hl hq hn at1 link' vin' hndZ
        (pend.of_push gz rfl fun _ hb => hb)
        fun ins' key' hins' hkey' h => land Es b' sb z σ1' tr1' st1' er1' at1 h2.hsb hn hpos.1 hpos.2 ins' key' hins' hkey'
          ((h.resolve_left na).resolve_left nm)
      obtain ⟨b, k, arS', psS', Es', σp', hlag', hsync', hnp', hmod', hpc', hden', envT', hlit', hnames',
        hvl', hnd', hpv', heps', hpr', hsafe', hb_eq, hk_eq, hrows'⟩ := hres_row
      exact ⟨b, k, arS', psS', Es', σp', hlag', hsync', hnp', hmod', hpc', hden', envT', hlit', hnames',
        hvl', hnd', hpv', heps', hpr', hsafe', hb_eq.trans hpos.1, by omega, hrows'⟩
    · exfalso
      obtain ⟨r1, r2, -, -⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
      have hne_fb : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
        intro he; have := h2.blk; rw [he] at this; simp at this
      obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx' hne_fb
      have rest := rtg_to_last h1 chE last
      obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
      have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
        rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
      obtain ⟨cnt, paired⟩ := walk_count h1 nb c0
        ⟨by dsimp only; omega, fun jj hjj => by dsimp only at hjj; omega⟩ rest h2.going
      obtain ⟨arm', harm', hfr'⟩ := h2.harm
      obtain ⟨iw, hiw, hbw⟩ := Option.map_eq_some_iff.mp h2.blk
      have hsb_bu : X.f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
      have hpb_ex : ∃ (ar_m : BeamcCore.Opt.ssa_sym.sym.Arena) (key_m : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
          (rr_m : alloc.vec.Vec Std.U32) (wm : Std.U64),
          certcheck_mach.path_check.pair_barrier ar_m X.f X.cert.paths.val[pi.val] z.2.1 key_m wm =
            ok (some rr_m, ar', ps1, w') := by
        rcases id hterm with ⟨m, fn, bargs, hterm_eq⟩ | ⟨m, fn, bargs, hterm_eq⟩ | ⟨fn, bargs, hterm_eq⟩
        · obtain ⟨_, _, _, _, hpb, -⟩ :=
            BeamcProofs.SsaSym.Ext.src_term_bif hst hsb_bu hterm_eq
          exact ⟨_, _, _, _, hpb⟩
        · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
            BeamcProofs.SsaSym.Ext.src_term_apply hst (fun _ h => by cases h) hsb_bu hterm_eq
          exact ⟨_, _, _, _, hpb⟩
        · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
            BeamcProofs.SsaSym.Ext.src_term_fun hst (fun _ h => by cases h) hsb_bu hterm_eq
          exact ⟨_, _, _, _, hpb⟩
      obtain ⟨ar_m, key_m, rr_m, wm, hpb⟩ := hpb_ex
      obtain ⟨barz, hbz, hpz, -⟩ := pair_barrier_pairs hpb
      have est : barz.step = step := by
        rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbarB] at hbz
        have hbeq := Option.some.inj hbz
        exact congrArg (·.step) hbeq.symm
      rw [est, hn] at hpz
      have huniq := step_pairs_uniq (step := step) hA hs hpc hpx' hne_fb hpwS
      obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp hpair
      have hss_z : z.2.1.step = ss :=
        huniq psT.bars.val.length j z.2.1.step ss hpz (by rw [List.getElem?_eq_getElem hj, hjp])
      have hrow_z : certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] z.2.1.step =
          ok (some (b0, k0, false)) := by rwa [hss_z]
      have hfr_none : fr = ssa_sym.sym.NONE := by
        by_cases he : fr = ssa_sym.sym.NONE
        · exact he
        · rcases failure_row_lt hfr' with h | hlt
          · exact h
          · have hle := Nat.le_of_not_lt fun h => r2 h2.left fr.val (Nat.zero_le _) h ⟨he, rfl⟩
            have := hidx
            omega
      obtain ⟨_, _, arS0', psS0', wS0', foE, arE, psE, wE, hsE, hwalkE, hbadE, _⟩ := src_walk_of_accepted hA
      obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hsE
      have nbE : ∀ e, foE ≠ .Bad e := by
        intro e he; have := hbadE e he; subst this; exact src_walk_nv hwalkE he
      obtain ⟨biE, gE, chE', lastE⟩ := src_walk_trace hwalkE nbE hne_fb
      have restE := rtg_to_last h1 chE' lastE
      obtain ⟨-, -, -, -, e5, -, -⟩ := walk_exit_tail restE lastE nbE h2 hidx hterm hst
      simp only at e5
      have hstep1 : ps1.step.val = z.2.1.step.val :=
        congrArg (·.2.val) (BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb).2
      have hfit : z.2.1.step.val + 1 < 4294967296 := by
        have hltE : psE.step.val < 4294967296 := by scalar_tac
        rw [e5] at hltE
        omega
      have hnone := src_row_at_term cnt hiw (by rw [hbw]; exact h2.hsb)
        harm' (by rw [← hfr_none]; exact hfr') (by rw [hidx] at r1; simpa using r1) hfit hrow_z
      cases hnone
    · exfalso
      obtain ⟨tR, aR, arR', psR', wR', ins, usesR, argsR, ar1R, ar2R, s3R, ⟨zR', hstepR, _⟩, hrowR, hins,
        _, _, _, _, _, _, _, htR, _⟩ := raisedAt_exc h2 hrais
      obtain ⟨arm, harm, hfr⟩ := h2.harm
      obtain ⟨r1, r2, -, r4⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
      have hne_fb : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
        intro he; have := h2.blk; rw [he] at this; simp at this
      obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx' hne_fb
      have rest := rtg_to_last h1 chE last
      obtain ⟨s0, p0, q0⟩ := srcStart_zero hs
      have c0 : Cnt X.f X.cert.cut.paths.val[pi.val] (0#usize : Std.Usize).val psS0.step.val := by
        rw [s0]; first | exact Cnt.zero | simpa using (Cnt.zero (f := X.f) (pc := X.cert.cut.paths.val[pi.val]))
      obtain ⟨cnt, paired⟩ := walk_count h1 nb c0
        ⟨by dsimp only; omega, fun jj hjj => by dsimp only at hjj; omega⟩ rest h2.going
      obtain ⟨iw, hiw, hbw⟩ := Option.map_eq_some_iff.mp h2.blk
      obtain ⟨hfr_ne, hfr_eq⟩ : fr ≠ ssa_sym.sym.NONE ∧ z.2.2.2.1.val = fr.val := by
        obtain ⟨zR0, tR0, aR0, hstepR0, hlR0, _⟩ := hrais
        have hleft := h2.left; obtain ⟨az, pz, wz, kz, lz⟩ := z; simp only at hleft; subst hleft
        obtain ⟨-, -, takes, rR, ar1R', ps1R', w1R', left1R', st1R', k1R', htake, hrowZ, hleft1R, -, -, rfl⟩ := blk_cont hstepR0
        simp only at hlR0; subst hlR0
        cases rR with
        | Next => simp [certcheck_mach.path_check.row_left] at hleft1R
        | Bad e => simp [certcheck_mach.path_check.row_left] at hleft1R
        | Left t' a' =>
          cases takes with
          | false => exact absurd hrowZ BeamcProofs.SsaSym.Ext.src_row_not_left
          | true =>
            have h := htake.mp rfl
            exact ⟨h.1, h.2.symm⟩
      have hss_z : z.2.1.step = ss := by
        have hpb_ex : ∃ (a_m : BeamcCore.Opt.ssa_sym.sym.Arena) (key' : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId)
            (rr : alloc.vec.Vec Std.U32) (wm : Std.U64) (a3 : BeamcCore.Opt.ssa_sym.sym.Arena) (q : certcheck_mach.path_check.P) (w2 : Std.U64),
            certcheck_mach.path_check.pair_barrier a_m X.f X.cert.paths.val[pi.val] z.2.1 key' wm =
              ok (some rr, a3, q, w2) := by
          rcases htR with hte' | htp'
          · obtain ⟨-, -, key', r', a3', ps1', w1', ps2', -, hpb, -⟩ := hte'
            exact ⟨_, _, _, _, _, _, _, hpb⟩
          · obtain ⟨-, -, key', r', a3', ps1', w1', -, hpb, -⟩ := htp'
            exact ⟨_, _, _, _, _, _, _, hpb⟩
        obtain ⟨a_m, key', rr, wm, a3, q, w2, hpb⟩ := hpb_ex
        obtain ⟨barz, hbz, hpz, -⟩ := pair_barrier_pairs hpb
        have est : barz.step = step := by
          rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn, hbarB] at hbz
          have hbeq := Option.some.inj hbz
          exact congrArg (·.step) hbeq.symm
        rw [est, hn] at hpz
        have huniq := step_pairs_uniq (step := step) hA hs hpc hpx' hne_fb hpwS
        obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp hpair
        exact huniq psT.bars.val.length j z.2.1.step ss hpz (by rw [List.getElem?_eq_getElem hj, hjp])
      have hrow_z : certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] z.2.1.step =
          ok (some (b0, k0, false)) := by rwa [hss_z]
      obtain ⟨_, _, htrue⟩ := src_row_at_left cnt hiw (by rw [hbw]; exact h2.hsb) harm hfr
        (by simpa using r1) (List.getElem?_eq_some_iff.mp hins).1 hfr_ne hfr_eq hrow_z
      cases htrue
  have core : ∀ (land : ∀ (Es : Env) (b' : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock) (z : BState)
      (σ1' : State World) (tr1 : BeamcProofs.Spec.Trace),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1' →
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] →
      SrcAtPos X.linked X.runtime X.code X.f X.base X.m X.entry Es b' z.2.2.2.1.val z.1 z.2.1 σ1' →
      X.f.blocks.val[b']? = some sb → z.2.1.next_pair.val = psT.bars.val.length →
      b' = b0.val → z.2.2.2.1.val = k0.val →
      ∀ ins key, sb.instrs.val[z.2.2.2.1.val]? = some ins →
        certcheck_mach.path_check.barrier_key ins = ok (some key) →
        BeamcProofs.SsaSym.Ext.addSub ins = false →
        (SrcRet X.runtime X.code X.entry ins σ1' σ' ∧
          (∀ d r, verifierDestinations ins = [d] →
            (∃ bar, ps'.bars.val[psT.bars.val.length]? = some bar ∧ bar.results.val = [r]) →
            Pend psT r.val → ¬ Pend ps' r.val → ValAt ar r.val d.val →
            (pwOf X RR H ci pi ar0 w0).val d.val = σ'.frame.regs (slot X.entry d))) ∨
          ExcRet X psT ps' ar (pwOf X RR H ci pi ar0 w0) ins σ1' σ'),
      SrcPart X c σ' pi ci ar0 w0 ps' (excVn psT ps' npin vn) (pwOf X RR H ci pi ar0 w0) st2.epoch.val
          (LeftWord (H (i + 1)) (barPin ps' npin fz st2 (RR ar0 w0 (i + 1)))) ∧
      ∀ arS0 psS0 wS0, SrcStart X pi ci ar0 w0 arS0 psS0 wS0 →
        ∃ arS psS, ∃ (Es : Env) (σp : State World),
          SrcRows X pi (cutBlock X c) arS0 psS0 wS0 b0.val k_cont.val arS psS ∧
          psS.next_pair.val = ps'.bars.val.length ∧
          σp.currentModule = X.m ∧ σp.frame.point.pc = blockPc X.f X.base b0.val + k_cont.val ∧
          BeamcProofs.SsaSym.Ext.EnvDenote (BeamcProofs.SsaSym.Ext.absArena arS) Es X.f X.entry psS σp.frame.regs (b0.val, k_cont.val) ∧
          EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
          (ValLinkV arS arS (excVn psT ps' npin vn) Es ∧ VnIn arS (excVn psT ps' npin vn)) ∧
          DeadIsMapGet arS psS ps' (excVn psT ps' npin vn) Es ∧
          BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σp := by
    intro land
    constructor
    · intro arS0 psS0 wS0 hs
      obtain ⟨b, k, arS, psS, Es', σp', h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', h13', h14', h15', _⟩ :=
        core_row land arS0 psS0 wS0 hs
      exact .inl ⟨b, k, arS, psS, Es', σp', h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', h13', h14', h15'⟩
    · intro arS0 psS0 wS0 hs
      obtain ⟨b, k, arS, psS, Es', σp', _, _, hnp', hmod', hpc', hden', envT', hlit', hnames', hvl', hnd', _, _, _, hsafe', hb_eq, hk_eq, hrows'⟩ :=
        core_row land arS0 psS0 wS0 hs
      subst hb_eq; subst hk_eq
      exact ⟨arS, psS, Es', σp', hrows', hnp', hmod', hpc', hden', envT', hlit', hnames', hvl', hnd', hsafe'⟩
  rcases B with ⟨B, one⟩ | B | B
  · rcases B with B | B
    swap
    · exact core fun Es b' sb z σ2 tr2 run2 _ at2 hsb _ hbe hke ins key hins hkey hna => by
        obtain ⟨rfl, -⟩ := sil_det run run2 stop (at2.atRow hsb hins hkey hna)
        obtain ⟨bR, kR, sbR, dR, mR, fnR, xsR, tR, _, _, _, _, _, hRb, hRk, hRpc, -⟩ := B.row
        have hltR := (List.getElem?_eq_some_iff.mp hRk).1
        have hlt' := (List.getElem?_eq_some_iff.mp hins).1
        obtain ⟨rfl, rfl⟩ := pos_uniq hRb hsb (Nat.le_of_lt hltR) (Nat.le_of_lt hlt') (hRpc.symm.trans at2.pc)
        have hb_eq : sb = sb0 := Option.some.inj ((by rwa [hbe] at hsb : X.f.blocks.val[b0.val]? = some sb).symm.trans hblk)
        rw [hb_eq, hke] at hRk
        have hsi_eq := Option.some.inj (hRk.symm.trans hinstr)
        subst hsi_eq
        simp [certcheck_mach.path_check.barrier_no_exc, _root_.core.option.Option.is_none] at hno_exc
    exact core fun Es b' sb z σ2 tr2 run2 _ at2 hsb _ _ _ ins key hins hkey hna => by
      obtain ⟨rfl, -⟩ := sil_det run run2 stop (at2.atRow hsb hins hkey hna)
      rcases B.row b' _ sb ins key hsb hins hkey at2.pc with ⟨h3, h4⟩ | ⟨vs, L, vals⟩
      · refine .inl ⟨h3, fun d r hd hbar hp hnp hv => ?_⟩
        obtain ⟨bar, hbar, hr⟩ := hbar
        obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hbar)
        exact pwVal_at hpc hsg ht hi hte fa2 uq ba pfB hp hnp hv (one r hr) (h4 d r hd hr)
      · refine .inr ⟨vs, L, fun bar hbar j d r v hd hr hv hp hnp hva => ?_⟩
        obtain rfl : bar0 = bar := Option.some.inj (hbar0.symm.trans hbar)
        obtain ⟨t, q, w, ht', hh, rep, sv⟩ := vals j d r v hd hr hv
        exact ⟨w, pwVal_place hpc hsg ht hi hte fa2 uq ba pfB (regs := fun _ => some w) hp hnp hva hh
          ⟨t, w, ht', rfl, rep⟩, sv⟩
  · obtain ⟨bE, kE, sbE, insE, keyE, hEb, hEk, hEkey, hEpc, hEexc, _⟩ := B
    exact core fun Es b' sb z σ2 tr2 run2 _ at2 hsb _ _ _ ins key hins hkey hna => by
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
  · exact core fun Es b' sb z σ2 tr2 run2 _ at2 hsb _ hbe hke ins key hins hkey hna => by
      obtain ⟨rfl, -⟩ := sil_det run run2 stop (at2.atRow hsb hins hkey hna)
      obtain ⟨bM, kM, sbM, dsM, paM, tM, keyM, flagM, hMb, hMk, hMkey, hMpc, -⟩ := B
      have hltM := (List.getElem?_eq_some_iff.mp hMk).1
      have hlt' := (List.getElem?_eq_some_iff.mp hins).1
      obtain ⟨rfl, rfl⟩ := pos_uniq hMb hsb (Nat.le_of_lt hltM) (Nat.le_of_lt hlt') (hMpc.symm.trans at2.pc)
      have hb_eq : sb = sb0 := Option.some.inj ((by rwa [hbe] at hsb : X.f.blocks.val[b0.val]? = some sb).symm.trans hblk)
      rw [hb_eq, hke] at hMk
      have hsi_eq := Option.some.inj (hMk.symm.trans hinstr)
      subst hsi_eq
      simp [certcheck_mach.path_check.barrier_no_exc, _root_.core.option.Option.is_none] at hno_exc

end BeamcProofs.CertCheck.CutWalk
