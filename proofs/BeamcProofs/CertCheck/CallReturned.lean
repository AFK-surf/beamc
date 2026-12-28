import BeamcProofs.RouteB.E2.ApplyMfaProd
import BeamcProofs.CertCheck.BarRetReg
import BeamcProofs.CertCheck.BifReturn
import BeamcProofs.CertCheck.EventStep
import BeamcProofs.CertCheck.SrcRaised
import BeamcProofs.CertCheck.RaisedOff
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
    (hpb : certcheck_mach.path_check.pair_barrier arb f px ps key w = ok (some r, ar3, ps1, w1)) :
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
    obtain ⟨handler, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨bt, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hbt : bt
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hbt h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hbt h
    simp only [hkey, Std.bind_ok, hpb, Std.bind_ok] at h
    cases hov3 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    simp only [Std.bind_ok, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hlr : (alloc.vec.Vec.len r != i2)
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr h) (fun h => by have := Result.ok_injective h; cases this)
    have hrv : r.val.length = i2.val := by
      have : alloc.vec.Vec.len r = i2 := by simpa [bne] using hlr
      simpa [alloc.vec.Vec.len] using congrArg (·.val) this
    have hi2v : i2.val = s3.defs.val.length + 1 := by
      have := UScalar.add_equiv (alloc.vec.Vec.len s3.defs) 1#usize
      rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.len] using this.2.1
    omega
  · -- Effect
    obtain ⟨handler, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    obtain ⟨bt, -, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hbt : bt
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hbt h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hbt h
    simp only [hkey, Std.bind_ok, hpb, Std.bind_ok] at h
    cases hov3 : ar3.overflow
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hov3 h) (fun h => by have := Result.ok_injective h; cases this)
    replace h := BeamcProofs.SsaSym.Ext.iteB_f hov3 h
    simp only [Std.bind_ok, ↓reduceIte] at h
    obtain ⟨i2, hi2, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    cases hlr : (alloc.vec.Vec.len r != i2)
    case true => exact absurd (BeamcProofs.SsaSym.Ext.iteB_t hlr h) (fun h => by have := Result.ok_injective h; cases this)
    have hrv : r.val.length = i2.val := by
      have : alloc.vec.Vec.len r = i2 := by simpa [bne] using hlr
      simpa [alloc.vec.Vec.len] using congrArg (·.val) this
    have hi2v : i2.val = s3.defs.val.length + 1 := by
      have := UScalar.add_equiv (alloc.vec.Vec.len s3.defs) 1#usize
      rw [hi2] at this; simp at this; simpa [alloc.vec.Vec.len] using this.2.1
    omega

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
  obtain ⟨_, _, _, w1, ar3, st0, env, rd, ar4, br, bf, tr_t, al_t, -, -, hpr, -, -, hw⟩ := ht
  have ht := ht_copy
  have hbr_eq : psT.bar_res = br := by
    have := BeamcProofs.CertCheck.ResVal.walkRun_barRes hw
    simpa [startP] using this
  have hbr_eq' : ps'.bar_res = psT.bar_res := BeamcProofs.CertCheck.ResVal.tgtEvent_barRes hte
  have no4 : ar4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
    (walkRun_grow R0 gcG (barGrows gcG) ((hw.iter hi).event hte) (.inl rfl)) no2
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
      rtg_grow R0 gcG (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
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
      rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, sy, hnp, hmod, hpcσ, env, envT, hlit, hnames,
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
      obtain ⟨hpx, x', b', sb, bu, fr, z, σ1', tr1, h1, h2, h5, hn, st1, er1, at1, -, g, -, hreadZ⟩ :=
        barrier_ready R0 gcG hA ht hy hpc hsg hi hte
          (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh fa side aliveLt nnv termL hs sy hnp
          hmod hpcσ env S link eps reach safe (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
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
        obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1', k1, -, hrow, hleft, -, hk1, rfl⟩ := blk_cont hstep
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
          rcases hbn with ⟨-, key, -, -, -, -, -, -, hkey, -⟩ | ⟨-, -, key, -, -, -, -, -, -, -, hkey, -⟩ <;>
            exact ⟨key, hkey⟩
        obtain ⟨key_any, hkey_any⟩ := hkey_any
        have haddsub : BeamcProofs.SsaSym.Ext.addSub ins = false := by
          cases ins <;> first
            | rfl
            | (exfalso
               rcases hbn with hbn1 | ⟨⟨ds, pa, e, eins⟩, -⟩
               · obtain ⟨-, key, ps11, ar31, r1, w11, ps21, ar41, hkey, hpb1, -⟩ := hbn1;
                 obtain ⟨bar1, hb1, -⟩ := pair_barrier_shape hpb1;
                 have hbz : ps.bars.val[ps.next_bar.val]? = some { step, op, imm, args, results := resB2, epoch := st.epoch } := by
                   rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbarS;
                 rw [hb1] at hbz; cases hbz;
                 exact absurd (pair_notArith hpb1 hkey hb1 (lk.op hsg hi)) (by simp [BeamcProofs.SsaSym.Ext.addSub])
               · cases eins)
        obtain ⟨rfl, rfl⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey_any haddsub)
        obtain ⟨rfl, rfl⟩ := pos_uniq hMb h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hMk).1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hMpc.symm.trans at1.pc)
        obtain rfl := Option.some.inj (hMk.symm.trans hins)
        rcases hbn with hbn1 |
          ⟨⟨ds, pa, e, eins⟩, h0, key, psp, arp, rr, w1p, psq, arc, flag, hkey, hpb, novp, hlen, hflag0, hpd, ⟨nd, hnd_dec⟩, hbinds, hdst, hnp_eq, hnb_eq, har_eq⟩
        · exfalso
          obtain ⟨hk1b, key1, ps11, ar31, r1, w11, ps21, ar41, hkey1, hpb1, -, hlen1, -, -⟩ := hbn1
          have hpair_eq := src_row_mapGet_some_len hrow (by rw [h2.hbu]; exact h2.hsb) hMk huses hsy hsym hk1b hkey1 hpb1
          omega
        cases eins
        obtain ⟨bar1, hb1, hrr, henv, hread, hdec⟩ := pair_barrier_shape hpb
        have hbz : ps.bars.val[ps.next_bar.val]? = some { step, op, imm, args, results := resB2, epoch := st.epoch } := by
          rw [show ps.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbarS
        rw [hb1] at hbz; cases hbz
        simp only at hrr
        have hMflag0' : rr.val[0]? = some flagM := by
          rw [hrr]; rw [hbar0_eq'] at hMflag0; exact hMflag0
        have hflag_eq : flag = flagM := by
          have := hflag0.symm.trans hMflag0'; exact Option.some.inj this
        subst hflag_eq
        rcases hMcase with ⟨vs, hmd, hpc', hsafe', hlen_vs, hregs', hflag1, hflag_held, hvals⟩ |
          ⟨-, -, -, -, -, hflag0', hflag_held⟩
        · -- Hit (`flag = 1`, `Next`): `envDenote_writes` + `excVn = vn` + `SrcPart`
          obtain ⟨nov1, bd1, fu1⟩ := okZ'
          obtain ⟨kids1, wf1⟩ := fu1 _ (List.prefix_refl _)
          have Fa : BeamcProofs.RouteB.Checker.ArenaFrame.Fr arz ara := BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy
          have Fb : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ara arb := BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym
          have Fc : BeamcProofs.RouteB.Checker.ArenaFrame.Fr arb arc := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans
            (BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_branch_decide _ hpd)
          have bdc : (BeamcProofs.SsaSym.Ext.absArena arc).length < BeamcProofs.SsaSym.NONE ∧
              BeamcProofs.SsaSym.Ext.absArena arc <+: BeamcProofs.SsaSym.Ext.absArena ar1 := by
            rw [← har_eq]; exact ⟨by omega, List.prefix_refl _⟩
          have pbc := Fc.2 (by rw [← har_eq]; exact nov1) bdc.1
          have bdb : (BeamcProofs.SsaSym.Ext.absArena arb).length < BeamcProofs.SsaSym.NONE := by
            have := pbc.length_le; omega
          have pc3 : BeamcProofs.SsaSym.Ext.absArena arz <+: BeamcProofs.SsaSym.Ext.absArena arc :=
            (Fa.trans (Fb.trans Fc)).2 (by rw [← har_eq]; exact nov1) bdc.1
          have p01 : BeamcProofs.SsaSym.Ext.absArena arz <+: BeamcProofs.SsaSym.Ext.absArena ar1 := pc3.trans bdc.2
          have n01 : arz.nodes.val <+: ar1.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix p01
          obtain ⟨d1, -, -, d4⟩ := BeamcProofs.SsaSym.Ext.bar_row_dests hsym novb bdb h0 hkey rfl
          have dlen : (BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations (.Prim dsM .MapGetElements paM (some tM))).length = (rr.val.drop 1).length := by
            simp only [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations, List.length_drop]
            have : s3.defs.val.length = dsM.val.length := by
              have := congrArg List.length d1; simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using this
            omega
          have hdefs_eq : s3.defs.val.map (·.1) = dsM.val := by
            simpa [BeamcProofs.Opt.FullPassSound.Gvn.verifierDestinations] using d1
          have hdst1 : ∀ (j : Nat) d (x : Std.U32), dsM.val[j]? = some d → (rr.val.drop 1)[j]? = some x →
              ar1.nodes.val[x.val]? = some (.Val d) := by
            intro j d x hd hx
            rw [List.getElem?_drop, show 1 + j = j + 1 by omega] at hx
            have hx' := hdst j d x (by rw [hdefs_eq]; exact hd) hx
            exact BeamcProofs.CertCheck.AddSound.prefix_getElem?
              (BeamcProofs.SsaSym.Ext.ext_prefix (BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_branch_decide _ hpd |>.2
                (by rw [← har_eq]; exact nov1) bdc.1 |>.trans bdc.2)) hx'
          have hbinds' : BeamcProofs.SsaSym.Ext.Binds { psp with next_dec := nd } ps1 dsM.val (rr.val.drop 1) := by
            rw [← hdefs_eq]; simpa [← hnd_dec] using hbinds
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
            obtain ⟨nd', hsh⟩ := BeamcProofs.SsaSym.Ext.prim_branch_decide_shape hpd
            rw [hbinds.2]; dsimp only; rw [hsh]; exact hdec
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
              rw [hnd_dec] at hw'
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
              refine ⟨⟨bar, List.mem_of_getElem? hb, hop, himm, r, hr, rfl⟩, fun u hu => ⟨fun he => ?_, fun hr' => ?_⟩⟩
              · have hne : r.val ≠ BeamcProofs.SsaSym.NONE := by
                  have hnone : BeamcProofs.SsaSym.NONE = 4294967295 := rfl
                  have hlen : (BeamcProofs.SsaSym.Ext.absArena ar1).length = ar1.nodes.val.length := List.length_map _
                  omega
                have hreg := (envN.1 u r.val he hne).2
                obtain ⟨x, hx⟩ := envN.2.2.2.2 u r.val he hne
                obtain ⟨y, hy⟩ := BeamcProofs.SsaSym.Ext.RegIs.some hreg hx
                exact deadRaw_not_denote hd hy
              · have hbar_eq : bar = bar0 := Option.some.inj (hb.symm.trans hbar0)
                rw [hbar_eq] at hr
                obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hr
                cases idx with
                | zero =>
                  have h0 : bar0.results.val[0]? = some (bar0.results.val[0]'hidx) := List.getElem?_eq_getElem hidx
                  obtain ⟨kf, hkf⟩ := hMflagF
                  have hfl0 : bar0.results.val[0]? = some flag := hMflag0
                  have hfl_eq : bar0.results.val[0]'hidx = flag := Option.some.inj (h0.symm.trans hfl0)
                  rw [BeamcProofs.CertCheck.PathValBridge.wArena_getElem?] at hkf
                  have h0' : ar1.nodes.val[flag.val]? = some (.Val u) := by rw [← hfl_eq]; exact hu
                  have hkf' : ∃ nd, ar2.nodes.val[flag.val]? = some nd ∧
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
          refine .inl ⟨b', k.val + 1, ar1, { ps1 with step := st1' }, Es, by rw [hk1v] at syZ'; exact syZ',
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
          refine srcOff_of_prim_branch R0 ht hy hs hpc hsg hi hte hpd (.inr rfl)
            (logP.trans logZ) (by
              have := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpb
              omega) (fun bar hb => by
              rw [hbarS] at hb; obtain rfl := Option.some.inj hb; rw [← hrr]; exact hMflag0')
            (by rw [← har_eq]; exact preZ') (fun bar r hb hr => ?_)
          rw [hbar'] at hb; obtain rfl := Option.some.inj hb
          have hr' : r = flag := Option.some.inj (hr.symm.trans (by rw [hbar0_eq'] at hMflag0; exact hMflag0))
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
          rcases tk with ⟨-, -, -, key, -, -, -, -, -, hkey, -⟩ | ⟨-, -, -, key, -, -, -, -, -, hkey, -⟩ <;>
            exact ⟨key, hkey⟩
        obtain ⟨key0, hkey0⟩ := hkey0
        obtain ⟨rfl, -⟩ := sil_det run st1 stop (at1.atRow h2.hsb hins hkey0 hnas)
        obtain ⟨hse, hke⟩ := pos_uniq hMb h2.hsb (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hMk).1)
          (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (hMpc.symm.trans at1.pc)
        have hins' := hins
        rw [hse, hke, hMk] at hins'
        obtain rfl := Option.some.inj hins'
        have tkP := tk.resolve_left fun h => h.1 dsM paM tM rfl
        obtain ⟨-, -, hx, keyP, rP, ar3P, ps1P, w1P, ps2P, hkeyP, hpP, nov3P, ⟨s5P, hs5P, hnmP⟩, ⟨flagP, hflP, hpdP⟩, hclP'⟩ := tkP
        have htt : tM = t' := by
          have hs3_ex : s3.exit = some tM := by
            have his : ssa_sym.ssa.instr_sym ara X.f (.Prim dsM .MapGetElements paM (some tM)) argsv.deref = ok (s3, arb) →
                False := by
              intro hs
              unfold ssa_sym.ssa.instr_sym at hs
              simp only [core.option.Option.is_some, ite_true, Std.bind_ok, ssa_sym.ssa.other] at hs
              obtain ⟨rfl, -⟩ := Prod.mk.inj (Result.ok_injective hs)
              cases hx
            have hother : ssa_sym.ssa.instr_sym_ext ara X.f (.Prim dsM .MapGetElements paM (some tM)) argsv.deref = ok (s3, arb) →
                False := by
              intro hs
              unfold ssa_sym.ssa.instr_sym_ext at hs
              dsimp only at hs
              split at hs
              · split at hs <;> exact his hs
              · exact his hs
            unfold certcheck_mach.path_check.instr_sym at hsym
            dsimp only at hsym
            simp only [Std.bind_ok] at hsym
            obtain ⟨b1, -, hsym⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
            cases b1
            · simp only [Bool.false_eq_true, ↓reduceIte] at hsym; exact (hother hsym).elim
            · simp only [↓reduceIte] at hsym
              obtain ⟨b2, -, hsym⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
              cases b2
              · simp only [Bool.false_eq_true, ↓reduceIte] at hsym; exact (hother hsym).elim
              · simp only [↓reduceIte] at hsym
                obtain ⟨b3, -, hsym⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hsym
                cases b3
                · simp only [Bool.false_eq_true, ↓reduceIte] at hsym; exact (hother hsym).elim
                · simp only [↓reduceIte] at hsym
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
        have hflP1 : resB2.val[0]? = some flagP := by rw [← hrrP]; exact hflP
        have hflM1 : resB2.val[0]? = some flagM := by rw [hbar0_eq'] at hMflag0; exact hMflag0
        have hflP' : flagP = flagM := Option.some.inj (hflP1.symm.trans hflM1)
        rcases hMcase with ⟨-, -, -, -, -, -, hflag1, hflag_held, -⟩ |
          ⟨hmd, hpc', hregs', hsafe', ⟨sbT, htb, hpar⟩, hflag0', hflag_held⟩
        · -- Hit (`flag = 1`, `TakenPrim`): contradicts `hoff`!
          exfalso
          apply hoff
          obtain ⟨xe, ye, chE, last, nb⟩ := walk_last_of hA hs hpc hpx hne
          have logP : BeamcProofs.SsaSym.Ext.Log ps1P = BeamcProofs.SsaSym.Ext.Log z.2.1 := by
            obtain ⟨_, held⟩ := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpP
            exact congrArg (·.1.1) held
          refine srcOff_of_prim_branch R0 ht hy hs hpc hsg hi hte hpdP (.inl rfl)
            (logP.trans logZ) (by
              have := BeamcProofs.SsaSym.Ext.pair_barrier_next_bar hpP
              omega) (fun bar hb => by
              rw [hbarS] at hb; obtain rfl := Option.some.inj hb; rw [hbar0_eq'] at hMflag0; rw [hflP']; exact hMflag0)
            (by
              have F : BeamcProofs.RouteB.Checker.ArenaFrame.Fr z.1 ar3P :=
                (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
                  ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym).trans
                    (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpP))
              have F2 : BeamcProofs.RouteB.Checker.ArenaFrame.Fr ar3P z'.1 :=
                BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_branch_decide _ hpdP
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
            (BeamcProofs.RouteB.Checker.SrcFrame.gt_prim_branch_decide _ hpdP).2 novL (by simp only; omega)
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
              obtain ⟨_, hsh⟩ := BeamcProofs.SsaSym.Ext.prim_branch_decide_shape hpdP
              rw [hzp] at hw
              have hw' := (hclP'.2.2 w hw).1
              rw [hsh] at hw'
              dsimp only at hw'
              rw [hreadP] at hw'
              exact hw'
            have hndZ : DeadIsMapGet z.1 z.2.1 psT vn Es :=
              deadIsMapGet_of_env gz vin hnd hreadZ (by
                have hlen : (BeamcProofs.SsaSym.Ext.absArena z.1).length = z.1.nodes.val.length := List.length_map _
                have hnone : BeamcProofs.SsaSym.NONE = 4294967295 := rfl
                simp only at bdZ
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
            have hres_fresh : ∀ r ∈ bar0.results.val, ∃ k', z'.1.nodes.val[r.val]? = some (.Fresh k') := by
              intro r hr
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
                have hnd_eq : nd = .Fresh kf := by cases nd <;> simp [BeamcProofs.RouteB.Checker.MachInv.ofExtractedLeaf] at hof ⊢; exact hof
                subst hnd_eq
                have hpre21 : ar2.nodes.val <+: z'.1.nodes.val := by
                  have hF : BeamcProofs.RouteB.Checker.ArenaFrame.Fr z.1 ar3P :=
                    (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
                      ((BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym).trans
                        (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpP))
                  have hpre_z : z.1.nodes.val <+: z'.1.nodes.val := n01
                  exact pre2.trans (preZ.trans hpre_z)
                rw [hfl_eq]
                exact ⟨kf, BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre21 hnd'⟩
              | succ j =>
                have hf := hnmP
                unfold certcheck_mach.path_check.results_named at hf
                rw [if_pos rfl] at hf
                have hmem_s5 : bar0.results.val[j + 1]'hidx ∈ s5P.val := by
                  rw [← hs5P, List.mem_drop_iff_getElem]
                  exact ⟨j, by omega, by simp [← hrrP, hbar0_eq', Nat.add_comm]⟩
                obtain ⟨k', hk'⟩ := BeamcProofs.CertCheck.SrcRaised.all_fresh_spec hf _ hmem_s5
                exact ⟨k', BeamcProofs.CertCheck.AddSound.prefix_getElem? (BeamcProofs.SsaSym.Ext.ext_prefix p3) hk'⟩
            intro i t v hd hv
            by_cases hbr_i : BarRes psT ps' i
            · obtain ⟨bar, hb, r, hr, rfl⟩ := hbr_i
              obtain ⟨bar', hb', hop, himm⟩ := hbar_op
              obtain rfl : bar = bar' := Option.some.inj (hb.symm.trans hb')
              have hbq0 : bar = bar0 := Option.some.inj (hb.symm.trans hbar0)
              obtain ⟨k', hk'⟩ := hres_fresh r (hbq0 ▸ hr)
              refine ⟨⟨bar, List.mem_of_getElem? hb, hop, himm, r, hr, rfl⟩, fun u hu => ?_⟩
              rw [hk'] at hu; cases hu
            · have hv_old : vn i = some (t, v) := by
                unfold excVn at hv; rw [ite_eq_right (fun c => hbr_i c.2.1)] at hv; exact hv
              have h0 := deadIsMapGet_of_env n01 vin' hndZ hread_miss (by
                have hlen : (BeamcProofs.SsaSym.Ext.absArena z'.1).length = z'.1.nodes.val.length := List.length_map _
                have hnone : BeamcProofs.SsaSym.NONE = 4294967295 := rfl
                omega) (by
                  rw [hzp]
                  exact BeamcProofs.SsaSym.Ext.envDenote_edge
                    (BeamcProofs.SsaSym.Ext.envDenote_cleared
                      (BeamcProofs.SsaSym.Ext.envDenote_keep at1.env
                        (by obtain ⟨_, hsh⟩ := BeamcProofs.SsaSym.Ext.prim_branch_decide_shape hpdP; rw [hsh]; exact henvP)
                        (by obtain ⟨_, hsh⟩ := BeamcProofs.SsaSym.Ext.prim_branch_decide_shape hpdP; rw [hsh]; exact hreadP))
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
          refine .inl ⟨t'.val, 0, z'.1, z'.2.1, Es, sync, by rw [hbars, hq, hn]; simp,
            hmd.trans at1.md, by rw [← htt, hpc', Nat.add_zero], by
              rw [hzp]
              exact BeamcProofs.SsaSym.Ext.envDenote_edge
                (BeamcProofs.SsaSym.Ext.envDenote_cleared
                  (BeamcProofs.SsaSym.Ext.envDenote_keep at1.env
                    (by obtain ⟨_, hsh⟩ := BeamcProofs.SsaSym.Ext.prim_branch_decide_shape hpdP; rw [hsh]; exact henvP)
                    (by obtain ⟨_, hsh⟩ := BeamcProofs.SsaSym.Ext.prim_branch_decide_shape hpdP; rw [hsh]; exact hreadP))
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
            obtain ⟨_, hsh⟩ := BeamcProofs.SsaSym.Ext.prim_branch_decide_shape hpdP
            obtain ⟨⟨_, _, hc⟩, -⟩ := hclP'
            rw [hzp, hc, hsh]; exact hdecP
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
