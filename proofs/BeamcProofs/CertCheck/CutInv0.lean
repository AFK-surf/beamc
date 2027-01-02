import BeamcProofs.CertCheck.CutStartOb
import BeamcProofs.CertCheck.WalkPrefix
import BeamcProofs.CertCheck.WalkRecord
import BeamcProofs.CertCheck.PendFreeStart
import BeamcProofs.CertCheck.AliveStart
import BeamcProofs.CertCheck.StartTerms
import BeamcProofs.CertCheck.TagsWalk
import BeamcProofs.CertCheck.StartNodes
import BeamcProofs.CertCheck.ApplySrcProjs
import BeamcProofs.CertCheck.HeapZoneOf
import BeamcProofs.CertCheck.SmfSound
/-!
# `Inv` at index 0 (`StartOb`)

At the start of every accepted path of cut `c`, the contract gives both sides of the cut walk
invariant from one preamble run: the tgt valuation (`inv0_tgt`'s `cohAtE_grow` across
`paired_results`), the src walk's sync point 0 (`inv0_src`), and the link between them
(`ValLink`): the preamble's value nodes keep their meaning in the src walk's arena, which
extends the tgt walk's (`walkRun_grow`).

`Facts y.1` and `ValUniq y.1` (the tgt walk's arena at the index) are antecedents of `Inv` itself, as in
`CutContract`: `arena_facts_ok` checks only the final arena of one `check_mach` run, so the
user supplies it for that run's arenas by prefix (`facts_back`), not for every accepted `ar0`.
Named premises: `srcStartBlock` (R3 #1707, for paths accepted at cut `c`), `gcG` (V2
`WalkGcStep.applyGc_grow`). `finish_barrier`'s growth is proved (`barGrows`).
-/

open Aeneas Aeneas.Std Result

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.Walk
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.Spec FullMachine
open BeamcProofs.Opt.Extracted.CoreToFullSsa (blockPc)
open BeamcProofs.SsaSym.Ext (absArena)
open BeamcProofs.SsaSym (EnvTyped Env)

variable {World : Type}

/-- **The walk preamble is a function of its inputs.** -/
theorem startRun_det {f : BeamcCore.Opt.ssa.SsaFunction} {cert : BeamcCore.Opt.certfmt.Cert}
    {abi : certcheck_mach.path_check.Abi} {bifs : Slice (Std.U32 × Std.U32 × Std.Usize)}
    {c : Nat} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w w1 w1' : Std.U64} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {env env' : alloc.vec.Vec Std.U32}
    {rd rd' : alloc.vec.Vec Bool}
    {lits lits' : certcheck_word.Lits}
    (h1 : StartRun f cert abi bifs c ar0 w w1 ar st env rd lits)
    (h2 : StartRun f cert abi bifs c ar0 w w1' ar' st' env' rd' lits') :
    w1' = w1 ∧ ar' = ar ∧ st' = st ∧ env' = env ∧ rd' = rd ∧ lits' = lits := by
  obtain ⟨hk, hi, st0, st1, st2, ar1, ar2, ar3, vub, homes, v11, v14, l0, bf, e1, eu, eh, e2, e3,
    e4, rfl, e5, e6, e7, e8, e9, e11⟩ := h1
  obtain ⟨hk', hi', st0', st1', st2', ar1', ar2', ar3', vub', homes', v11', v14', l0', bf', e1', eu',
    eh', e2', e3', e4', rfl, e5', e6', e7', e8', e9', e11'⟩ := h2
  rw [e1] at e1'; obtain rfl := Result.ok_injective e1'
  rw [eu] at eu'; obtain rfl := Result.ok_injective eu'
  rw [eh] at eh'
  simp only [Result.ok.injEq, Prod.mk.injEq] at eh'
  obtain ⟨rfl, rfl⟩ := eh'
  obtain ⟨a0, arA, ea, vr, er, e2⟩ := e2
  obtain ⟨a0', arA', ea', vr', er', e2'⟩ := e2'
  rw [ea] at ea'
  simp only [Result.ok.injEq, Prod.mk.injEq] at ea'
  obtain ⟨rfl, rfl⟩ := ea'
  rw [er] at er'; obtain rfl := Result.ok_injective er'
  rw [e2] at e2'
  simp only [Result.ok.injEq, Prod.mk.injEq, true_and, and_true] at e2'
  obtain ⟨rfl, rfl, rfl⟩ := e2'
  rw [e3] at e3'
  simp only [Result.ok.injEq, Prod.mk.injEq] at e3'
  obtain ⟨rfl, rfl⟩ := e3'
  rw [e4] at e4'; obtain rfl := Result.ok_injective e4'
  rw [e5] at e5'; obtain rfl := Result.ok_injective e5'
  rw [e6] at e6'; obtain rfl := Result.ok_injective e6'
  rw [e7] at e7'; obtain rfl := Result.ok_injective e7'
  rw [e8] at e8'; obtain rfl := Result.ok_injective e8'
  rw [e9] at e9'; obtain rfl := Result.ok_injective e9'
  rw [e11] at e11'
  simp only [Result.ok.injEq, Prod.mk.injEq] at e11'
  obtain ⟨rfl, rfl⟩ := e11'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `heap_reg`'s read after the tgt walk only grows the arena. -/
theorem heapRead_prefix {heapReg : Std.U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st' : certcheck_mach.MState} {x : Std.U32}
    (h : (if heapReg = ssa_sym.sym.NONE then Result.ok (ar, st, ssa_sym.sym.NONE)
      else do
        let (i8, ar8, st5) ← certcheck_mach.reg_get ar st heapReg
        Result.ok (ar8, st5, i8)) = Result.ok (ar', st', x)) :
    ar.nodes.val <+: ar'.nodes.val := by
  split at h
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact List.prefix_refl _
  · peel_bind h as ⟨i8, ar8, st8⟩ with hr
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact (BeamcProofs.CertCheck.Rebuild.reg_get_holds hr).1.1.1

/-- The src walk's start reads `heap_reg` again in a fresh table: the arena only grows. -/
theorem heapRead2_prefix {heapReg : Std.U32} {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st0 st' : certcheck_mach.MState} {x : Std.U32}
    (h : (if heapReg = ssa_sym.sym.NONE then Result.ok (ar, st, ssa_sym.sym.NONE)
      else do
        let v17 ← alloc.vec.CloneVec.clone (BuiltinClone (Std.U32 × Std.U32)) st.epoch_regs
        let (i9, ar9, _) ← certcheck_mach.reg_get ar { st0 with regs := v17 } heapReg
        Result.ok (ar9, st, i9)) = Result.ok (ar', st', x)) :
    ar.nodes.val <+: ar'.nodes.val := by
  split at h
  · simp only [Result.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact List.prefix_refl _
  · peel_bind h as v17
    peel_bind h as ⟨i9, ar9, st9⟩ with hr
    have e := Result.ok_injective h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, -⟩ := e
    exact (BeamcProofs.CertCheck.Rebuild.reg_get_holds hr).1.1.1

/-- **The start's full valuation from the contract's `CohAtE`** (`inv0`'s `lift`), asked only where `inv0`
is: at the walk state `y` of an accepted path of cut `c` at index 0 (`TgtAt`: the preamble's
`StartRun`, then `paired_results`), with its arena's `Facts` and `PendFree`. The start's walk record
`psT` has every paired result pending; each is pinned to its prophecy word
`(pw pi ar0 w0).word`. The entry view is kept: the start's epoch opens in it (`StartSide.sees`). -/
def StartLiftOb (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (σt : BeamcProofs.Sim.MachEv.State World) : Prop :=
  ∀ (pi ci : Std.Usize) ar0 w0 (y : BeamcProofs.RouteB.Checker.Walk.WState) psT lits
    w1 ar3 st stM env rd ar4 br bf tr sp ar4s st2s ps0 al,
    ci.val = c → Accepted X pi ci ar0 w0 →
    TgtAt X pi ci ar0 w0 0 y psT lits →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length),
    BeamcProofs.CertCheck.CutWalk.StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st env rd lits →
    AliveRun X.f X.cert X.abi ci.val ar0 al →
    certcheck_mach.path_check.paired_results ar3 X.f X.cert.cut.paths.val[pi.val]
      X.cert.paths.val[pi.val] (alloc.vec.Vec.deref rd) = ok (some br, ar4) →
    certcheck_mach.path_check.term_results ar4 X.f (alloc.vec.Vec.deref br) = ok tr →
    BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st = ok stM →
    alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) X.bifs = ok bf →
    certcheck_mach.path_check.src_projs X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] = ok sp →
    certcheck_mach.path_check.apply_src_projs ar4 stM ps0 ssa_sym.sym.NONE = ok (ar4s, st2s, psT) →
    ps0 = { BeamcProofs.CertCheck.CutWalk.startP env rd lits bf br tr al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp } →
    Facts ar4 →
    BeamcProofs.CertCheck.PendPin.PendFree ps0 lits (ar4, stM) →
    ∀ (Zn : BeamcProofs.CertCheck.Region.Zones) (E : WEnv) ρ φ,
      CohAtE Zn (Reads.ofState σt.m) lits (ar4, stM) E ρ φ →
      E.csr = (fun r => some (entryCsr r)) → E.spEntry = pin.sp → E.ctx = pin.ctx → X.syms.Of E →
      E.view = pin.view → pin.view.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) →
      ∃ npin, BeamcProofs.CertCheck.Walk.CohAtP (fun E' =>
          BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E' ∧ E'.view = E.view)
          Zn (Reads.ofState σt.m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0)
          E.valNode npin lits (ar4, stM) ∧
        BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word ar4 ps0 npin

/-- **What the start's epoch is** (START-SIDE): the entry view reads the constant area, the machine's
memory holds the off-heap words, and the start's epoch opens in the run's prophecy with the machine's memory and the
entry view. From `sorted`
(the contract names no location twice) and `Inv`'s `Facts` and `ValUniq` the start's alive nodes
(`start_alive`) are in the arena, no pending result, and live (`AliveStart.aliveNode_start`, B3): the start
state holds each of them.
Owners: `sorted` the acceptance of the contracts (`check_mach_listed`), `sees` / `off` / `mem` / `slot` the
composition. -/
structure StartSide (X : CutCtx World) (c : Nat) (pin : EntryPin)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (σt : BeamcProofs.Sim.MachEv.State World) : Prop where
  sees : pin.view.Sees X.prog.literals
  off : BeamcProofs.Sim.MachEv.OffInMem X.prog σt
  fin : ∀ a x, (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).stable a = some x → a + 8 ≤ 2 ^ 64
  mem : ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
    TgtAt X pi ci ar0 w0 0 y psT lits → (ma pi ar0 w0).Opens y.2.1.epoch.val σt.m.mem pin.view
  /-- The prophecy `cm` is right at the start's own slot. -/
  slot : ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
    TgtAt X pi ci ar0 w0 0 y psT lits → SlotMem (cm pi ar0 w0) y.2.1 σt
  sorted : ∀ k, X.cert.contracts.val[c]? = some k → certcheck_mach.path_check.locs_sorted k = ok true

/-- `InvBody` at the path's start: its source conjunct is `SrcPart` itself. No barrier has passed, so no path has
lost its source (`SrcOff`) there. -/
abbrev StartBody (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets) (W : SegCalls)
    (σs : State World) (σt : BeamcProofs.Sim.MachEv.State World) (pi ci : Std.Usize)
    (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : Std.U64)
    (y : BeamcProofs.RouteB.Checker.Walk.WState) (psT : certcheck_mach.path_check.P) : Prop :=
  ∃ (Zn : BeamcProofs.CertCheck.Region.Zones)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal))
    (npin : Nat → Option (BitVec 64)),
    BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin y psT) Zn
        (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0) vn npin psT.lits
      (y.1, y.2.1) ∧
    BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn ∧
    (pin.ctx = σt.proc.ctxAddr ∧ BeamcProofs.CertCheck.VnLane.VnLane vn ∧ SlotMem (cm pi ar0 w0) y.2.1 σt ∧
      BeamcProofs.CertCheck.FactDefs.NodeFacts y.1 y.2.1 vn ∧
      MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (ma pi ar0 w0) ∧
      CurPinned psT y.2.1 npin) ∧
    BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word y.1 psT npin ∧
    (BeamcProofs.CertCheck.PendPin.PendFree psT psT.lits (y.1, y.2.1) ∧
      BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch) ∧
    SrcPart X c σs pi ci ar0 w0 psT vn (pw pi ar0 w0) y.2.1.epoch.val
      (LeftWord (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) npin) ∧
    TgtPc X W pin ci σt y

/-- **Start-side `apply_src_projs` obligation** (at `at = NONE`): discharged in `StartInv` from
`src_walk_of_accepted` + `SrcProjSound.src_projs_none_spec` + `ApplySrcProjs.cohAtP_apply_src_projs_start`. -/
def SrcProjsStartOb (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm)
    (ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa)
    (σs : State World) (σt : BeamcProofs.Sim.MachEv.State World) : Prop :=
  ∀ (pi ci : Std.Usize) ar0 w0 (y : BeamcProofs.RouteB.Checker.Walk.WState) psT lits
    w1 ar3 st stM env rd ar4 br bf tr sp ar4s st2s ps0 al,
    ci.val = c → Accepted X pi ci ar0 w0 →
    TgtAt X pi ci ar0 w0 0 y psT lits →
    ∀ (hpc : pi.val < X.cert.cut.paths.val.length) (hpx : pi.val < X.cert.paths.val.length),
    BeamcProofs.CertCheck.CutWalk.StartRun X.f X.cert X.abi X.bifs ci.val ar0 w0 w1 ar3 st env rd lits →
    AliveRun X.f X.cert X.abi ci.val ar0 al →
    certcheck_mach.path_check.paired_results ar3 X.f X.cert.cut.paths.val[pi.val]
      X.cert.paths.val[pi.val] (alloc.vec.Vec.deref rd) = ok (some br, ar4) →
    certcheck_mach.path_check.term_results ar4 X.f (alloc.vec.Vec.deref br) = ok tr →
    BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st = ok stM →
    alloc.slice.Slice.to_vec (BuiltinClone (Std.U32 × Std.U32 × Std.Usize)) X.bifs = ok bf →
    certcheck_mach.path_check.src_projs X.f X.cert.cut.paths.val[pi.val] X.cert.paths.val[pi.val] = ok sp →
    certcheck_mach.path_check.apply_src_projs ar4 stM ps0 ssa_sym.sym.NONE = ok (ar4s, st2s, psT) →
    ps0 = { BeamcProofs.CertCheck.CutWalk.startP env rd lits bf br tr al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp } →
    Facts ar4 → Facts ar4s →
    ∀ (Zn : BeamcProofs.CertCheck.Region.Zones) (E' : WEnv)
      (npin : Nat → Option (BitVec 64)),
      BeamcProofs.CertCheck.Walk.CohAtP (fun E'' =>
        BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E'' ∧ E''.view = E'.view)
        Zn (Reads.ofState σt.m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0)
        E'.valNode npin lits (ar4, stM) →
      E'.view = pin.view →
      BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn →
      (∀ a x, E'.view.stable a = some x → Zn.heap a 8) →
      (∀ t ∈ st.terms.val, ((wArena ar4)[t.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true →
        ∀ ty x, E'.valNode t.val = some (ty, x) → ty = .Term) →
      (∀ a x, (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).stable a = some x → a + 8 ≤ 2 ^ 64) →
      (∃ M, ma pi ar0 w0 stM.epoch.val = some M) →
      (∀ M a x, ma pi ar0 w0 stM.epoch.val = some M →
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).stable a = some x →
        M.read64 a = BitVec.ofNat 64 x.toNat) →
      (∀ (v : Std.U32) (u : Std.U32) (x : BeamcProofs.Spec.FullVal),
        v ∈ st.terms.val → ar4.nodes.val[v.val]? = some (.Val u) →
        E'.valNode v.val = some (.Term, x) →
        ∃ (ty : BeamcCore.Opt.ssa.ValType), X.f.val_types.val[u.val]? = some ty) →
      (∀ (v : Std.U32), v ∈ st.terms.val →
        ((wArena ar4)[v.val]?.any BeamcProofs.SsaSym.W.isValueNode) = true) →
      (∀ t ∈ st.terms.val, ∃ u, ar4.nodes.val[t.val]? = some (.Val u) ∧
        X.f.val_types.val[u.val]? = some .Term) →
      (∃ Es : BeamcProofs.SsaSym.Env,
        BeamcProofs.SsaSym.Ext.EnvDenote (absArena ar3) Es X.f X.entry
          (BeamcProofs.CertCheck.CutWalk.startP env rd lits bf br tr al)
          σs.frame.regs (cutBlock X c, 0) ∧
        ValLink ar3 ar3 E' Es) →
      ∃ npin' : Nat → Option (BitVec 64),
        (∀ i w, npin i = some w → npin' i = some w) ∧
        BeamcProofs.CertCheck.Walk.CohAtP (fun E'' =>
          BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E'' ∧ E''.view = E'.view)
          Zn (Reads.ofState σt.m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0)
          E'.valNode npin' lits (ar4s, st2s) ∧
        (∀ vn', (∀ t ∈ st.terms.val, vn' t.val = E'.valNode t.val) →
          BeamcProofs.CertCheck.FactDefs.NodeFacts ar4s st2s vn') ∧
        (∀ (t : Std.U32) (p : Std.U32 × Std.U32), p ∈ psT.src_proj_words.val → p.2 = t →
          WordNode ar4s t.val ∧ ∃ w x, npin' t.val = some w ∧
            BeamcProofs.Sim.LaneRepr pin.view .Term w x ∧
            BeamcProofs.CertCheck.FactDefs.ObjFacts st2s t x)

/-- **The start's body** (`StartBody`) on every accepted path of cut `c`. -/
theorem inv0_body {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hC : CutContract X entryCsr pin c σs σt) (R : Reads) (gcG : GcGrows)
    (srcStartBlock : ∀ (pi ci : Std.Usize) ar0 w0 (hpc : pi.val < X.cert.cut.paths.val.length),
      ci.val = c → Accepted X pi ci ar0 w0 → ∀ b,
      X.cert.cut.paths.val[pi.val].f_blocks.val[0]? = some b → b.val = cutBlock X c)
    -- the start's epoch (START-SIDE)
    (sd : StartSide X c pin cm ma σt)
    -- the start's `CohAtW` from the contract's `CohAtE` (`StartInv.startLift_of`)
    (lift : StartLiftOb X entryCsr pin c cm ma pw σt)
    -- the machine position at the cut (`TgtPc` at index 0; SEGPROD, P4)
    (tpc : ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
      TgtAt X pi ci ar0 w0 0 y psT lits → TgtPc X W pin ci σt y)
    -- the start's state and literals name only values the start contract names (START-NODES)
    (sr : BeamcProofs.CertCheck.PendFreeStart.StartReads X c)
    -- the returned values of the run are of their SSA values' types
    (pwT : ∀ pi ar0 w0, BeamcProofs.CertCheck.PendFreeStart.RetsTyped X.f (pw pi ar0 w0))
    -- path-start `apply_src_projs` at `at = NONE` keeps `CohAtE`, `NodeFacts`, and `ViewFacts`
    (asp0 : SrcProjsStartOb X entryCsr pin c cm ma σs σt)
    -- soundness of `src_must_facts` for the start contract's SSA value environment (`Es.val`)
    (smSound : ∀ ci ar0 w0 w1 ar3 ar4 st stM env rd lits (Es : Env),
      ci.val = c →
      StartRun X.f X.cert X.abi X.bifs c ar0 w0 w1 ar3 st env rd lits →
      ar3.overflow = false →
      ar3.nodes.val <+: ar4.nodes.val →
      (∀ ps : certcheck_mach.path_check.P, ps.env = env → ps.readable = rd →
        BeamcProofs.SsaSym.Ext.EnvDenote (absArena ar3) Es X.f X.entry ps σs.frame.regs
          (cutBlock X c, 0)) →
      BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st = ok stM →
      BeamcProofs.CertCheck.SrcMustFacts.TagsSound ar4 st (fun ov => Es.val ov.val) stM.tags.val ∧
      BeamcProofs.CertCheck.SrcMustFacts.SizesSound ar4 st (fun ov => Es.val ov.val) stM.sizes.val ∧
      (∀ (w ov : Std.U32), w ∈ st.terms.val → ar4.nodes.val[w.val]? = some (.Val ov) →
        env.val[ov.val]? = some ssa_sym.sym.NONE ∧ rd.val[ov.val]? = some true)) :
    ∀ pi ci ar0 w0, ci.val = c → Accepted X pi ci ar0 w0 → ∀ y psT lits, TgtAt X pi ci ar0 w0 0 y psT lits →
      BeamcProofs.CertCheck.Walk.Facts y.1 → BeamcProofs.CertCheck.Walk.ValUniq y.1 →
      StartBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT := by
  intro pi ci ar0 w0 hci hacc y psT lits ht fa huq
  have htpc := tpc pi ci ar0 w0 y psT lits hci hacc ht
  have hpf := BeamcProofs.CertCheck.PendFreeStart.pendFree_start sr pi ci ar0 w0 y psT lits hci hacc ht
  have hst := BeamcProofs.CertCheck.StartTerms.terms_tgtAt ht fa.2.2.1
  have hsm := sd.mem pi ci ar0 w0 y psT lits hci hacc ht
  have hsl0 := sd.slot pi ci ar0 w0 y psT lits hci hacc ht
  have hls : ∀ hk : ci.val < X.cert.contracts.val.length,
      certcheck_mach.path_check.locs_sorted X.cert.contracts.val[ci.val] = ok true :=
    fun hk => sd.sorted _ (by rw [← hci]; exact List.getElem?_eq_getElem hk)
  have hsa : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch :=
    BeamcProofs.CertCheck.AliveStart.aliveNode_start hls ht fa huq hpf.1
  have hsl : ∀ L : Nat → Prop, BeamcProofs.CertCheck.LiveWalk.Cov L y.1 y.2.1 →
      ∀ u, BeamcProofs.CertCheck.Walk.AliveVal y.1 psT y.2.1.epoch u → L u := fun _ cv =>
    BeamcProofs.CertCheck.AliveStart.aliveVal_start hls ht fa huq cv
  have hsb := fun hpc => srcStartBlock pi ci ar0 w0 hpc hci hacc
  have ht0 := ht
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htr, hsmust, hbf, hsp, hasp, hw⟩ := ht
  have hsmf0 := hw.1
  obtain ⟨rfl, rfl, rfl⟩ := WalkRun.zero hw.2 rfl
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsmust
  have hmf_ep : stM.epoch = st.epoch := by
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]
  have hmf_mv : stM.moved = st.moved := by
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]
  have g := paired_results_grow hpr
  obtain ⟨p4s, o4s, ⟨ts2s, tg2s, sz2s, hst2s⟩, ⟨ws0, hps0_eq⟩⟩ := apply_src_projs_fields hasp
  have g4s : BeamcProofs.CertCheck.AddSound.Grows ar4 ar4s := ⟨p4s, o4s⟩
  have fa4 : Facts ar4 :=
    facts_back' (a := (ar4, st)) (b := (ar4s, st2s)) ⟨g4s.1, g4s.2⟩ fa
  have fa3 : Facts ar3 :=
    facts_back' (a := (ar3, st)) (b := (ar4, st)) ⟨g.1, g.2⟩ fa4
  have pf4 : BeamcProofs.CertCheck.PendPin.PendFree
      { startP env rd lits bf br tr al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp } lits (ar4, st) := by
    obtain ⟨scov0, slrl0⟩ := sr ar0 w0 w1 ar3 st env rd lits (hci ▸ hsr)
    have hL := BeamcProofs.CertCheck.PendFreeStart.startRead_notPend
      (ps := { startP env rd lits bf br tr al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp }) rfl hpr fa4.2.2.1
    exact ⟨(scov0.mono g).monoL hL, fun p hp => ((slrl0 p hp).mono g).monoL hL,
      fun p hp => by simp [startP] at hp⟩
  have cov_must : ∀ {L : Nat → Prop} {a : BeamcCore.Opt.ssa_sym.sym.Arena},
      BeamcProofs.CertCheck.LiveWalk.Cov L a st →
      BeamcProofs.CertCheck.LiveWalk.Cov L a stM := by
    intro L a hc x hx
    have hbt := (BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_below hsmust).2.1
    have heq := hmf; unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at heq
    refine hc x ?_
    rcases hx with (⟨e, he, ex⟩ | ⟨e, he, ex⟩ | ⟨e, he, ex⟩ | ⟨e, he, ex⟩ | ⟨t, ht, tx⟩) | ⟨hf, hx⟩
    · exact .inl (.inl ⟨e, by rwa [heq] at he, ex⟩)
    · exact .inl (.inr (.inl ⟨e, by rwa [heq] at he, ex⟩))
    · rcases hbt e he with h0 | ⟨hm, _⟩
      · exact .inl (.inr (.inr (.inl ⟨e, h0, ex⟩)))
      · exact .inl (.inr (.inr (.inr (.inr ⟨e.1, hm, ex⟩))))
    · exact .inl (.inr (.inr (.inr (.inl ⟨e, by rwa [heq] at he, ex⟩))))
    · exact .inl (.inr (.inr (.inr (.inr ⟨t, by rwa [heq] at ht, tx⟩))))
    · exact .inr ⟨by rwa [heq] at hf, by rwa [heq] at hx⟩
  have pf4M : BeamcProofs.CertCheck.PendPin.PendFree
      { startP env rd lits bf br tr al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp } lits (ar4, stM) :=
    ⟨cov_must pf4.1, pf4.2.1, pf4.2.2⟩
  have lift' := lift pi ci ar0 w0
    (ar4s, st2s, { step := 0#u32, choice := 0#u32 }, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
    psT lits w1 ar3 st stM env rd ar4 br bf tr sp ar4s st2s
    { startP env rd lits bf br tr al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp } al
    hci hacc ht0 hpc hpx hsr hal hpr htr hsmust hbf hsp hasp rfl fa4 pf4M
  obtain ⟨-, hmod, hpcσ, -, -, hreach, hsafe, hview, hpctx, hstart⟩ := hC
  subst hci
  obtain ⟨Zn, Es, Ew, ρ, φ, hco, hzi, henv, htyped, hlit, hnames, ⟨hlink, hvl⟩, hcsr, hspE, hctx, hvw, hlb, hvn, hsy⟩ :=
    hstart ar0 w0 w1 ar3 st env rd lits hsr fa3
  have hstFacts := (BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr).1
  have ⟨hTagsS, hSizesS, hStartRead⟩ := smSound ci ar0 w0 w1 ar3 ar4 st stM env rd lits Es rfl hsr fa3.2.2.1 g.1 henv hsmust
  have hterm3 : ∀ w ∈ st.terms.val, w.val < ar3.nodes.val.length :=
    fun w hw => hco.2.2.1.2.1 w (by simpa [BeamcProofs.Ssa.deref_val] using hw)
  have hterm4 : ∀ w ∈ st.terms.val, w.val < ar4.nodes.val.length :=
    fun w hw => lt_of_lt_of_le (hterm3 w hw) g.1.length_le
  have hpre_get : ∀ {i : Nat} {nd}, i < ar3.nodes.val.length →
      ar4.nodes.val[i]? = some nd → ar3.nodes.val[i]? = some nd := by
    intro i nd hlt hn
    obtain ⟨sfx, hsfx⟩ := g.1
    rw [← hsfx, List.getElem?_append_left hlt] at hn
    exact hn
  have hdenote_val : ∀ {w ov : Std.U32} {v}, ar3.nodes.val[w.val]? = some (.Val ov) →
      BeamcProofs.SsaSym.denote (absArena ar3) Es w.val = some v → Es.val ov.val = some v := by
    intro w ov v hn hd
    rw [BeamcProofs.SsaSym.denote] at hd
    simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hn, Option.map_some,
      BeamcProofs.SsaSym.Ext.absNode] at hd
    exact hd
  have hcorr3 : ∀ (w ov : Std.U32) v, w ∈ st.terms.val →
      ar3.nodes.val[w.val]? = some (.Val ov) →
      ov ≠ ssa_sym.sym.NONE → st.raw.val[ov.val]? ≠ some true →
      Ew.valNode w.val = some (.Term, v) → Es.val ov.val = some v := by
    intro w ov v hw hnode _ _ hvnw
    exact hdenote_val hnode (hlink w.val .Term v (hterm3 w hw) hvnw)
  have hnf3 : BeamcProofs.CertCheck.FactDefs.NodeFacts ar3 stM Ew.valNode := by
    refine BeamcProofs.CertCheck.SrcMustFacts.nodeFacts_of_sound hstFacts.1 hstFacts.2 ?_ ?_ hterm3 hcorr3
    · intro e he
      rcases hTagsS e he with h | ⟨hm, ov, hnode, hne, hnr, hp⟩
      · exact .inl h
      · exact .inr ⟨hm, ov, hpre_get (hterm3 e.1 hm) hnode, hne, hnr, hp⟩
    · intro e he
      rcases hSizesS e he with h | ⟨hp, hm, ov, hnode, hne, hnr, hsz⟩
      · exact .inl h
      · exact .inr ⟨hp, hm, ov, hpre_get (hterm3 e.1 hm) hnode, hne, hnr, hsz⟩
  have hcoM : CohAtE Zn (Reads.ofState σt.m) lits (ar3, stM) Ew ρ φ := by
    have heq := hmf; unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at heq
    have hregs : stM.regs = st.regs := by rw [heq]
    have hflags : stM.flags = st.flags := by rw [heq]
    have hmem : stM.mem = st.mem := by rw [heq]
    have hmemf : stM.mem_facts = st.mem_facts := by rw [heq]
    have hroom : stM.room = st.room := by rw [heq]
    have hheap0 : stM.heap0 = st.heap0 := by rw [heq]
    have hterms : stM.terms = st.terms := by rw [heq]
    have hslo : stM.stack_lo = st.stack_lo := by rw [heq]
    have hshi : stM.stack_hi = st.stack_hi := by rw [heq]
    have hcs : stM.ctx_slots = st.ctx_slots := by rw [heq]
    have hregM : BeamcProofs.CertCheck.Region.RegionFacts Zn Ew ρ stM := by
      have zone : ∀ a x, Ew.view.stable a = some x → a + 8 ≤ 2 ^ 64 ∧ Zn.heap a 8 := by
        intro a x hx
        have hx' : (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt).stable a = some x := by
          rw [hvw] at hx; exact hview.1 a x hx
        refine ⟨?_, hzi.view a x hx'⟩
        have hm := BeamcProofs.RouteB.Cut.Word.heapView_in_mem sd.off a x hx'
        unfold BeamcProofs.Sim.Memory.words at hm
        split at hm
        · omega
        · cases hm
      refine ⟨fun k w h0 hw => hco.2.2.2.2.1.region.stack k w h0 ?_,
        hco.2.2.2.2.1.region.ctx,
        fun b k w h0 hw => hco.2.2.2.2.1.region.alloc b k w h0 ?_,
        fun b k w h0 hw => ?_,
        fun b k w => ?_⟩
      · unfold BeamcProofs.CertCheck.Region.StackWord at hw ⊢; rwa [hslo, hshi] at hw
      · unfold BeamcProofs.CertCheck.Region.HeapWord at hw ⊢; rwa [hroom, hheap0] at hw
      · have hb_mem : b ∈ st.terms.val := by
          have := BeamcProofs.CertCheck.Region.contains_mem hw.1
          rwa [BeamcProofs.Ssa.deref_val, hterms] at this
        have hlt3 := hterm3 b hb_mem
        obtain ⟨tag, htag, hbc⟩ := hw.2.2
        have hnode : ∃ ov, ar3.nodes.val[b.val]? = some (.Val ov) ∧
            ∀ v, Es.val ov.val = some v → BeamcProofs.SsaSym.valLane v = .Term := by
          rcases BeamcProofs.CertCheck.HeapZoneOf.fact_of_entry htag with hmax | ⟨e, he, h1, _⟩
          · exfalso
            rw [hmax] at hbc
            rcases hbc with hbx | hcn
            · unfold BeamcProofs.CertCheck.Region.boxedTest at hbx
              rw [ite_eq_right (fun h => by
                have hv := congrArg UScalar.val h
                rw [BeamcProofs.CertCheck.HeapZoneOf.max_val, BeamcProofs.CertCheck.HeapZoneOf.tag_boxed] at hv
                omega)] at hbx
              cases Result.ok_injective hbx
            · unfold BeamcProofs.CertCheck.Region.consTest at hcn
              rw [ite_eq_right (fun h => by
                have hv := congrArg UScalar.val h
                rw [BeamcProofs.CertCheck.HeapZoneOf.max_val, BeamcProofs.CertCheck.HeapZoneOf.tag_list] at hv
                omega)] at hcn
              cases Result.ok_injective hcn
          · rcases hTagsS e (by simpa [BeamcProofs.Ssa.deref_val] using he) with h0 | ⟨_, ov, hn4, _, _, hp⟩
            · rw [hstFacts.1] at h0; cases h0
            · rw [h1] at hn4
              exact ⟨ov, hpre_get hlt3 hn4, fun v hv => (hp v hv).1⟩
        obtain ⟨ov, hov, hvl_ov⟩ := hnode
        have hlive : Ew.live b.val := by
          have hrl := hco.2.2.2.2.2.2.1 b.val (.inl (.inr (.inr (.inr (.inr ⟨b, hb_mem, rfl⟩)))))
          exact (hrl ar3 ⟨List.prefix_refl _, fun h => h⟩ hco.2.2.2.2.1.noOvf hco.2.2.2.2.1.small
            fa3.1) b.val .refl
            (by rw [BeamcProofs.CertCheck.Rebuild.w_plain hov (by simp [decodeLeaf])]; rfl)
        have hisv : ((wArena ar3)[b.val]?.any isValueNode) = true := by
          rw [BeamcProofs.CertCheck.Rebuild.w_plain hov (by simp [decodeLeaf])]
          rfl
        obtain ⟨t, v, hvnw, hlr⟩ := hco.2.2.2.2.1.pv.value b.val hlive hisv
        have hes_v : Es.val ov.val = some v := hdenote_val hov (hlink b.val t v hlt3 hvnw)
        have ht_term : t = .Term := (hvl b.val t v hvnw).trans (hvl_ov v hes_v)
        subst ht_term
        exact BeamcProofs.CertCheck.HeapZoneOf.termWord_region zone hlr (hnf3.val b v hisv hvnw) hw
      · intro hw hcur
        have hce : certcheck_mach.cursor_region_of stM b k w = certcheck_mach.cursor_region_of st b k w := by
          unfold certcheck_mach.cursor_region_of; rw [hcs]
        rw [hce] at hcur; exact hco.2.2.2.2.1.region.cursor b k w hw hcur
    exact ⟨⟨by rw [hregs]; exact hco.1.1,
        fun r x hx => hco.1.2.1 r x (by unfold RegHolds at *; rwa [hregs] at hx),
        by rw [hflags]; exact hco.1.2.2⟩,
      fun e he => hco.2.1 e (by rwa [← hmem]),
      by have h := hco.2.2.1; unfold BeamcProofs.CertCheck.Region.RegionBelow at *; rwa [hroom, hheap0, hterms, hcs],
      hco.2.2.2.1,
      ⟨hco.2.2.2.2.1.pv, hco.2.2.2.2.1.fv,
        ⟨fun r x hx => hco.2.2.2.2.1.hm.regs r x (by unfold RegHolds at *; rwa [hregs] at hx),
          fun hf => by rw [hflags]; exact hco.2.2.2.2.1.hm.flags (by rwa [← hflags]),
          by rw [hmf_ep, hmem]; exact hco.2.2.2.2.1.hm.mem,
          by rw [hmemf, hmem, hmf_ep]; exact hco.2.2.2.2.1.hm.facts,
          by rw [hmf_ep]; exact hco.2.2.2.2.1.hm.view⟩,
        hco.2.2.2.2.1.noOvf, hco.2.2.2.2.1.small, by rw [hmem]; exact hco.2.2.2.2.1.mem8, hregM,
        by rw [hmem]; exact hco.2.2.2.2.1.memSpCtx⟩,
      hco.2.2.2.2.2.1, cov_must hco.2.2.2.2.2.2.1, hco.2.2.2.2.2.2.2.1, hco.2.2.2.2.2.2.2.2⟩
  obtain ⟨E', ρ', φ', hco', -, hval, hcsr', hsp', hctx', hvw', hks⟩ := cohAtE_grow _ hcoM ⟨g.1, g.2⟩ fa4 hlb
  have hcsrE : E'.csr = fun r => some (entryCsr r) := by
    funext r
    exact hcsr' r (entryCsr r) (by rw [hcsr])
  let y0 : BeamcProofs.RouteB.Checker.Walk.WState :=
    (ar4s, st2s, { step := 0#u32, choice := 0#u32 }, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
  obtain ⟨npin, hcoF4, hpp4⟩ := lift' Zn E' ρ' φ' hco' hcsrE (hsp'.trans hspE)
    (hctx'.trans hctx)
    (BeamcProofs.CertCheck.Walk.wordStable_syms X.syms Ew E' ⟨hsp', hctx', hcsr', hks⟩ hsy) (by rw [hvw', hvw]) hview
  have htags0 : st.tags.val = [] := (BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr).1.1
  have hsizes0 : st.sizes.val = [] := (BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr).1.2
  have hpw0 : ({ startP env rd lits bf br tr al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp }).src_proj_words.val = [] := rfl
  have hasp_all :
      ∃ npin' : Nat → Option (BitVec 64),
        (∀ i w, npin i = some w → npin' i = some w) ∧
        BeamcProofs.CertCheck.Walk.CohAtP (fun E'' =>
          BeamcProofs.CertCheck.Walk.WalkEnv entryCsr pin.sp pin.ctx X.syms E'' ∧ E''.view = E'.view)
          Zn (Reads.ofState σt.m) (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi ar0 w0) (ma pi ar0 w0)
          E'.valNode npin' lits (ar4s, st2s) ∧
        (∀ vn', (∀ t ∈ st.terms.val, vn' t.val = E'.valNode t.val) →
          BeamcProofs.CertCheck.FactDefs.NodeFacts ar4s st2s vn') ∧
        (∀ (t : Std.U32) (p : Std.U32 × Std.U32), p ∈ psT.src_proj_words.val → p.2 = t →
          WordNode ar4s t.val ∧ ∃ w x, npin' t.val = some w ∧
            BeamcProofs.Sim.LaneRepr pin.view .Term w x ∧
            BeamcProofs.CertCheck.FactDefs.ObjFacts st2s t x) := by
    by_cases hnone : ∀ p ∈ sp.val, p.at ≠ ssa_sym.sym.NONE
    · obtain ⟨rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_noop hasp hnone
      refine ⟨npin, fun _ _ h => h, hcoF4, fun vn' hvn' => ?_,
        fun t p hp _ => by rw [hpw0] at hp; cases hp⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro e he
        rcases hTagsS e he with h0 | ⟨htM, _, _, _, _, _⟩
        · rw [hstFacts.1] at h0; cases h0
        · exact Nat.lt_of_lt_of_le (hterm3 e.1 htM) g.1.length_le
      · intro e he
        rcases hSizesS e he with h0 | ⟨_, htM, _, _, _, _⟩
        · rw [hstFacts.2] at h0; cases h0
        · exact Nat.lt_of_lt_of_le (hterm3 e.1 htM) g.1.length_le
      · intro e he
        rcases hSizesS e he with h0 | ⟨hpos, _, _, _, _, _⟩
        · rw [hstFacts.2] at h0; cases h0
        · exact hpos
      · intro t x _ hv
        refine ⟨fun e he h1 => ?_, fun e he h1 => ?_⟩
        · rcases hTagsS e he with h0 | ⟨htM, ov, hn4, _, _, hp⟩
          · rw [hstFacts.1] at h0; cases h0
          · rw [h1] at hn4
            rw [hvn' t (by rwa [← h1]), hval] at hv
            have hlt3 := hterm3 t (by rwa [← h1])
            have hes_v : Es.val ov.val = some x :=
              hdenote_val (hpre_get hlt3 hn4) (hlink t.val .Term x hlt3 hv)
            exact (hp x hes_v).2
        · rcases hSizesS e he with h0 | ⟨_, htM, ov, hn4, _, _, hp⟩
          · rw [hstFacts.2] at h0; cases h0
          · rw [h1] at hn4
            rw [hvn' t (by rwa [← h1]), hval] at hv
            have hlt3 := hterm3 t (by rwa [← h1])
            have hes_v : Es.val ov.val = some x :=
              hdenote_val (hpre_get hlt3 hn4) (hlink t.val .Term x hlt3 hv)
            exact hp x hes_v
    · have hst4 : ∀ t ∈ st.terms.val, ∃ u, ar4.nodes.val[t.val]? = some (.Val u) ∧
          X.f.val_types.val[u.val]? = some .Term := fun t ht => by
        obtain ⟨u, hu, hty⟩ := BeamcProofs.CertCheck.StartTerms.terms_startRun hsr fa3.2.2.1 t ht
        exact ⟨u, BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 hu, hty⟩
      have hsm4 : ma pi ar0 w0 stM.epoch.val = some σt.m.mem := by
        simpa [y0, hst2s] using hsm.1
      exact asp0 pi ci ar0 w0 y0 psT lits w1 ar3 st stM env rd ar4 br bf tr sp ar4s st2s
        { startP env rd lits bf br tr al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp } al
        rfl hacc ht0 hpc hpx hsr hal hpr htr hsmust hbf hsp hasp rfl fa4 fa Zn E' npin hcoF4
        (by rw [hvw', hvw]) hzi.zin
        (fun a x hx => hzi.view a x (hview.1 a x (by rw [← hvw, ← hvw']; exact hx)))
        (fun t ht _ ty x htx => by
          obtain ⟨u, hu3, hty⟩ := BeamcProofs.CertCheck.StartTerms.terms_startRun hsr fa3.2.2.1 t ht
          rw [hval] at htx
          have hd := hlink t.val ty x (List.getElem?_eq_some_iff.mp hu3).1 htx
          rw [BeamcProofs.SsaSym.denote] at hd
          simp [BeamcProofs.SsaSym.Ext.absArena, BeamcProofs.SsaSym.Ext.absNode, hu3] at hd
          exact (hvl t.val ty x htx).trans (htyped.1 u.val .Term x hty hd).1)
        sd.fin ⟨σt.m.mem, hsm4⟩
        (fun M a x hM hx => by
          rw [hsm4] at hM; cases hM
          have hw := BeamcProofs.RouteB.Cut.Word.heapView_in_mem sd.off a x hx
          unfold BeamcProofs.Sim.Memory.words at hw
          split at hw
          · have e := Option.some.inj hw; subst e
            apply BitVec.eq_of_toNat_eq; simp
          · cases hw)
        (fun v u _ hv hu _ => by
          obtain ⟨u', hu', hty⟩ := hst4 v hv
          rw [hu'] at hu; cases hu; exact ⟨.Term, hty⟩)
        (fun v hv => by
          obtain ⟨u, hu, _⟩ := hst4 v hv
          simp [wArena, hu, BeamcProofs.SsaSym.W.isValueNode, ofExtractedLeaf, decodeLeaf, ofExtracted])
        hst4
        ⟨Es, henv (startP env rd lits bf br tr al) rfl rfl,
          fun i t v hi hv => hlink i t v hi (by rw [← hval]; exact hv)⟩
  obtain ⟨npin', hnp_mono, hcoF, hnf, hpw⟩ := hasp_all
  have hpp : BeamcProofs.CertCheck.PendPin.PendPinned (pw pi ar0 w0).word ar4s psT npin' := by
    intro v hv
    have hv0 : BeamcProofs.CertCheck.PendPin.Pend
        { startP env rd lits bf br tr al X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp } v := by
      obtain ⟨e, he, hne, u, hu, hve⟩ := hv
      rw [hps0_eq] at he
      exact ⟨e, he, by rw [hps0_eq] at hne; exact hne, u, hu, hve⟩
    rcases hpp4 v hv0 with ⟨j, hj⟩ | ⟨k, w, ⟨v1, hval, hkv⟩, hw, hnp⟩
    · exact .inl ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hj⟩
    · exact .inr ⟨k, w, ⟨v1, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hval, hkv⟩, hw, hnp_mono _ _ hnp⟩
  -- the pending results mean what their calls will return, from here on (`PendVal`)
  have hov4 : ar4.overflow = false := fa4.2.2.1
  obtain ⟨scov, slrl⟩ := sr ar0 w0 w1 ar3 st env rd lits hsr
  have hcoR := BeamcProofs.CertCheck.Walk.CohAtP.revalue
    (D := fun i => ¬ BeamcProofs.CertCheck.PendFreeStart.StartRead (alloc.vec.Vec.deref rd) ar3 i)
    (vn' := BeamcProofs.CertCheck.PendFreeStart.retVn (pw pi ar0 w0) (startP env rd lits bf br tr al) ar3 ar4
      (alloc.vec.Vec.deref rd) E'.valNode) hcoF (fun _ h => h)
    ((BeamcProofs.CertCheck.PendFreeStart.apply_src_projs_cov hasp
      ((cov_must (scov.mono g)).monoL fun i h hn => hn h) (by intro p hp; simp [startP] at hp)).1)
    (fun p hp => ((slrl p hp).mono ⟨g.1.trans g4s.1, fun h => g4s.2 (g.2 h)⟩).monoL fun i h hn => hn h)
    (fun i hi => BeamcProofs.CertCheck.PendFreeStart.retVn_start rfl hpr hov4 (Classical.not_not.mp hi))
  have hep2s : st2s.epoch = st.epoch := by rw [hst2s, hmf_ep]
  have hmv2s : st2s.moved = st.moved := by rw [hst2s, hmf_mv]
  have hcoS := hcoR.setEpoch (P' := CutEnvV X entryCsr pin (ma pi ar0 w0) Zn npin'
      y0 psT) st2s.epoch.val
    fun E cv ll vw em hE => ⟨hE.1, BeamcProofs.CertCheck.Walk.EpochEnv.opens em hsm.1
      (fun a x hx => BeamcProofs.RouteB.Cut.Word.heapView_in_mem sd.off a x (vw.1 a x hx))
      (fun x w hx => by rw [hE.2, hvw', hvw]; exact sd.sees x w hx) (hsl E.live cv)
        ⟨⟨fun a x hx => hzi.view a x (vw.1 a x hx), fun t ht =>
          (hst t ht).elim .inl fun ⟨p, hp, hpt⟩ =>
            .inr (by rw [hE.2, hvw', hvw]; exact hpw t p hp hpt)⟩,
          .here (fun y hy => by
              have h0 := (BeamcProofs.CertCheck.StartNodes.startShape_of_startRun hsr g hov4).epoch
              exact Nat.le_antisymm hy.1 (by show st2s.epoch.val ≤ y; rw [hep2s]; exact h0.le.trans (Nat.zero_le y)))
            ⟨by rw [hE.2, hvw', hvw]; exact hsm.2, _, hsm.1, fun a x hx => BeamcProofs.RouteB.Cut.Word.heapView_in_mem sd.off a x (vw.1 a x hx)⟩⟩⟩
  -- nothing is moved yet
  have hmv : ∀ {vn' : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {hv' : BeamcProofs.Sim.HeapView}
      {np : Nat → Option (BitVec 64)},
      MovedInv X pi ci ar0 w0 vn' ar4s st2s.moved.val st2s.epoch np hv' (ma pi ar0 w0) :=
    fun m _ _ _ _ _ a q Es' _ _ _ _ _ _ _ => by
      rw [hmv2s, (BeamcProofs.CertCheck.TagsWalk.startRun_facts hsr).2.1]
      exact BeamcProofs.CertCheck.MovedWords.pastVal_nil E'
        (by rw [hep2s]; exact (BeamcProofs.CertCheck.StartNodes.startShape_of_startRun hsr g hov4).epoch)
  obtain ⟨npinC, moreC, hcpC, hcoC⟩ := cohAtP_pinCur hcoS hsa
    (P' := fun np => CutEnvV X entryCsr pin (ma pi ar0 w0) Zn np y0 psT)
    (fun _ hm _ h => ⟨h.1, { h.2 with known := ⟨h.2.known.1.pins hm, h.2.known.2⟩ }⟩)
  have hpsT_lits : psT.lits = lits := by rw [hps0_eq]; rfl
  refine ⟨Zn, _, npinC, (by rw [hpsT_lits, seen_zero (by first | rfl | simp)]; exact hcoC), hzi.zin,
    ⟨hpctx, BeamcProofs.CertCheck.PendFreeStart.vnLane_ret (by rw [hval]; exact hvl), hsl0,
      ?_, hmv, hcpC⟩,
    hpp.keep (List.prefix_refl _) fun x hx hnf => by
      obtain ⟨k, w, -, -, hw⟩ := (hpp x hx).resolve_left fun ⟨j, hj⟩ => hnf j hj
      exact (moreC x w hw).trans hw.symm,
    ⟨by rwa [hpsT_lits], hsa⟩, ?_, htpc⟩
  · refine hnf _ fun w hw => ?_
    obtain ⟨ov, hu3, -⟩ := BeamcProofs.CertCheck.StartTerms.terms_startRun hsr fa3.2.2.1 w hw
    have hsr_w : BeamcProofs.CertCheck.PendFreeStart.StartRead (alloc.vec.Vec.deref rd) ar3 w.val := by
      have hrl := scov w.val (.inl (.inr (.inr (.inr (.inr ⟨w, hw, rfl⟩)))))
      exact (hrl ar3 ⟨List.prefix_refl _, fun h => h⟩ hco.2.2.2.2.1.noOvf hco.2.2.2.2.1.small
        fa3.1) w.val .refl
        (by rw [BeamcProofs.CertCheck.Rebuild.w_plain hu3 (by simp [decodeLeaf])]; rfl)
    exact BeamcProofs.CertCheck.PendFreeStart.retVn_start
      (pw := pw pi ar0 w0) (ps := startP env rd lits bf br tr al) (vn := E'.valNode)
      rfl hpr hov4 hsr_w
  intro arS0 psS0 wS0 hs
  have hasp0 := hasp
  obtain ⟨hpc', hpx', hsg', w1', ar3', st', stM', env', rd', lits', ar4', br', bf', tr', sp', ar4s, st2s, ps0, ar5, st3, ps, cur,
    tend, mem, ar6, st4, heap, st5, heap0, st0, st6, room, al', hsr', hal', hpr', htr', hsm', hbf', hsp', hasp, ⟨smf0', hsmf0', hloop⟩, hmem, hh1,
    hst0, hh2, hrm, rfl, rfl⟩ := hs
  have hps0 : ps0.env = env' ∧ ps0.readable = rd' ∧ ps0.next_pair = 0#usize ∧
      ps0.decided = alloc.vec.Vec.new _ ∧ ps0.lit_at.val = [] ∧
      ps0.lits_ep.val = [] ∧ ps0.alive = al' := by
    unfold certcheck_mach.path_check.apply_src_projs at hasp
    obtain ⟨⟨_, _, _⟩, -, hasp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hasp
    have e := Result.ok_injective hasp
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpre4s : ar4'.nodes.val <+: ar4s.nodes.val ∧ st2s.epoch = st'.epoch := by
    have hmf' := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm'
    have hep' : stM'.epoch = st'.epoch := by
      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf'; rw [hmf']
    unfold certcheck_mach.path_check.apply_src_projs at hasp
    obtain ⟨⟨a', s', w'⟩, hl', hasp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hasp
    have e := Result.ok_injective hasp
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, -⟩ := e
    unfold certcheck_mach.path_check.apply_src_projs_loop at hl'
    refine BeamcProofs.Opt.Escape.loop_success _
      (fun y => ar4'.nodes.val <+: y.1.nodes.val ∧ y.2.1.epoch = st'.epoch)
      (fun y => ar4'.nodes.val <+: y.1.nodes.val ∧ y.2.1.epoch = st'.epoch)
      ?_ ?_ _ _ ⟨List.prefix_refl _, hep'⟩ hl'
    · rintro ⟨a, s, ws, kl, j⟩ x' ⟨p, hep⟩ step
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as q; peel_bind step as ⟨a1, s1, ws1, kl1⟩ with hbr; peel_bind step as j1
        ok_inj step; subst step
        split at hbr
        · peel_bind hbr as bk; peel_bind hbr as ⟨s2, w1⟩ with hw1
          have es2 : s2 = s := by
            split at hw1
            · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
            · peel_bind hw1 as w_p
              split at hw1
              · peel_bind hw1 as w2; exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
              · exact (Prod.mk.inj (Result.ok_injective hw1)).1.symm
          change (if (w1 != ssa_sym.sym.NONE) = true then _ else _) = ok (a1, s1, ws1, kl1) at hbr
          split at hbr
          · peel_bind hbr as b'; peel_bind hbr as v3; peel_bind hbr as b1'; peel_bind hbr as v4
            peel_bind hbr as v5; peel_bind hbr as i1'
            obtain ⟨⟨k, a2⟩, himm, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨ad, a3⟩, hadd, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            obtain ⟨⟨l, a4⟩, hint, hbr⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hbr
            peel_bind hbr as v6
            have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, -, -⟩ := e3
            refine ⟨p.trans ((BeamcProofs.CertCheck.AddSound.imm_grows himm).1.trans
              ((BeamcProofs.CertCheck.AddSound.add_sound (ρ := fun _ => 0) hadd).1.trans
                (BeamcProofs.CertCheck.AddSound.intern_grows hint).1)), ?_⟩
            show s2.epoch = st'.epoch; rw [es2]; exact hep
          · peel_bind hbr as kl2
            have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, -, -⟩ := e3
            exact ⟨p, by show s2.epoch = st'.epoch; rw [es2]; exact hep⟩
        · have e3 := Result.ok_injective hbr; simp only [Prod.mk.injEq] at e3; obtain ⟨rfl, rfl, -, -⟩ := e3
          exact ⟨p, hep⟩
      · simp at step
    · rintro ⟨a, s, ws, kl, j⟩ y ⟨p, hep⟩ step
      unfold certcheck_mach.path_check.apply_src_projs_loop.body at step; dsimp only at step
      split at step
      · peel_bind step as q; peel_bind step as ⟨a1, s1, ws1, kl1⟩; peel_bind step as j1; simp at step
      · ok_inj step; subst step; exact ⟨p, hep⟩
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := startRun_det hsr' hsr
  obtain rfl := AliveRun.det hal hal'
  rw [hpr] at hpr'
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
  obtain ⟨rfl, rfl⟩ := hpr'
  rw [htr] at htr'; obtain rfl := Result.ok_injective htr'
  rw [hsmust] at hsm'; obtain rfl := Result.ok_injective hsm'
  rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
  rw [hsp] at hsp'; obtain rfl := Result.ok_injective hsp'
  rw [hasp0] at hasp
  simp only [Result.ok.injEq, Prod.mk.injEq] at hasp
  obtain ⟨rfl, rfl, rfl⟩ := hasp
  rw [hsmf0] at hsmf0'; obtain rfl := Result.ok_injective hsmf0'
  obtain ⟨n, stp, e, qE, -, hw2⟩ := path_loop1_walk hloop
  obtain ⟨kenv, krd, knp, kdec⟩ := WalkRun.keep hw2
  rw [hps0.1] at kenv
  rw [hps0.2.1] at krd
  rw [hps0.2.2.1] at knp
  rw [hps0.2.2.2.1] at kdec
  have g45 := walkRun_grow R gcG (barGrows gcG) hw2 (.inr (fun k hk => by cases hk))
  have pre : ar3.nodes.val <+: arS0.nodes.val :=
    g.1.trans (hpre4s.1.trans (g45.1.trans (heapRead_prefix hh1)))
  have henvr := CutWalk.StartRun.env_eq hsr
  have hnone : ∀ i ∈ env.val, i = ssa_sym.sym.NONE := resize_none henvr
  refine .inl ⟨cutBlock X ci.val, 0, arS0,
    { ps with epoch := st3.epoch, mem := mem, heap := heap, heap0 := heap0, room := room,
              moved := st3.moved, past := st3.past },
    BeamcProofs.CertCheck.PendFreeStart.retEnv (pw pi ar0 w0) (startP env rd lits bf br tr al') ar4 Es,
    _, .refl _, .inl ⟨hpc, hpx, ?_⟩, ?_, hmod, by simpa using hpcσ, ?_,
    BeamcProofs.CertCheck.PendFreeStart.retEnv_typed (pwT pi ar0 w0) htyped, hlit, hnames, ?_, ?_, ?_, ?_, hreach,
    hsafe, ?_⟩
  · rcases hfb : X.cert.cut.paths.val[pi.val].f_blocks.val with _ | ⟨b, rest⟩
    · exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
    · refine .inr ⟨arS0, _, wS0, _, 0#usize, .refl, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      have hb := hsb hpc b (by rw [hfb]; rfl)
      simp [hb]
  · simp only
    rw [knp, hps0_eq]
    rfl
  · have e0 := henv { ps with epoch := st3.epoch, mem := mem, heap := heap, heap0 := heap0, room := room,
                              moved := st3.moved, past := st3.past }
      (by simp only; exact kenv) (by simp only; exact krd)
    have hq : ∀ i ∈ ps.env.val, i = ssa_sym.sym.NONE := by
      rw [kenv]
      exact hnone
    exact BeamcProofs.CertCheck.PendFreeStart.envDenote_ret rfl hpr hov4 hq
      (by rw [krd]; simp [alloc.vec.Vec.deref]) (envDenote_unbound e0 hq)
  · -- the link: a value node of the walk's start is a preamble node (`hvn`), whose meaning the
    -- contract gives on `ar3` (`hlink`), or a pending result
    refine ⟨BeamcProofs.CertCheck.PendFreeStart.valLink_ret rfl hpr hov4 pre
      (hpre4s.1.trans (g45.1.trans (heapRead_prefix hh1))) fun i t v hi hv => ?_, fun i x hx =>
        Nat.lt_of_lt_of_le (BeamcProofs.CertCheck.PendFreeStart.retVn_in rfl hpr hov4 hx)
          (hpre4s.1.trans (g45.1.trans (heapRead_prefix hh1))).length_le⟩
    rw [hval] at hv
    exact hlink i t v hi hv
  · intro i t v hd hv
    exfalso
    have hpre3 : ar3.nodes.val <+: arS0.nodes.val := pre
    have hpre4 : ar4.nodes.val <+: arS0.nodes.val := hpre4s.1.trans (g45.1.trans (heapRead_prefix hh1))
    by_cases hp : BeamcProofs.CertCheck.PendPin.Pend (startP env rd lits bf br tr al') i
    · rcases BeamcProofs.CertCheck.PendFreeStart.pend_leaf (ps := startP env rd lits bf br tr al') rfl hpr hov4 hp with ⟨k, h1, -⟩ | ⟨j, hj⟩
      · unfold BeamcProofs.CertCheck.PendFreeStart.retVn at hv
        rw [ite_eq_left hp, h1] at hv
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hv
        obtain ⟨x, hx, -, rfl⟩ := hv
        have hS : (absArena arS0)[i]? = some (.val k.val) := by
          simp only [absArena, List.getElem?_map,
            BeamcProofs.CertCheck.AddSound.prefix_getElem? hpre4 h1, Option.map_some,
            BeamcProofs.SsaSym.Ext.absNode]
        refine deadRaw_not_denote hd (v' := x) ?_
        rw [BeamcProofs.SsaSym.denote.eq_def, hS]
        show (BeamcProofs.CertCheck.PendFreeStart.retEnv (pw pi ar0 w0) (startP env rd lits bf br tr al') ar4 Es).val k.val = some x
        unfold BeamcProofs.CertCheck.PendFreeStart.retEnv
        simp only
        rw [ite_eq_left ⟨i, hp, k, h1, rfl⟩, hx]
      · unfold BeamcProofs.CertCheck.PendFreeStart.retVn at hv
        rw [ite_eq_left hp, hj] at hv
        cases hv
    · unfold BeamcProofs.CertCheck.PendFreeStart.retVn at hv
      rw [ite_eq_right hp] at hv
      split at hv
      · rename_i hsr0
        have hi : i < (absArena ar3).length := by simpa [absArena] using hsr0.1
        have preA : absArena ar3 <+: absArena arS0 := by unfold absArena; exact hpre3.map _
        refine deadRaw_not_denote hd (v' := v) ?_
        rw [BeamcProofs.SsaSym.denote_prefix _ preA i hi,
          BeamcProofs.CertCheck.PendFreeStart.retEnv_denote (ps := startP env rd lits bf br tr al') rfl hpr hov4 hsr0]
        rw [hval] at hv
        exact hlink i t v hsr0.1 hv
      · cases hv
  · exact (BeamcProofs.CertCheck.PendFreeStart.pendVal_ret
      (ps := { startP env rd lits bf br tr al' X.abi.stack_lo X.abi.stack_hi X.abi.lit_tuples with src_projs := sp }) rfl hpr hov4).of_push
      (hpre4s.1.trans (g45.1.trans (heapRead_prefix hh1))) (by rw [hps0_eq])
      (fun _ h => by rw [hps0_eq]; exact h)
  · -- nothing is decided, and no epoch is completed at the start: the path's literals are of its epoch or later
    refine ⟨fun d hd => ?_, ?_⟩
    · simp only at hd
      rw [kdec] at hd
      simp at hd
    intro stp1 lit1 pol1 ep1 hl hlt
    exfalso
    obtain ⟨-, -, -, -, ⟨A, hA, lA⟩, -, -, -⟩ := BeamcProofs.CertCheck.WalkRecord.run_rec R
      (BeamcProofs.CertCheck.WalkRecord.rtg_of_walkRun hw2) (.inr (fun k hk => by cases hk))
      (e0 := st.epoch.val) (.inr ⟨.inl rfl, congrArg UScalar.val hpre4s.2⟩)
      ⟨(fun x hx => by dsimp only at hx; rw [hps0.2.2.2.2.1] at hx; cases hx),
       (fun x hx => by dsimp only at hx; rw [hps0.2.2.2.2.2.1] at hx; cases hx),
       (by dsimp only; rw [hps0.2.2.2.2.2.2]; exact AliveRun.epoch_le hal)⟩
    have hm := BeamcProofs.CertCheck.WalkRecord.lit_ep_mem hl
    dsimp only at hm
    rw [hA, hps0.2.2.2.2.1, List.nil_append] at hm
    have := lA _ hm
    simp only at this hlt
    rw [hep2s] at hlt
    omega
  · intro hpc' hpx' hs' lits' y' q' hwalk hy'
    obtain ⟨w1', ar3', st0', stM', env', rd', ar4', br', bf', trs', sp', ar4s', st2s', ps0', al', smf0', n',
      hsr', hal', hpr', htrs', hsmust', hbf', hsp', hasp', hsmf0', hw'⟩ := hwalk
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := startRun_det hsr' hsr
    obtain rfl := AliveRun.det hal hal'
    rw [hpr] at hpr'
    simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
    obtain ⟨rfl, rfl⟩ := hpr'
    rw [htr] at htrs'; obtain rfl := Result.ok_injective htrs'
    rw [hsmust] at hsmust'; obtain rfl := Result.ok_injective hsmust'
    rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
    rw [hsp] at hsp'; obtain rfl := Result.ok_injective hsp'
    rw [hasp0] at hasp'
    simp only [Result.ok.injEq, Prod.mk.injEq] at hasp'
    obtain ⟨rfl, rfl, rfl⟩ := hasp'
    rw [hsmf0] at hsmf0'; obtain rfl := Result.ok_injective hsmf0'
    have hpre_ar4s_y' : ar4s.nodes.val <+: y'.1.nodes.val ∧ q'.1 = smf0 := by
      have halive_ge : ∀ {m : Nat} {z : BeamcProofs.RouteB.Checker.Walk.WState}
          {pz : certcheck_mach.path_check.P} {qz : SmfState},
          WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
            { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
            (ar4s, st2s, { step := 0#u32, choice := 0#u32 },
              certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
            psT (smf0, w1) m z pz qz →
          al'.val.length ≤ pz.alive.val.length := by
        intro m z pz qz hw
        induction hw with
        | refl => simp [hps0_eq, startP]
        | iter _ _ ih => exact ih
        | event _ ht _ ih =>
          cases BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R ht with
          | same _ _ _ hps => subst hps; exact ih
          | lit _ _ _ _ _ _ _ _ _ _ ha => rw [ha]; exact ih
          | gc _ _ _ _ _ _ _ _ _ _ ha => rw [ha]; simp; omega
          | barrier _ _ _ _ _ _ _ _ _ _ _ ha => rw [ha]; simp; omega
      have hsame : ∀ {m : Nat} {z : BeamcProofs.RouteB.Checker.Walk.WState}
          {pz : certcheck_mach.path_check.P} {qz : SmfState},
          WalkRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
            { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }
            (ar4s, st2s, { step := 0#u32, choice := 0#u32 },
              certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true)
            psT (smf0, w1) m z pz qz →
          (z.2.2.2.2 = true ∨ ∀ k, z.2.2.2.1 = .Bad k → k = opt_verify.VALID) →
          pz.lit_at.val = [] → pz.bars.val = [] → pz.alive.val = al'.val →
          ar4s.nodes.val <+: z.1.nodes.val ∧ qz.1 = smf0 := by
        intro m z pz qz hw
        induction hw with
        | refl => intro _ _ _ _; exact ⟨List.prefix_refl _, rfl⟩
        | @iter m y z pz qz hw hi ih =>
          intro hy hlit hbar halive
          obtain ⟨hpre, hq⟩ := ih (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running hi)) hlit hbar halive
          rcases y with ⟨arY, stY, curY, evY, runY⟩
          have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
          simp only at hr; subst hr
          unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
          rcases hstp : X.segs.val[ci.val].steps.val[curY.step.val]? with _ | stp
          · obtain ⟨rfl, -⟩ := iter_nostep hi hstp
            exact ⟨hpre, hq⟩
          · have hg := BeamcProofs.CertCheck.Walk.iter_grows_v R X.segs.val[ci.val]
              (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) stp hi hstp
              (fun hf k hk => (hy.resolve_left (by simp [hf])) k hk)
              (fun roots kept room en arF stF hg => gcG.1 _ _ _ _ roots kept room en hg)
            exact ⟨hpre.trans hg.1, hq⟩
        | @event m arY stY curY evY pz qz ar2 st2 st3 pz1 cur2 qz2 hw ht hsmf ih =>
          intro _ hlit1 hbar1 halive1
          have hrz := BeamcProofs.CertCheck.WalkRecord.tgt_event_rec R ht
          have hnb_br : ∀ a cc t, evY ≠ .Branch a cc t := by
            intro a cc t heq; subst heq
            unfold certcheck_mach.path_check.tgt_event at ht
            simp only at ht
            peel_bind ht as l with hl
            peel_bind ht as v with hv
            have e := Result.ok_injective ht
            simp only [Prod.mk.injEq, true_and] at e
            obtain ⟨-, rfl, rfl, -⟩ := e
            have hlen : v.val = pz.lit_at.val ++ [(a, cc, t, stY.epoch)] :=
              BeamcProofs.CertCheck.WalkRecord.push_val hv
            rw [hlen] at hlit1; simp at hlit1
          have hmono : pz.lit_at.val = [] ∧ pz.bars.val = [] ∧ pz.alive.val = al'.val := by
            cases hrz with
            | same _ _ _ hps => subst hps; exact ⟨hlit1, hbar1, halive1⟩
            | lit _ _ _ _ _ _ hl _ _ _ _ => rw [hl] at hlit1; simp at hlit1
            | gc _ _ _ _ _ _ _ _ _ _ ha =>
              exfalso
              have hlen : pz1.alive.val.length = pz.alive.val.length + 1 := by rw [ha]; simp
              have hge := halive_ge hw
              have := congrArg List.length halive1
              omega
            | barrier _ _ _ _ _ _ _ _ hb _ _ _ => rw [hb] at hbar1; simp at hbar1
          have hnb_bar : ∀ a b c d, evY ≠ .Barrier a b c d := by
            intro a b c d heq
            cases hrz with
            | same _ hb' _ _ => exact hb' a b c d heq
            | lit _ _ _ _ hb' _ _ _ _ _ _ => exact hb' a b c d heq
            | gc => cases heq
            | barrier _ _ _ _ _ _ _ _ hb _ _ _ => rw [hb] at hbar1; simp at hbar1
          have hnb_ev : ∀ k, evY = .Bad k → k = opt_verify.VALID := by
            intro k hk; subst hk
            unfold certcheck_mach.path_check.tgt_event at ht
            simp only at ht; ok_inj ht; first | exact ht.1.1 | exact ht.1
          obtain ⟨hpre, hq⟩ := ih (.inr hnb_ev) hmono.1 hmono.2.1 hmono.2.2
          have hg := (tgt_event_grow (barGrows gcG) ht).1
          exact ⟨hpre.trans hg, (hsmf.nonbranch hnb_br hnb_bar).2.trans hq⟩
      have hpsT_nil : psT.lit_at.val = [] ∧ psT.bars.val = [] ∧ psT.alive.val = al'.val :=
        ⟨by simp [hps0_eq, startP], by simp [hps0_eq, startP], by simp [hps0_eq, startP]⟩
      exact hsame hw' (.inl hy') hpsT_nil.1 hpsT_nil.2.1 hpsT_nil.2.2
    obtain ⟨hpre_ar4s_y', hq_eq⟩ := hpre_ar4s_y'
    rw [hq_eq]
    have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsmust
    have htm : stM.terms = st.terms := by
      unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]
    have htm_in4 : ∀ t ∈ stM.terms.val, t.val < ar4.nodes.val.length := fun t ht' => by
      obtain ⟨_, hnd, _⟩ := BeamcProofs.CertCheck.StartTerms.terms_startRun hsr fa3.2.2.1 t (by rwa [← htm])
      exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hnd).1 g.1.length_le
    have htts0 := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts hasp0 fa.2.2.1 htm_in4
      (fun _ hq => by simp [startP] at hq)
    have hterm4s : ∀ w ∈ st2s.terms.val, w.val < ar4s.nodes.val.length := htts0.1
    have ⟨_, _, hStartRead⟩ := smSound ci ar0 w0 w1 ar3 ar4 st stM env rd lits Es rfl hsr fa3.2.2.1 g.1 henv hsmust
    have hsmf0_orig := hsmf0
    refine SmfDenoteAt.mono_prefix hpre_ar4s_y' ⟨fun u w hw'' hwne => ?_, fun hdn => ?_⟩
    · obtain ⟨hmem, -⟩ := BeamcProofs.CertCheck.SmfAt.smf_cur_init_spec hsmf0_orig u w hw'' hwne
      exact hterm4s w hmem
    · unfold certcheck_mach.path_check.smf_cur_init at hsmf0
      rw [BeamcProofs.Ssa.bind_eq_ok] at hsmf0; obtain ⟨env0, -, hsmf0⟩ := hsmf0
      rw [BeamcProofs.Ssa.bind_eq_ok] at hsmf0; obtain ⟨env1, -, hsmf0⟩ := hsmf0
      rw [BeamcProofs.Ssa.bind_eq_ok] at hsmf0; obtain ⟨bEmpty, hbEmpty, hsmf0⟩ := hsmf0
      cases bEmpty
      · simp only [Bool.false_eq_true, ite_false] at hsmf0
        rw [BeamcProofs.Ssa.bind_eq_ok] at hsmf0; obtain ⟨blk0, hblk0, hsmf0⟩ := hsmf0
        rw [BeamcProofs.Ssa.bind_eq_ok] at hsmf0; obtain ⟨blkU, hblkU, hsmf0⟩ := hsmf0
        split at hsmf0
        · have hr := Result.ok_injective hsmf0; subst hr; cases hdn
        · split at hsmf0
          · have hr := Result.ok_injective hsmf0; subst hr; cases hdn
          · rename_i hne hlt_start
            rw [BeamcProofs.Ssa.bind_eq_ok] at hsmf0; obtain ⟨i5, -, hsmf0⟩ := hsmf0
            have hr := Result.ok_injective hsmf0; subst hr
            simp only [bne_iff_ne, ne_eq, not_not] at hne
            have hblkU_val : blkU.val = blk0.val := by
              have h := Result.ok_injective hblkU
              subst h; simp
            have hlt_blk : blk0.val < X.f.blocks.val.length := by
              have hbv : (startBlkOf X.cert ci).val = blk0.val := by
                rw [← hne, hblkU_val]
              exact hbv ▸ (by simpa [alloc.vec.Vec.len, not_le] using hlt_start)
            have h0get : X.cert.cut.paths.val[pi.val].f_blocks.val[0]? = some blk0 := by
              obtain ⟨hi, heq⟩ := BeamcProofs.Ssa.vidx_ok X.cert.cut.paths.val[pi.val].f_blocks 0#usize blk0 hblk0
              rw [heq]; exact List.getElem?_eq_getElem hi
            have hcb : blk0.val = cutBlock X ci.val := srcStartBlock pi ci ar0 w0 hpc rfl hacc blk0 h0get
            refine ⟨blk0, X.f.blocks.val[blk0.val], σs, h0get, List.getElem?_eq_getElem hlt_blk,
              hmod, by rw [hpcσ, hcb]; rfl, hsafe, ?_⟩
            intro u w hw'' hwne
            obtain ⟨hmem, ov, hov, hovu⟩ := BeamcProofs.CertCheck.SmfAt.smf_cur_init_spec hsmf0_orig u.val w hw'' hwne
            refine ⟨hterm4s w hmem, fun hnr => ?_⟩
            have hov_eq : ov = u := UScalar.eq_of_val_eq hovu
            subst hov_eq
            have hmemM : w ∈ stM.terms.val := by
              rcases htts0.2.1 w hmem with h1 | ⟨p, hp, hpt⟩
              · exact h1
              · exfalso
                obtain ⟨_, _, _, _, a, ha⟩ := (htts0.2.2.2.2.2 p hp).resolve_left (by simp [startP])
                rw [hpt, hov] at ha; cases ha
            have hov4 : ar4.nodes.val[w.val]? = some (.Val ov) := by
              obtain ⟨_, hnd, _⟩ := BeamcProofs.CertCheck.StartTerms.terms_startRun hsr fa3.2.2.1 w (by rwa [← htm])
              have hlt4 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hnd).1 g.1.length_le
              have heq := BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s (List.getElem?_eq_getElem hlt4)
              rw [heq] at hov
              rw [List.getElem?_eq_getElem hlt4]
              exact hov
            have ⟨henv_ov, hrd_ov⟩ := hStartRead w ov (by rwa [← htm]) hov4
            obtain ⟨ov', hu3, -⟩ := BeamcProofs.CertCheck.StartTerms.terms_startRun hsr fa3.2.2.1 w (by rwa [← htm])
            have hsr_w : BeamcProofs.CertCheck.PendFreeStart.StartRead (alloc.vec.Vec.deref rd) ar3 w.val := by
              have hrl := scov w.val (.inl (.inr (.inr (.inr (.inr ⟨w, by rwa [← htm], rfl⟩)))))
              exact (hrl ar3 ⟨List.prefix_refl _, fun h => h⟩ hco.2.2.2.2.1.noOvf hco.2.2.2.2.1.small
                fa3.1) w.val .refl
                (by rw [BeamcProofs.CertCheck.Rebuild.w_plain hu3 (by simp [decodeLeaf])]; rfl)
            have hlt3 : w.val < (absArena ar3).length := by
              simp [absArena, (List.getElem?_eq_some_iff.mp hu3).1]
            have hpreA : absArena ar3 <+: absArena ar4s := by unfold absArena; exact (g.1.trans p4s).map _
            have hnode3 : ar3.nodes.val[w.val]? = some (.Val ov) := by
              have := BeamcProofs.CertCheck.AddSound.prefix_getElem? g.1 hu3
              rw [this] at hov4; cases hov4; exact hu3
            rw [BeamcProofs.SsaSym.denote_prefix _ hpreA w.val hlt3,
              BeamcProofs.CertCheck.PendFreeStart.retEnv_denote (ps := startP env rd lits bf br tr al') rfl hpr fa4.2.2.1 hsr_w]
            rw [BeamcProofs.SsaSym.denote.eq_def]
            simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hnode3, Option.map_some,
              BeamcProofs.SsaSym.Ext.absNode]
            exact ((henv (startP env rd lits bf br tr al') rfl rfl).2.1 ov
              (by
                simp only [BeamcProofs.SsaSym.Ext.envOf, startP, List.getElem?_map, henv_ov, Option.map_some]
                simp [BeamcProofs.SsaSym.NONE, ssa_sym.sym.NONE, core.num.U32.MAX, Std.U32.rMax])
              (by simpa [startP] using hrd_ov)).1 hnr
      · simp only [ite_true] at hsmf0
        have hr := Result.ok_injective hsmf0; subst hr; cases hdn

/-- **`Inv` at index 0** (`StartOb`). -/
theorem inv0 {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat} {π : Nat → Nat}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hC : CutContract X entryCsr pin c σs σt) (R : Reads) (gcG : GcGrows)
    (srcStartBlock : ∀ (pi ci : Std.Usize) ar0 w0 (hpc : pi.val < X.cert.cut.paths.val.length),
      ci.val = c → Accepted X pi ci ar0 w0 → ∀ b,
      X.cert.cut.paths.val[pi.val].f_blocks.val[0]? = some b → b.val = cutBlock X c)
    -- the start's epoch (START-SIDE)
    (sd : StartSide X c pin cm ma σt)
    -- the start's `CohAtW` from the contract's `CohAtE` (`StartInv.startLift_of`)
    (lift : StartLiftOb X entryCsr pin c cm ma pw σt)
    -- the machine position at the cut (`TgtPc` at index 0; SEGPROD, P4)
    (tpc : ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
      TgtAt X pi ci ar0 w0 0 y psT lits → TgtPc X W pin ci σt y)
    -- the start's state and literals name only values the start contract names (START-NODES)
    (sr : BeamcProofs.CertCheck.PendFreeStart.StartReads X c)
    -- the returned values of the run are of their SSA values' types
    (pwT : ∀ pi ar0 w0, BeamcProofs.CertCheck.PendFreeStart.RetsTyped X.f (pw pi ar0 w0))
    (asp0 : SrcProjsStartOb X entryCsr pin c cm ma σs σt)
    -- soundness of `src_must_facts` for the start contract's SSA value environment (`Es.val`)
    (smSound : ∀ ci ar0 w0 w1 ar3 ar4 st stM env rd lits (Es : Env),
      ci.val = c →
      StartRun X.f X.cert X.abi X.bifs c ar0 w0 w1 ar3 st env rd lits →
      ar3.overflow = false →
      ar3.nodes.val <+: ar4.nodes.val →
      (∀ ps : certcheck_mach.path_check.P, ps.env = env → ps.readable = rd →
        BeamcProofs.SsaSym.Ext.EnvDenote (absArena ar3) Es X.f X.entry ps σs.frame.regs
          (cutBlock X c, 0)) →
      BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st = ok stM →
      BeamcProofs.CertCheck.SrcMustFacts.TagsSound ar4 st (fun ov => Es.val ov.val) stM.tags.val ∧
      BeamcProofs.CertCheck.SrcMustFacts.SizesSound ar4 st (fun ov => Es.val ov.val) stM.sizes.val ∧
      (∀ (w ov : Std.U32), w ∈ st.terms.val → ar4.nodes.val[w.val]? = some (.Val ov) →
        env.val[ov.val]? = some ssa_sym.sym.NONE ∧ rd.val[ov.val]? = some true)) :
    Inv X entryCsr pin cm ma pw W c π 0 σs σt := by
  intro pi ci ar0 w0 tr hci hacc _ _ _ y psT lits ht fa huq _
  obtain ⟨Zn, vn, npin, h1, h2, h3, h4, h5, h6, h7⟩ :=
    inv0_body hC R gcG srcStartBlock sd lift tpc sr pwT asp0 smSound
      pi ci ar0 w0 hci hacc y psT lits ht fa huq
  refine ⟨⟨Zn, vn, npin, h1, h2, h3, h4, h5, .inl h6, h7⟩, ?_⟩
  intro hpc hpx hs lits' q hwalk
  obtain ⟨w1, ar3, st0, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0,
    hsr, hal, hpr, htrs, hsmust, hbf, hsp, hasp, hsmf0, hw⟩ := hwalk
  obtain ⟨rfl, rfl, rfl⟩ := WalkRun.zero hw rfl
  have g := paired_results_grow hpr
  obtain ⟨p4s, o4s, -, ⟨ws0, hps0_eq⟩⟩ := apply_src_projs_fields hasp
  have fa4 : Facts ar4 := facts_back' (a := (ar4, st0)) (b := (ar4s, st2s)) ⟨p4s, o4s⟩ fa
  have fa3 : Facts ar3 := facts_back' (a := (ar3, st0)) (b := (ar4, st0)) ⟨g.1, g.2⟩ fa4
  obtain ⟨-, hmod, hpcσ, -, -, -, hsafe, -, -, hstart⟩ := hC
  have hst := BeamcProofs.CertCheck.StartTerms.terms_tgtAt ht fa.2.2.1
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsmust
  have htm : stM.terms = st0.terms := by
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf; rw [hmf]
  have htm_in4 : ∀ t ∈ stM.terms.val, t.val < ar4.nodes.val.length := fun t ht' => by
    obtain ⟨_, hnd, _⟩ := BeamcProofs.CertCheck.StartTerms.terms_startRun hsr fa3.2.2.1 t (by rwa [← htm])
    exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hnd).1 g.1.length_le
  have htts := BeamcProofs.CertCheck.ApplySrcProjs.apply_src_projs_tts hasp fa.2.2.1 htm_in4
    (fun _ hq => by simp [startP] at hq)
  have hterm4s : ∀ w ∈ st2s.terms.val, w.val < ar4s.nodes.val.length := htts.1
  subst hci
  obtain ⟨Zn0, Es, -, -, -, -, -, henv, hety, hlit, hsn, -⟩ := hstart ar0 w0 w1 ar3 st0 env rd lits' hsr fa3
  have ⟨_, _, hStartRead⟩ := smSound ci ar0 w0 w1 ar3 ar4 st0 stM env rd lits' Es rfl hsr fa3.2.2.1 g.1 henv hsmust
  have hsmf0_orig := hsmf0
  refine ⟨Es, ⟨fun u w hw' hwne => ?_, fun hdn => ?_⟩, hlit, hety, hsn⟩
  · obtain ⟨hmem, -⟩ := BeamcProofs.CertCheck.SmfAt.smf_cur_init_spec hsmf0_orig u w hw' hwne
    exact hterm4s w hmem
  · unfold certcheck_mach.path_check.smf_cur_init at hsmf0
    rw [BeamcProofs.Ssa.bind_eq_ok] at hsmf0; obtain ⟨env0, -, hsmf0⟩ := hsmf0
    rw [BeamcProofs.Ssa.bind_eq_ok] at hsmf0; obtain ⟨env1, -, hsmf0⟩ := hsmf0
    rw [BeamcProofs.Ssa.bind_eq_ok] at hsmf0; obtain ⟨bEmpty, hbEmpty, hsmf0⟩ := hsmf0
    cases bEmpty
    · simp only [Bool.false_eq_true, ite_false] at hsmf0
      rw [BeamcProofs.Ssa.bind_eq_ok] at hsmf0; obtain ⟨blk0, hblk0, hsmf0⟩ := hsmf0
      rw [BeamcProofs.Ssa.bind_eq_ok] at hsmf0; obtain ⟨blkU, hblkU, hsmf0⟩ := hsmf0
      split at hsmf0
      · have hr := Result.ok_injective hsmf0; subst hr; cases hdn
      · split at hsmf0
        · have hr := Result.ok_injective hsmf0; subst hr; cases hdn
        · rename_i hne hlt_start
          rw [BeamcProofs.Ssa.bind_eq_ok] at hsmf0; obtain ⟨i5, -, hsmf0⟩ := hsmf0
          have hr := Result.ok_injective hsmf0; subst hr
          simp only [bne_iff_ne, ne_eq, not_not] at hne
          have hblkU_val : blkU.val = blk0.val := by
            have h := Result.ok_injective hblkU
            subst h; simp
          have hlt_blk : blk0.val < X.f.blocks.val.length := by
            have hbv : (startBlkOf X.cert ci).val = blk0.val := by
              rw [← hne, hblkU_val]
            exact hbv ▸ (by simpa [alloc.vec.Vec.len, not_le] using hlt_start)
          have h0get : X.cert.cut.paths.val[pi.val].f_blocks.val[0]? = some blk0 := by
            obtain ⟨hi, heq⟩ := BeamcProofs.Ssa.vidx_ok X.cert.cut.paths.val[pi.val].f_blocks 0#usize blk0 hblk0
            rw [heq]; exact List.getElem?_eq_getElem hi
          have hcb : blk0.val = cutBlock X ci.val := srcStartBlock pi ci ar0 w0 hpc rfl hacc blk0 h0get
          refine ⟨blk0, X.f.blocks.val[blk0.val], σs, h0get, List.getElem?_eq_getElem hlt_blk,
            hmod, by rw [hpcσ, hcb]; rfl, hsafe, ?_⟩
          intro u w hw' hwne
          obtain ⟨hmem, ov, hov, hovu⟩ := BeamcProofs.CertCheck.SmfAt.smf_cur_init_spec hsmf0_orig u.val w hw' hwne
          refine ⟨hterm4s w hmem, fun hnr => ?_⟩
          have hov_eq : ov = u := UScalar.eq_of_val_eq hovu
          subst hov_eq
          have hmemM : w ∈ stM.terms.val := by
            rcases htts.2.1 w hmem with h1 | ⟨p, hp, hpt⟩
            · exact h1
            · exfalso
              obtain ⟨_, _, _, _, a, ha⟩ := (htts.2.2.2.2.2 p hp).resolve_left (by simp [startP])
              rw [hpt, hov] at ha; cases ha
          have hov4 : ar4.nodes.val[w.val]? = some (.Val ov) := by
            obtain ⟨_, hnd, _⟩ := BeamcProofs.CertCheck.StartTerms.terms_startRun hsr fa3.2.2.1 w (by rwa [← htm])
            have hlt4 := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hnd).1 g.1.length_le
            have heq := BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s (List.getElem?_eq_getElem hlt4)
            rw [heq] at hov
            rw [List.getElem?_eq_getElem hlt4]
            exact hov
          rw [BeamcProofs.SsaSym.denote.eq_def]
          simp only [BeamcProofs.SsaSym.Ext.absArena, List.getElem?_map, hov, Option.map_some,
            BeamcProofs.SsaSym.Ext.absNode]
          have ⟨henv_ov, hrd_ov⟩ := hStartRead w ov (by rwa [← htm]) hov4
          exact ((henv (startP env rd lits' bf br trs al X.abi.stack_lo X.abi.stack_hi) rfl rfl).2.1 ov
            (by
              simp only [BeamcProofs.SsaSym.Ext.envOf, startP, List.getElem?_map, henv_ov, Option.map_some]
              simp [BeamcProofs.SsaSym.NONE, ssa_sym.sym.NONE, core.num.U32.MAX, Std.U32.rMax])
            (by simpa [startP] using hrd_ov)).1 hnr
    · simp only [ite_true] at hsmf0
      have hr := Result.ok_injective hsmf0; subst hr; cases hdn

end BeamcProofs.CertCheck.CutWalk
