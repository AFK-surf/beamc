import BeamcProofs.CertCheck.ArithStep
import BeamcProofs.CertCheck.BarrierStop
import BeamcProofs.CertCheck.CallReturned

/-!
# The pair at an arithmetic call (ARITH-CALL-RUN; LV)

Where the target walk of an accepted path stops at `B_ADD` or `B_SUB`, the path pairs the call with an `Add` / `Sub` row
of the source, which the source reaches by a silent run (`BifVals.pair_at`); the two argument words represent the values
it reads there. `arith_start` is that for one start of the path's source walk: the row raises where the operation does,
and where it gives a value the source lands past the row, and the path's source half holds there, for a machine paired
with any state a silent run before it (`Lag`).

Another path can pair the same call with another row, so nothing here says where the source stops. The consumer is
`ArithMove`, which takes the state all of them have in common (`ArithStep.next_common`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.ArithPair

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.ArithStep
open BeamcProofs.CertCheck.BarrierRow (IsArith)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd)
open BeamcProofs.CertCheck.BifVals (argsRepr_of_words pair_at)
open BeamcProofs.CertCheck.CallVals (pair_barrier_op)
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.PendPin (Pend PendFree)
open BeamcProofs.CertCheck.RetWord (pwOf pwVal_at)
open BeamcProofs.CertCheck.SegprodTrace hiding Grows
open BeamcProofs.CertCheck.TailVals
open BeamcProofs.CertCheck.SubstState (Below)
open BeamcProofs.CertCheck.Walk (Facts InArena ValUniq)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Checker.CutUnwindEntry (NoHandlers)
open BeamcProofs.RouteB.Checker.MachInv (wArena FlagState RegHolds)
open BeamcProofs.Sim (HeapView LaneRepr FullRepr)
open BeamcProofs.Sim.MachEv (ArgsRepr heapView)
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.SsaSym (AllTy Env EnvTyped)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (ResVia Quiet ProcKeep absArena EnvDenote DefDominates ext_prefix safeFrom_now symOperands)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (operand slot blockPc)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)
open BeamcProofs.Spec FullMachine FullSsa

/-- **The source half of a path** (`SrcPart`'s first disjunct) from one start of its source walk, the machine paired
with `σ0`. -/
def LandAt {World : Type} (X : CutCtx World) (c : Nat) (pi : Usize) (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (psS0 : certcheck_mach.path_check.P) (wS0 : U64) (ps' : certcheck_mach.path_check.P)
    (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)) (pw : BeamcProofs.CertCheck.PendPin.Rets) (ep : Nat)
    (σ0 : State World) : Prop :=
  ∃ b k arS psS, ∃ (Es : Env) (σp : State World),
    Lag X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS σ0 σp ∧
    SrcSync X pi (cutBlock X c) arS0 psS0 wS0 b k arS psS ∧
    psS.next_pair.val = ps'.bars.val.length ∧
    σp.currentModule = X.m ∧ σp.frame.point.pc = blockPc X.f X.base b + k ∧
    EnvDenote (absArena arS) Es X.f X.entry psS σp.frame.regs (b, k) ∧
    EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
    (ValLinkV arS arS vn Es ∧ VnIn arS vn) ∧
    DeadIsMapGet arS psS ps' vn Es ∧
    BeamcProofs.CertCheck.PendPin.PendVal pw arS ps' vn Es ∧
    BeamcProofs.RouteB.Cut.Word.EpsOk X.linked X.f Es arS psS ep ∧
    BeamcProofs.Opt.Extracted.Sroa.PReach X.f (b, k) ∧
    BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σp

/-- **What one start of a path gives at an arithmetic call** `o` on the values `va`, `vb`: the source's silent run to
the row `σ1` the path pairs with it, and the row's step; `σs` holds no exception, `σ1` being at no landing. `pw`: the
run's prophecy; when it is the one read off the target's run (`RR`, `H`), a machine that came back with a word for
the value has the path's source half past the row. -/
def Starts {World : Type} (X : CutCtx World) (c : Nat) (pi ci : Usize) (ar0 : BeamcCore.Opt.ssa_sym.sym.Arena) (w0 : U64)
    (i : Nat) (step : U32) (psT ps' : certcheck_mach.path_check.P) (st2 : certcheck_mach.MState) (σs : State World) (o : I64Op)
    (va vb : FullVal) (npin : Nat → Option (BitVec 64)) (vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal))
    (pw : BeamcProofs.CertCheck.PendPin.Rets) (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena)
    (psS0 : certcheck_mach.path_check.P) (wS0 : U64) : Prop :=
  ∃ (σ1 : State World) (tr1 : BeamcProofs.Spec.Trace),
    ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧ eraseInternalEvents tr1 = [] ∧ ProcKeep σs σ1 ∧
    Quiet X.f X.base X.m σ1 ∧ ¬ LeftAt X c pi ci ar0 w0 (psT.bars.val.length + 1) ∧
    (BeamcProofs.CertCheck.CaughtPos.CaughtPos X.code σs → σs.frame.caught = none) ∧
    (∀ e, arithRes o va vb = .error e → σ1.frame.handlers = [] →
      BeamcProofs.RouteB.Checker.RaiseFrom.RaisesFrom X.runtime X.code σ1 [] e σ1) ∧
    (∀ v, arithRes o va vb = .ok v → ∃ σ',
      BeamcProofs.Top.resumeStep (FullSsa.step X.runtime X.code) σ1 = .next [] σ' ∧ ProcKeep σ1 σ' ∧
      ∀ (RR : BeamcCore.Opt.ssa_sym.sym.Arena → U64 → Nat → Reads) (H : Nat → HeapView),
        pw = pwOf X RR H ci pi ar0 w0 → ∀ ret, LaneRepr (H (i + 1)) .Term ret v →
        -- a register holds each result of the barrier, and any that does holds the returned word
        (∀ bar, ps'.bars.val[psT.bars.val.length]? = some bar → ∀ r ∈ bar.results.val, (∃ q, RegHolds st2 q r.val) ∧
          ∀ q, RegHolds st2 q r.val → (RR ar0 w0 (i + 1)).reg q = ret) →
        ∀ σ0, SilTo X σ0 σ' →
          LandAt X c pi arS0 psS0 wS0 ps' (excVn psT ps' npin vn) pw st2.epoch.val σ0 ∧
          ∀ (hpx : pi.val < X.cert.paths.val.length) (ss : U32) (b0 k0 k_cont : Usize)
            (sb0 : BeamcCore.Opt.ssa.SsaBlock) (si0 : BeamcCore.Opt.ssa.SsaInstr)
            (ok_k : U32 × alloc.vec.Vec U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId),
            (step, ss) ∈ X.cert.paths.val[pi.val].pairs.val →
            certcheck_mach.path_check.src_row_at X.f X.cert.cut.paths.val[pi.val] ss =
              ok (some (b0, k0, false)) →
            k_cont.val = k0.val + 1 →
            ∃ arS psS, ∃ (Es : Env) (σp : State World),
              SrcRows X pi (cutBlock X c) arS0 psS0 wS0 b0.val k_cont.val arS psS ∧
              psS.next_pair.val = ps'.bars.val.length ∧
              σp.currentModule = X.m ∧ σp.frame.point.pc = blockPc X.f X.base b0.val + k_cont.val ∧
              EnvDenote (absArena arS) Es X.f X.entry psS σp.frame.regs (b0.val, k_cont.val) ∧
              EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
              (ValLinkV arS arS (excVn psT ps' npin vn) Es ∧ VnIn arS (excVn psT ps' npin vn)) ∧
              DeadIsMapGet arS psS ps' (excVn psT ps' npin vn) Es ∧
              BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σp)

variable {World : Type} {X : CutCtx World} {c : Nat} {pi ci : Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : U64}
  {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT ps' : certcheck_mach.path_check.P}
  {lits : certcheck_word.Lits} {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
  {cur cur2 : certcheck_mach.Cursor} {step op : U32} {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32}

set_option maxHeartbeats 2000000 in
/-- **One start of an accepted path at an arithmetic call.** `rep`: the values the two argument words represent; the
source's operands at the path's row are those (`argsRepr_functional`). -/
theorem arith_start (R : Reads) (gcG : GcGrows) (hA : Accepted X pi ci ar0 w0)
    (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : SegFwd X.segs.val[ci.val]) {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr)
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (ia : IsAnyArith op)
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings} {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    {pw : BeamcProofs.CertCheck.PendPin.Rets}
    -- the walk's valuation, the machine read as it is
    {Zn : BeamcProofs.CertCheck.Region.Zones} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)}
    {npin : Nat → Option (BitVec 64)} {rv : Std.U32 → FullVal → Prop}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState σt.m)
      (heapView X.arch X.prog σt) cm ma vn npin psT.lits (y.1, y.2.1))
    (zin : BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn)
    (mvi : MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin (heapView X.arch X.prog σt) ma)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (src : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv)
    (fa : Facts ar) (fa2 : Facts ar2) (uq : ValUniq ar2) (ba : Below (ar, st)) (pfB : PendFree psT psT.lits (ar, st))
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar)) (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      σt.proc.ctxAddrs a = false)
    {xs : Slice U32}
    (hres : certcheck_mach.resolve_all y.1 y.2.1 xs = ok (args, ar, st))
    (nn : ∀ j (hj : j < args.val.length), args.val[j] ≠ ssa_sym.sym.NONE) {argWord : Nat → BitVec 64}
    (words : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState},
      BeamcProofs.CertCheck.Coh.Coh Zn (Reads.ofState σt.m) ar st E ρ φ → E.ctx = pin.ctx → E.spEntry = pin.sp →
        ∀ j (hj : j < args.val.length), ρ args.val[j].val = argWord j)
    {va vb : FullVal} (rep : ArgsRepr (heapView X.arch X.prog σt) ((List.range 2).map argWord) [va, vb])
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) :
    Starts X c pi ci ar0 w0 i step psT ps' st2 σs (arithOp op) va vb npin vn pw arS0 psS0 wS0 := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨-, -, ⟨p1, p2⟩, hnb0, ⟨res, hbar⟩, hrec⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  have hlt := (List.getElem?_eq_some_iff.mp hbar).1
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, Es, h1, h2, h5, hn, st1, er1, pk, at1, ⟨envT, hlit, hnames⟩,
    ⟨link, vin⟩, hnd, pend, fin⟩ :=
    pair_at R gcG hA ht hpc hsg hi hte coh zin mvi al src fa nnv lk lf stat hreg al8 hnc hres nn words hs
  have S := stat Es envT hlit hnames
  have ns := safeFrom_now at1.safe
  -- the record at the row
  obtain ⟨-, p3, logZ, curZ⟩ := src_sync_facts hA hs
    (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 h2) hnb0 (by omega)
  have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
  -- the key of the pair is the barrier's
  have hopOf : ∀ {a2 a3 : BeamcCore.Opt.ssa_sym.sym.Arena} {q : certcheck_mach.path_check.P} {w1 w2 : U64}
      {rr : alloc.vec.Vec U32} {key : Std.U32 × alloc.vec.Vec Std.U64 × alloc.vec.Vec BeamcCore.Opt.ssa.ValId},
      certcheck_mach.path_check.pair_barrier a2 X.f X.cert.paths.val[pi.val] z.2.1 key w1 = ok (some rr, a3, q, w2) →
      op = key.1 := by
    intro a2 a3 q w1 w2 rr key hpb
    obtain ⟨bar, hb1, hbop, -⟩ := pair_barrier_op hpb
    rw [hbz] at hb1
    cases hb1
    exact hbop
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, arm, ts, a', q', w', hleft, hst, -⟩ | hrais
  rotate_left
  · -- a tail call's barrier is no arithmetic one
    exfalso
    have hsb : X.f.blocks.val[bu.val]? = some sb := by rw [h2.hbu]; exact h2.hsb
    rcases id hleft with ⟨m, fn, bargs, hterm⟩ | ⟨m, fn, bargs, hterm⟩ | ⟨fn, bargs, hterm⟩
    · obtain ⟨_, _, _, _, hpb, -⟩ := BeamcProofs.SsaSym.Ext.src_term_bif hst hsb hterm
      have e := hopOf hpb
      rw [e] at ia
      exact key_notAnyArith.2.1 ia
    · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_apply hst (fun _ h => by cases h) hsb hterm
      have e := hopOf hpb
      rw [e] at ia
      exact key_notAnyArith.2.2.2.2.2.2.2 ia
    · obtain ⟨-, _, _, _, _, _, _, _, -, -, -, hpb, -⟩ :=
        BeamcProofs.SsaSym.Ext.src_term_fun hst (fun _ h => by cases h) hsb hterm
      have e := hopOf hpb
      rw [e] at ia
      exact absurd ia (by
        unfold IsAnyArith IsArith BeamcCore.CertCheck.certcheck_mach.path_check.B_TAIL_FUN
          BeamcCore.CertCheck.mach_verify.segprod.B_ADD BeamcCore.CertCheck.mach_verify.segprod.B_SUB
          BeamcCore.CertCheck.mach_verify.segprod.B_MUL
        simp only
        decide)
  · -- nor a raised builtin's
    exfalso
    rcases raised_callBif hA hs (hpc := hpc) (hpx := hpx) h1 h2 hrais with
      ⟨d0, m0, fn0, xs0, t0, hins0⟩ | ⟨ds0, pa0, t0, hins0⟩
    · obtain ⟨_, _, _, _, _, ins, _, _, _, _, _, -, -, hins, -, -, -, -, -, -, -, tk, -⟩ := raisedAt_exc h2 hrais
      obtain rfl := Option.some.inj (hins0.symm.trans hins)
      obtain ⟨-, -, key, _, _, _, _, _, hkey, hpb, -⟩ | ⟨-, -, key, _, _, _, _, hkey, hpb, -⟩ := tk
      · have e := hopOf hpb; rw [e] at ia
        obtain ⟨_, _, _, _, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := key_arithRow_any hkey ia <;> cases h
      · have e := hopOf hpb; rw [e] at ia
        obtain ⟨_, _, _, _, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := key_arithRow_any hkey ia <;> cases h
    · obtain ⟨_, _, _, _, _, ins, _, _, _, _, _, -, -, hins, -, -, -, -, -, -, -, tk, -⟩ := raisedAt_exc h2 hrais
      obtain rfl := Option.some.inj (hins0.symm.trans hins)
      obtain ⟨-, -, key, _, _, _, _, _, hkey, hpb, -⟩ | ⟨-, -, key, _, _, _, _, hkey, hpb, -⟩ := tk
      · have e := hopOf hpb; rw [e] at ia
        obtain ⟨_, _, _, _, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := key_arithRow_any hkey ia <;> cases h
      · have e := hopOf hpb; rw [e] at ia
        obtain ⟨_, _, _, _, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := key_arithRow_any hkey ia <;> cases h
  -- an SSA row
  have r' : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z' :=
    ⟨h2.going, h2.blk, h2.hbu, h2.hsb, h2.harm, h2.rows.tail hstep, hl⟩
  have fF := endFacts_sync hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := cutBlock X c) h1 r')
  have nl : ¬ LeftAt X c pi ci ar0 w0 (psT.bars.val.length + 1) := by
    intro L
    have := left_ahead hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := 0) h1 r') L
    omega
  have after := fun (σ' σ0 : State World) sil0 => srcPart_barrier_row (c := c) R gcG hA ht hpc hsg sf ct hi hte fa2.2.2.1
    (pw := pw) (npin := npin) hs S hnames (hpx := hpx) (σ' := σ') (σ0 := σ0) sil0 h1 h2 hstep hl
    hq hn at1 link vin hnd pend
  have hleft := h2.left
  have hsb := h2.hsb
  have hbu := h2.hbu
  obtain ⟨arz, psz, wz, k, left⟩ := z
  simp only at hleft
  subst hleft
  obtain ⟨-, -, takes, r, a, ps1, w1, left1, st1', k1, -, hrow, hl1, -, hk1, rfl⟩ := blk_cont hstep
  simp only at hl
  subst hl
  obtain rfl := row_left_none hl1
  cases takes with
  | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
  | false =>
  simp only at hq fF at1 fin after hopOf
  obtain ⟨blk, ins, uses, argsv, a1, hbk, hins, huses, hsy, -, -, -, s3, a2, hsym, nov2, hresB⟩ :=
    BeamcProofs.SsaSym.Ext.src_row_barrier hrow (fun e => by rw [e] at hq; omega)
  rcases hresB with ⟨hkind, key, psp, a3p, rr, w1p, psq, a3, hkey, hpb, -, hlen, hexc, hbind⟩ |
    ⟨-, key, _, _, _, _, handler, _, hpb, -, -, hisbo, -⟩
  swap
  · exfalso
    have hop := hopOf hpb
    have ia' : IsAnyArith key.1 := hop ▸ ia
    rcases ia' with (hadd | hsub) | hmul
    · rw [hadd] at hisbo
      unfold certcheck_mach.path_check.is_prim_branch_only certcheck_mach.path_check.B_PRIM
        mach_verify.segprod.B_ADD at hisbo
      simp at hisbo
    · rw [hsub] at hisbo
      unfold certcheck_mach.path_check.is_prim_branch_only certcheck_mach.path_check.B_PRIM
        mach_verify.segprod.B_SUB at hisbo
      simp at hisbo
    · rw [hmul] at hisbo
      unfold certcheck_mach.path_check.is_prim_branch_only certcheck_mach.path_check.B_PRIM
        mach_verify.segprod.B_MUL at hisbo
      simp at hisbo
  rw [hbu, hsb] at hbk
  cases hbk
  have hop := hopOf hpb
  have ia' : IsAnyArith key.1 := hop ▸ ia
  -- the arenas
  have bd : (absArena a).length < BeamcProofs.SsaSym.NONE := by
    simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
    have := fF.2.1; omega
  have nova : a.overflow = false := fF.1.2.2.1
  obtain ⟨_, _, _, _, -, hk'⟩ := key_arithRow_any hkey ia'
  obtain rfl : a = a3 := hbind.arena
  have Fe : Fr a3p a := BeamcProofs.RouteB.Checker.SrcFrame.gt_exc_next hexc
  have Fc : Fr a2 a := (BeamcProofs.RouteB.Checker.SrcFrame.gt_pair_barrier _ hpb).trans Fe
  have bd2 : (absArena a2).length < BeamcProofs.SsaSym.NONE :=
    Nat.lt_of_le_of_lt (Fc.2 nova bd).length_le bd
  have Fz : Fr arz a2 := (BeamcProofs.RouteB.Checker.SrcFrame.gt_syms _ hsy).trans
    (BeamcProofs.RouteB.Checker.SrcFrame.gt_instr_sym _ hsym)
  -- the row
  obtain ⟨d, l, r, hie, hkv, t1, t2, t3⟩ := arith_ins_any hsym nov2 bd2 hkind hkey ia'
  rw [← hop] at hie
  subst hie
  have rows := S.rows b' (List.getElem?_eq_some_iff.mp hsb).1
  have dom := BeamcProofs.SsaSym.Ext.row_scoped S.pscope at1.reach hsb hins huses
  have syo : symOperands (arithIns (arithOp op) d l r) = [l, r] := by cases arithOp op <;> rfl
  have code := step_arithRow rows hsb at1.md at1.pc hins t1
  obtain ⟨vs, reads⟩ := arith_reads code ns
  have ty : AllTy X.f key.2.2.val .Term := by
    intro u hu
    rw [hkv] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact t2
    · exact t3
  have reads2 : (key.2.2.val.map (operand X.entry)).mapM (Operand.read σ1.frame.regs) = some vs := by
    rw [hkv]; exact reads
  have args2 := argsRepr_of_words (by have := (SameArgs.reads_at reads2).1; omega)
    (fun u hu => S.raw.row sb (List.mem_of_getElem? hsb) _ (List.mem_of_getElem? hins)
      (fun _ _ _ h => by cases ho : arithOp op <;> rw [ho] at h <;> cases h) u (by rw [syo, ← hkv]; exact hu))
    (fin hpb Fe fF Fz (fun u hu => dom u (by rw [syo, ← hkv]; exact hu)) ty reads2)
  rw [hkv] at args2
  obtain rfl : vs = [va, vb] := BeamcProofs.CertCheck.WorldAhead.argsRepr_functional args2 rep
  obtain ⟨good, bad⟩ := step_arith code reads
  have quiet : Quiet X.f X.base X.m σ1 :=
    ⟨at1.md, b', sb, hsb, .inl ⟨k.val, _, hins, at1.pc, .inr (by
      rcases hk' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> rfl),
      fun ⟨_, _, _, _, h, _⟩ => by cases ho : arithOp op <;> rw [ho] at h <;> cases h⟩⟩
  refine ⟨σ1, tr1, st1, er1, pk, quiet, nl,
    arithRow_free S.rows (arithRow_at rows hsb at1.md at1.pc hins t1) st1 pk, bad, fun v hv => ?_⟩
  obtain ⟨σ', next, land, pk', at'⟩ := arith_lands (l := l) (r := r) (op := arithOp op) at1.safe (good v hv)
  refine ⟨σ', next, pk', fun RR H pwE ret hret held σ0 sil0 => ?_⟩
  obtain ⟨b, k_res, arS, psS, Es', σp, h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', h13', h14', h15', eb, ek, hrows⟩ :=
    after σ' σ0 sil0 fun ins' key' hins' _ _ => by
      obtain rfl := Option.some.inj (hins.symm.trans hins')
      refine .inl ⟨land, fun d' r' hd hbar' hp hnp hv' => ?_⟩
      rw [arithIns_dests] at hd
      obtain rfl : d = d' := by simpa using hd
      obtain ⟨bar, hbar', hr⟩ := hbar'
      have mem : r' ∈ bar.results.val := by rw [hr]; exact List.mem_singleton_self _
      rw [pwE]
      exact pwVal_at hpc hsg ht hi hte fa2 uq ba pfB hp hnp hv' (held bar hbar' r' mem).1 fun q hq =>
        ⟨.Term, v, t1, at', by rw [(held bar hbar' r' mem).2 q hq]; exact hret⟩
  refine ⟨⟨b, k_res, arS, psS, Es', σp, h1', h2', h3', h4', h5', h6', h7', h8', h9', h10', h11', h12', h13', h14', h15'⟩, ?_⟩
  intro hpx' ss b0 k0 k_cont sb0 si0 ok_k hpair hrow_s hkval
  have hpwS : psS0.bars.val.Pairwise (fun a b => a.step.val < b.step.val) := by
    have ht_cp := ht; unfold TgtAt at ht_cp
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _bc, _sa, hsr', hal', hpr', htr', hsm', hbf', hbc', _hsa', _hwS⟩ := ht_cp
    have hs_cp := hs
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, psET, _, _, _, _, _, _, _, _, _, _, _, _, _bcS, _saS, hsrS, halS, hprS, htrS, hsmS, hbcS, _hsaS, hbfS, hloopS, -, -, -, -, -, -, hpsS0_eq⟩ := hs_cp
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := BeamcProofs.CertCheck.CutWalk.startRun_det hsrS hsr'
    obtain rfl := AliveRun.det hal' halS
    rw [hpr'] at hprS; simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hprS
    obtain ⟨rfl, rfl⟩ := hprS
    rw [htr'] at htrS; simp only [Result.ok.injEq] at htrS; subst htrS
    rw [hsm'] at hsmS; simp only [Result.ok.injEq] at hsmS; subst hsmS
    rw [hbf'] at hbfS; simp only [Result.ok.injEq] at hbfS; subst hbfS
    rw [hbc'] at hbcS; simp only [Result.ok.injEq] at hbcS; subst hbcS
    obtain ⟨nET, _, _, -, wET⟩ := BeamcProofs.CertCheck.CutWalk.path_loop1_walk hloopS
    obtain ⟨_, _, crun⟩ := ct
    have cr0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { step := 0#u32, choice := 0#u32 } tr := by
      unfold CurRun; simpa [BeamcProofs.Ssa.deref_val] using crun
    rw [show psS0.bars = psET.bars from congrArg (·.bars) hpsS0_eq]
    exact BeamcProofs.CertCheck.CutWalk.bars_pairwise_lt sf wET rfl cr0 rfl
  obtain ⟨barz, hbz_p, hpz, -⟩ := BeamcProofs.CertCheck.CallReturned.pair_barrier_pairs hpb
  have est : barz.step = step := by
    rw [hbz] at hbz_p
    have hbeq := Option.some.inj hbz_p
    exact congrArg (·.step) hbeq.symm
  rw [est, hn] at hpz
  obtain ⟨_, r2, -, -⟩ := rows_count h2.rows rfl (by intro e; rw [h2.left]; simp)
  have runs : fr ≠ ssa_sym.sym.NONE → k.val ≤ fr.val := fun hneF =>
    Nat.le_of_not_lt fun hlt => r2 h2.left fr.val (Nat.zero_le _) hlt ⟨hneF, rfl⟩
  have hpos : b' = b0.val ∧ k.val = k0.val :=
    BeamcProofs.CertCheck.CallReturned.rowAt_pos_of_step hA hs hpc hpx' hpair hrow_s h1 h2 hpz hpwS
      (List.getElem?_eq_some_iff.mp hins).1 runs
  have hb_eq : b = b0.val := eb.trans hpos.1
  have hk_eq : k_res = k_cont.val := by rw [ek, hpos.2, hkval]
  rw [hb_eq, hk_eq] at hrows h5' h6'
  exact ⟨arS, psS, Es', σp, hrows, h3', h4', h5', h6', h7', h8', h9', h10', h11', h15'⟩

end BeamcProofs.CertCheck.ArithPair
