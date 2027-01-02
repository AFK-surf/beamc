import BeamcProofs.CertCheck.CallReturned
import BeamcProofs.CertCheck.RaisedRow

/-!
# Where the source stops for a paired barrier (SRC-MOVE; LV)

`barrier_stop`: at a target barrier, `SrcPart` gives the source's silent run to the row (or the `TailCallBif`) the
barrier is paired with. It is what `CallReturned.srcPart_barrier_back` is given as `run` and `stop`; any one accepted
path gives it, and `sil_det` says every other path stops there too.

The barrier is a tail BIF's by the path (`LeftAt`) exactly when the source stops at a `LeftTerm` (`AtTail`), so
every path of one machine step agrees on which one it is.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts)
open BeamcProofs.CertCheck.PendPin (Rets)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym (Env EnvTyped valLane)
open BeamcProofs.SsaSym.Ext (absArena ResVia Quiet AtBarrier ProcKeep)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- The source is at a terminator that leaves by a paired barrier (`LeftTerm`). -/
def AtTail (X : CutCtx World) (σ : State World) : Prop :=
  ∃ (b : Nat) (sb : BeamcCore.Opt.ssa.SsaBlock), X.f.blocks.val[b]? = some sb ∧
    σ.frame.point.pc = BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b + sb.instrs.val.length ∧
    BeamcProofs.SsaSym.Ext.LeftTerm sb.term

/-- **The source runs silently to the barrier's row**, a tail BIF's exactly when the path says so, its world,
mailbox and process id kept. -/
theorem barrier_stop (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (na : ¬ BeamcProofs.CertCheck.BarrierRow.IsArith op)
    (nm : op ≠ mach_verify.segprod.B_MUL)
    (nf : ¬ IsFunArity op imm)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {pw : Rets} {σs : State World}
    {rv : Std.U32 → FullVal → Prop} (src : SrcPart X c σs pi ci ar0 w0 psT vn pw y.2.1.epoch.val rv)
    -- the target's valuation before the step
    {entryCsr : Nat → BitVec 64} {pin : EntryPin} {Vw : BeamcProofs.Sim.HeapView → Prop}
    {Zn : BeamcProofs.CertCheck.Region.Zones} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings}
    {npin : Nat → Option (BitVec 64)}
    (coh : BeamcProofs.CertCheck.Walk.CohAtP (CutEnv X entryCsr pin ma Vw y psT) Zn RT hv cm ma vn npin
      psT.lits (y.1, y.2.1)) (fa : Facts ar) (lk : X.LinkOk) (lf : X.LitFacts)
    (al : BeamcProofs.CertCheck.Walk.AliveIn y.1 psT y.2.1.epoch)
    (nnv : BeamcProofs.CertCheck.Extend.NoNewVal (wArena y.1) (wArena ar))
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es) :
    ∃ (σ1 : State World) (tr1 : BeamcProofs.Spec.Trace),
      ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr1 σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr1 = [] ∧ AtBarrier X.f X.base σ1 ∧ ProcKeep σs σ1 ∧
      (AtTail X σ1 ↔ LeftAt X c pi ci ar0 w0 (psT.bars.val.length + 1)) := by
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  have hep : st.epoch = y.2.1.epoch := by
    have ev := BeamcProofs.CertCheck.WalkRecord.iter_evEp R hi (.inr (fun k hk => by cases hk))
      (.inr ⟨.inl hy, rfl⟩)
    rcases ev with ⟨⟨-, k, hk⟩, -⟩ | ⟨-, h⟩
    · cases hk
    · exact UScalar.eq_of_val_eq h
  have pre : y.1.nodes.val <+: ar.nodes.val :=
    rtg_grow R gcG (b := ((ar, st, cur, certcheck_mach.Ev.Barrier step op imm args, false), psT))
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
  obtain ⟨_, _, arS0, psS0, wS0, _, _, _, _, hs, -⟩ := src_walk_of_accepted hA
  obtain ⟨-, -, -, hnb0, ⟨res, hbar⟩, -⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  rcases src arS0 psS0 wS0 hs with ⟨b, k, arS, psS, Es, σp, sil, sy, hnp, hmod, hpcσ, env, envT, hlit,
    hnames, ⟨link, vin⟩, hnd, pend, eps, reach, safe⟩ |
    ⟨-, -, -, -, -, -, psS, -, -, -, -, -, -, -, -, -, -, g5, g6, -, -, -, g10, -⟩
  swap
  · -- the source has left: it has no barrier pair to come
    exfalso
    have hlt := (List.getElem?_eq_some_iff.mp hbar).1
    have hbars : psS.bars = psS0.bars := congrArg (·.1) g10
    rw [hbars] at g6
    omega
  have S := stat Es envT hlit hnames
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma) (Vw := Vw) hep al pre
    hlit hnames
  obtain ⟨hpx, x', b', sb, bu, fr, z, σ1, tr1, h1, h2, h5, hn, st1, er1, at1, -, -, pk, -⟩ :=
    barrier_ready R gcG hA ht hy hpc hsg hi hte
      (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh fa side aliveLt nnv termL hs sy hnp
      hmod hpcσ env S link (fun i t v hd hv u => (hnd i t v hd hv).2 u) eps reach safe
      (typed_of_accepted hA _ _ _ hs _ _ _ _ sy)
      (fun _ h => litTuplesOk_of_facts lf hlit hnames.1 h)
  obtain ⟨tr1, st1, er1, pk⟩ := sil.1.andThen st1 er1 pk
  suffices h : AtBarrier X.f X.base σ1 ∧ (AtTail X σ1 ↔ LeftAt X c pi ci ar0 w0 (psT.bars.val.length + 1)) from
    ⟨σ1, tr1, st1, er1, h.1, pk, h.2⟩
  rcases h5 with ⟨z', hstep, hl, hq⟩ | ⟨hidx, -, -, -, -, -, hterm, -⟩ | hrais
  rotate_left 2
  · -- a builtin's row that raised: an instruction's row, and the walk goes on
    obtain ⟨ins, key, hins, hkey⟩ := raisedAt_row h2 hrais
    have hz := (List.getElem?_eq_some_iff.mp hins).1
    have nt : ¬ AtTail X σ1 := by
      rintro ⟨b2, sb2, hb2, pc2, -⟩
      obtain ⟨rfl, h⟩ := pos_uniq h2.hsb hb2 (Nat.le_of_lt hz) (Nat.le_refl _) (at1.pc.symm.trans pc2)
      omega
    have hna : BeamcProofs.SsaSym.Ext.addSub ins = false := by
      rcases raised_call_exc (hpc := hpc) (hpx := hpx) hA hs h1 h2 hrais with
        ⟨_, _, _, _, _, hcb⟩ | ⟨_, _, _, _, hcd, -⟩ | ⟨_, _, _, hcb⟩ <;>
      · obtain rfl := Option.some.inj (hins.symm.trans (by first | exact hcb | exact hcd))
        rfl
    have hnf : BeamcProofs.SsaSym.Ext.funArityPrim ins = false := by
      rcases raised_call_exc (hpc := hpc) (hpx := hpx) hA hs h1 h2 hrais with
        ⟨_, _, _, _, _, hcb⟩ | ⟨_, _, _, _, hcd, -⟩ | ⟨_, _, _, hcb⟩ <;>
      · obtain rfl := Option.some.inj (hins.symm.trans (by first | exact hcb | exact hcd))
        rfl
    refine ⟨at1.atRow h2.hsb hins hkey hna hnf, fun h => absurd h nt, fun L => ?_⟩
    have := raised_ahead (hpc := hpc) (hpx := hpx) hA hs h1 h2 hrais L
    omega
  rotate_left
  · have hpcT : σ1.frame.point.pc =
        BeamcProofs.Opt.Extracted.CoreToFullSsa.blockPc X.f X.base b' + sb.instrs.val.length := by rw [at1.pc, hidx]
    refine ⟨⟨b', sb, h2.hsb, .inr ⟨hpcT, hterm⟩⟩, fun _ => ?_,
      fun _ => ⟨b', sb, h2.hsb, hpcT, hterm⟩⟩
    refine ⟨_, _, _, hs, b', sb, z.1, z.2.1, h2.hsb, hterm, ?_, by omega, fun _ he => ?_⟩
    · rw [← hidx]
      exact srcRows_row (hpc := hpc) (hpx := hpx) h1 h2
    · have := h2.blk
      rw [he] at this
      simp at this
  have nl : ¬ LeftAt X c pi ci ar0 w0 (psT.bars.val.length + 1) := by
    intro L
    have r' : RowAt X.f X.cert.paths.val[pi.val] X.cert.cut.paths.val[pi.val] x' b' sb bu fr z' :=
      ⟨h2.going, h2.blk, h2.hbu, h2.hsb, h2.harm, h2.rows.tail hstep, hl⟩
    have := left_ahead hA hs (srcSync_row (hpc := hpc) (hpx := hpx) (b0 := 0) h1 r') L
    omega
  have hz : z.2.2.2.1.val < sb.instrs.val.length := by
    obtain ⟨a0, p0, w0, k0, l0⟩ := z
    exact (blk_cont hstep).1
  have nt : ¬ AtTail X σ1 := by
    rintro ⟨b2, sb2, hb2, pc2, -⟩
    obtain ⟨rfl, h⟩ := pos_uniq h2.hsb hb2 (Nat.le_of_lt hz) (Nat.le_refl _) (at1.pc.symm.trans pc2)
    omega
  refine ⟨?_, fun h => absurd h nt, fun h => absurd h nl⟩
  have hne : (X.cert.cut.paths.val[pi.val]).f_blocks.val ≠ [] := by
    intro he
    have := h2.blk
    rw [he] at this; simp at this
  obtain ⟨-, -, logZ, curZ, -⟩ := src_sync_facts_of hA hs
    (srcSync_row (b0 := cutBlock X c) (hpc := hpc) (hpx := hpx) h1 h2) hnb0 (fun _ he => absurd he hne)
  have hbz : z.2.1.bars.val[z.2.1.next_bar.val]? =
      some { step, op, imm, args, results := res, epoch := st.epoch } := by
    rw [show z.2.1.bars = psS0.bars from congrArg (·.1) logZ, curZ, hn]; exact hbar
  have hleft := h2.left
  have hsb := h2.hsb
  have hbu := h2.hbu
  obtain ⟨arz, ps, w, k, left⟩ := z
  simp only at hleft
  subst hleft
  obtain ⟨-, -, takes, r, ar1, ps1, w1, left1, st1', k1, -, hrow, hl1, -, hk1, rfl⟩ := blk_cont hstep
  simp only at hl
  subst hl
  obtain rfl := row_left_none hl1
  cases takes with
  | true => exact absurd hrow BeamcProofs.SsaSym.Ext.src_row_taken_ne_next
  | false =>
    simp only at hq hbz
    obtain ⟨blk, ins, uses, argsv, ara, hb, hins, huses, hsy, nov1, hnn, hbr⟩ :=
      BeamcProofs.SsaSym.Ext.src_row_barrier_or_bifApply hrow (fun e => by rw [e] at hq; omega)
    rcases hbr with ⟨hedge, s3, arb, hsym, nov2, hbn⟩ |
      ⟨dst, m, fn, bargs, exc, b2, handler, hins', hb2, hop, he, -, hcall⟩
    · rw [hbu, hsb] at hb
      cases hb
      rcases hbn with ⟨-, key, ps1, ar3, r, w1, ps2, ar4, hkey, hpb, -⟩ |
        ⟨-, key, ps1, ar3, r, w1, handler, hkey, hpb, -⟩
      · exact at1.atRow hsb hins hkey (pair_notArith hpb hkey hbz na nm) (pair_notFunArity hpb hkey hbz nf)
      · exact at1.atRow hsb hins hkey (pair_notArith hpb hkey hbz na nm) (pair_notFunArity hpb hkey hbz nf)
    · rw [hbu, hsb] at hb
      cases hb
      obtain ⟨_, _, b3, _, hb3, -, -, hop3, -, -⟩ := BeamcProofs.SsaSym.Ext.call_bif_apply_row_next_meta hcall
      rw [hbz] at hb3
      cases hb3
      obtain ⟨key, hkey⟩ : ∃ key, certcheck_mach.path_check.barrier_key ins = ok (some key) := by
        rw [hins']
        unfold certcheck_mach.path_check.barrier_key
        simp only [he, Std.bind_ok, bne_self_eq_false]
        obtain ⟨imm0, himm0⟩ : ∃ v, mach_verify.segprod.bif_imm m fn (handler != ssa_sym.sym.NONE) = ok v := by
          unfold mach_verify.segprod.bif_imm mach_verify.segprod.two
          have hmax : 2 < Usize.max := by
            rcases System.Platform.numBits_eq with h | h <;>
              simp [Usize.max, UScalarTy.numBits, h, Usize.numBits]
          have hlen0 : (alloc.vec.Vec.new Std.U64).val.length < Usize.max := by
            simp only [alloc.vec.Vec.new, List.length_nil]
            exact Nat.lt_trans (by decide : 0 < 2) hmax
          obtain ⟨v1, hv1, hvv1⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec (alloc.vec.Vec.new Std.U64) (UScalar.cast .U64 m) hlen0)
          have hlen1 : v1.val.length < Usize.max := by
            rw [hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.length_singleton]
            exact Nat.lt_trans (by decide : 1 < 2) hmax
          obtain ⟨v2, hv2, hvv2⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
            (alloc.vec.Vec.push_spec v1 (UScalar.cast .U64 fn) hlen1)
          cases hb_own : (handler != ssa_sym.sym.NONE)
          · exact ⟨v2, by
              simp only [lift, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
              rw [hv1, Std.bind_ok, hv2, Std.bind_ok]⟩
          · have hlen2 : v2.val.length < Usize.max := by
              rw [hvv2, hvv1]; simp only [alloc.vec.Vec.new, List.nil_append, List.singleton_append,
                List.length_cons, List.length_nil]
              exact hmax
            obtain ⟨v3, hv3, -⟩ := (BeamcCore.Opt.InterfProofs.spec_iff_ok _ _).1
              (alloc.vec.Vec.push_spec v2 1#u64 hlen2)
            exact ⟨v3, by
              simp only [lift, ↓reduceIte, Std.bind_ok]
              rw [hv1, Std.bind_ok, hv2, Std.bind_ok, hv3]⟩
        rw [himm0, Std.bind_ok, BeamcProofs.SsaSym.Ext.clone_valid bargs, Std.bind_ok]
        exact ⟨_, rfl⟩
      exact at1.atRow hsb hins hkey (by rw [hins']; rfl) (by rw [hins']; rfl)

end BeamcProofs.CertCheck.CutWalk
