import BeamcProofs.CertCheck.EndWords
import BeamcProofs.CertCheck.MovedRec
import BeamcProofs.CertCheck.InArenaWalk

/-!
# One valuation of the src walk's arena at a stop (CUT-P-CALLEE, SAME-REQUEST; LV)

Where the target walk stops at a barrier, the src walk has gone on in a later arena, in which it compared the barrier's
argument words. `bar_val` extends the walk's coherence at the stop to that arena: the words the stop's arena has keep
their value, and `wexpand` is sound there for the epoch's literals and values. `endFacts_sync` is what it asks of the
arena, at any point the accepted src walk reaches. The consumers are `CallVals.call_vals` (a compiled function's
arguments, `StepW`'s `.call` clause) and `SameArgs.same_of_pair`'s `sound` and `live`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts CohAtP)
open BeamcProofs.CertCheck.MovedRec
open BeamcProofs.CertCheck.WalkRecord (MStep)
open BeamcProofs.RouteB.Checker.MachInv (wArena FlagState RegHolds)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.RouteB.Cut.Wexpand (SrcFreshNone)
open BeamcProofs.SsaSym (Env EnvTyped valLane)
open BeamcProofs.SsaSym.W
open BeamcProofs.RouteB.Checker.Rule6Args (MovedIsSound)

variable {World : Type}

/-- **The arena at any point of an accepted path's src walk** is well formed, in bounds and typed. -/
theorem endFacts_sync {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    (hA : Accepted X pi ci ar0 w0) {arS0 arS : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psS : certcheck_mach.path_check.P} {wS0 : Std.U64} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    {b0 b k : Nat} (sy : SrcSync X pi b0 arS0 psS0 wS0 b k arS psS) : EndFacts X.f X.linked arS := by
  obtain ⟨hpc, hpx, arS0', psS0', wS0', fo, arE, psE, wE, hs', hwalk, hbad, -⟩ := src_walk_of_accepted hA
  obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
  have nb : ∀ e, fo ≠ .Bad e := by
    intro e he
    have := hbad e he
    subst this
    exact src_walk_nv hwalk he
  exact PathGrows.endFacts_down (src_sync_fr (hpc := hpc) (hpx := hpx) sy hwalk nb)
    (end_of_accepted hA _ _ _ hs hpc hpx _ _ _ _ hwalk)

/-- **What a src walk's record `q` says of the epochs up to a barrier's**, the barrier being taken in state `st`: the
names are the walk's own, and what it says of the barrier's epoch is the state's. The snapshot of that epoch, if the
barrier collects, has the state's writes, and its allocation words or none. -/
structure RecAt (psT : certcheck_mach.path_check.P) (st : certcheck_mach.MState) (q : certcheck_mach.path_check.P) :
    Prop where
  moved : ∀ m ∈ q.moved.val, m.1.val ≤ st.epoch.val → m ∈ st.moved.val
  closed : ∀ p ∈ q.past.val, p.epoch = st.epoch → p.mem.val = st.mem.val ∧
    (p.heap0 = ssa_sym.sym.NONE ∨ (p.heap0 = st.heap0 ∧ p.room = st.room ∧ st.heap_reg ≠ ssa_sym.sym.NONE ∧
      (p.heap = ssa_sym.sym.NONE ∨ ∀ h, RegHolds st st.heap_reg.val h → h = p.heap.val)))
  later : st.epoch.val < q.epoch.val
  seed : q.seed.val = []
  lits : ∀ ls, certcheck_mach.path_check.lits_at q st.epoch = ok ls → ls.v.val = psT.lits.v.val
  alive : ∀ alv, certcheck_mach.path_check.alive_at q st.epoch = ok alv →
    certcheck_mach.path_check.alive_at psT st.epoch = ok alv
  gcs : ∀ g ∈ psT.gc_epochs.val, g ∈ q.gc_epochs.val
  slo : q.stack_lo = st.stack_lo
  shi : q.stack_hi = st.stack_hi

/-- **A src walk's record at a barrier.** -/
theorem recAt_barrier (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st2 : certcheck_mach.MState} {cur cur2 : certcheck_mach.Cursor}
    {ps' : certcheck_mach.path_check.P} {step op imm args}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur
      (.Barrier step op imm args) = ok ((opt_verify.VALID, none), ar2, st2, ps', cur2))
    (ba : BeamcProofs.CertCheck.SubstState.Below (ar, st)) (nov : arS0.overflow = false)
    {q : certcheck_mach.path_check.P} (hq : BeamcProofs.SsaSym.Ext.Held q = BeamcProofs.SsaSym.Ext.Held psS0) :
    RecAt psT st q := by
  obtain ⟨hep, he2, -, -, -, hrec⟩ := barrier_epochs R gcG ht hy hs hpc hsg hi hte
  have hlits := hrec q (congrArg Prod.fst hq)
  have hpx : pi.val < X.cert.paths.val.length := by obtain ⟨_, hpx, _⟩ := ht; exact hpx
  have hz : ∀ {qT qE arE stE curE stp e psE},
      Relation.ReflTransGen (MStep X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }) (y, psT, qT)
        ((arE, stE, curE, .End stp e, false), psE, qE) →
      ∃ qZ, Relation.ReflTransGen (MStep X.segs.val[ci.val]
        (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] }) (y, psT, qT)
        ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps', qZ) ∧
        Relation.ReflTransGen (MStep X.segs.val[ci.val]
          (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
          { f := X.f, pc := X.cert.cut.paths.val[pi.val], px := X.cert.paths.val[pi.val] })
          ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps', qZ)
          ((arE, stE, curE, .End stp e, false), psE, qE) := by
    intro qT qE arE stE curE stp e psE hrun
    rcases Relation.ReflTransGen.cases_head hrun with h | ⟨_, h1, hrest⟩
    · exfalso; have := congrArg (fun x => x.1.2.2.2.2) h; rw [hy] at this; cases this
    · cases h1 with
      | iter hi' =>
        have e1 := Result.ok_injective (hi'.symm.trans hi)
        simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e1
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := e1
        rcases Relation.ReflTransGen.cases_head hrest with h' | ⟨_, h2, hrest2⟩
        · exfalso; have := congrArg (fun x => x.1.2.2.2.1) h'; simp at this
        · cases h2 with
          | iter hi2 => exfalso; unfold BeamcProofs.RouteB.Checker.Walk.Iter certcheck_mach.next_event_loop.body at hi2; simp at hi2
          | event hte' hsmf' =>
            have e2 := Result.ok_injective (hte'.symm.trans hte)
            simp only [Prod.mk.injEq, true_and] at e2
            obtain ⟨rfl, rfl, rfl, rfl⟩ := e2
            obtain ⟨rfl, -⟩ := hsmf'.nonbranch (fun _ _ _ h => by cases h)
            exact ⟨_, (Relation.ReflTransGen.single (.iter hi')).tail (.event hte' hsmf'), hrest2⟩
      | event _ _ => exfalso; simp at *
  obtain ⟨upy, -, ⟨stE, lat, mE, pE, eE⟩, -, ovf⟩ :=
    srcStart_rec (z := ((ar2, st2, cur2, certcheck_mach.Ev.Bad certcheck_mach.CM_SEGMENT, true), ps'))
      R gcG ht hy hs hpc hpx hsg hz (.inl rfl)
  simp only at lat ovf
  have hqe : q.epoch = psS0.epoch := congrArg (fun x => x.2.1) hq
  have hqm : q.moved = psS0.moved := congrArg (fun x => x.2.2.2.2.2.2.1) hq
  have hqp : q.past = psS0.past := congrArg (fun x => x.2.2.2.2.2.2.2.1) hq
  have hqs : q.seed = psS0.seed := congrArg (fun x => x.2.2.2.2.2.2.2.2.1) hq
  -- the record at the barrier is the last stop's
  have k0 : BeamcProofs.CertCheck.TagsWalk.RecEq y.2.1 st := by
    rcases iter_rec R hi (.inr fun k hk => by cases hk) with ⟨k, -⟩ | ⟨-, e⟩
    · exact k
    · simp only at e; omega
  have ups : UpTo st := (later_of_eq k0 hep.symm.le).2 upy
  have evr := event_rec' R hte
  have l1 : Later st st2 := by
    rcases evr with k | ⟨c, -⟩
    · exact (later_of_eq k (by omega)).1
    · exact (later_of_collected c he2).1
  obtain ⟨le2, ⟨nm, em, fm⟩, -⟩ := l1.trans lat
  obtain ⟨le3, -, np, ep, fp⟩ := lat
  have hstW : st.stack_lo = X.abi.stack_lo ∧ st.stack_hi = X.abi.stack_hi := by
    have hz : TgtAt X pi ci ar0 w0 (i + 1) (ar, st, cur, .Barrier step op imm args, false) psT lits := by
      unfold TgtAt at ht ⊢
      obtain ⟨hpc', hpx', hsg', w1, ar3, st0, stM0, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htr, hsm, hbf, hsb, hasp, hsmf0, hw⟩ := ht
      exact ⟨hpc', hpx', hsg', w1, ar3, st0, stM0, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htr, hsm, hbf, hsb, hasp, hsmf0, .iter hw hi⟩
    exact BeamcProofs.CertCheck.HomesStart.window_tgtAt R hz (.inr fun k hk => by cases hk)
  have hqW : q.stack_lo = X.abi.stack_lo ∧ q.stack_hi = X.abi.stack_hi := by
    have hps := srcStart_stack hs
    exact ⟨(congrArg (fun x => x.2.2.2.2.2.2.2.2.2.1) hq).trans hps.1,
      (congrArg (fun x => x.2.2.2.2.2.2.2.2.2.2) hq).trans hps.2⟩
  refine ⟨fun m hm hle => ?_, fun p hp he => ?_, ?_, by rw [hqs]; exact srcStart_seed hs, hlits.1, hlits.2.2,
    gcs_sub R ht hy hs (congrArg Prod.fst hq), hqW.1.trans hstW.1.symm, hqW.2.trans hstW.2.symm⟩
  · rw [hqm, mE, em] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hm
    · have := fm m hm; omega
  · rw [hqp, pE, ep] at hp
    have hp : p ∈ st2.past.val := by
      rcases List.mem_append.mp hp with hp | hp
      · exact hp
      · have := fp p hp; rw [he] at this; omega
    rcases evr with k | ⟨⟨ar1, st1, regs, roots, hst, g1, bl, ⟨c, ⟨-, c2, c3, c4⟩, ec⟩, -⟩, -⟩
    · rw [k.2] at hp
      have := ups.2 p hp; rw [he] at this; omega
    · have k1 := (BeamcProofs.CertCheck.TagsWalk.step_facts hst).2
      simp only at k1
      rw [ec, k1.2] at hp
      obtain rfl : p = c := by
        rcases List.mem_append.mp hp with hp | hp
        · have := ups.2 p hp; rw [he] at this; omega
        · exact List.mem_singleton.mp hp
      have srt : BeamcProofs.CertCheck.RegFile.Sorted st1.regs.val := by
        refine (bl (fun _ => ba) ?_).1
        cases ho : ar1.overflow with
        | false => rfl
        | true => exact absurd (nov.symm.trans (ovf (g1.2 ho))) Bool.false_ne_true
      have rs := hst.2.2.2.2.2
      have hr1 : st1.heap_reg = st.heap_reg := rs.2.2.2.2.2.2.2.2.2.2.2.1
      have sa := BeamcProofs.CertCheck.YoungBelowHeap0.sameAlloc_of_step (a := (ar, st)) (b := (ar1, st1)) hst
      refine ⟨by rw [c2]; exact congrArg (·.val) hst.2.2.2.1, ?_⟩
      rcases c4 with ⟨h0, -⟩ | ⟨h0, hr, hn, -⟩
      · exact .inl h0
      · refine .inr ⟨h0.trans sa.1, hr.trans sa.2.1, by rw [← hr1]; exact hn, ?_⟩
        refine c3.imp id fun h h' hh => ?_
        exact BeamcProofs.CertCheck.YoungBelowHeap0.regHolds_unique srt
          (hst.2.1 _ _ (by rw [hr1]; exact hh)) h
  · rw [hqe, eE]; omega

/-- `RecAt` as `epochAt_of` asks it. -/
theorem RecAt.of {psT q : certcheck_mach.path_check.P} {st : certcheck_mach.MState} (h : RecAt psT st q) :
    BeamcProofs.CertCheck.MovedWords.RecOf psT st q :=
  ⟨h.lits, h.alive, fun e => absurd h.later (by rw [e]; exact Nat.lt_irrefl _), fun _ => h.closed, h.gcs, h.slo, h.shi⟩

/-- **The heap register at a stop of the target walk**: in its arena, above the epoch's allocation base, the ABI's. -/
theorem kept_stop (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P} {lits : certcheck_word.Lits}
    (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState}
    {cur : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, ev, false))
    (nb : ∀ k, ev = .Bad k → k = opt_verify.VALID) (fa : Facts ar) :
    BeamcProofs.CertCheck.InArenaWalk.Kept X.abi.heap_reg ar st := by
  have hz : TgtAt X pi ci ar0 w0 (i + 1) (ar, st, cur, ev, false) psT lits := by
    unfold TgtAt at ht ⊢
    obtain ⟨h1, h2, h3, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, a, b, c, d, e, f, g, h, hsmf0, hw⟩ := ht
    exact ⟨h1, h2, h3, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, a, b, c, d, e, f, g, h, hsmf0, .iter hw hi⟩
  exact BeamcProofs.CertCheck.InArenaWalk.heapReg_tgtAt R gcG hz (.inr nb) fa

/-- **What the machine owes at the heap register** (`HeapTop`), of a state of the walk it is at. -/
theorem heapTop_at {X : CutCtx World} {σt : BeamcProofs.Sim.MachEv.State World}
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {Zn : BeamcProofs.CertCheck.Region.Zones}
    (k : BeamcProofs.CertCheck.InArenaWalk.Kept X.abi.heap_reg ar st)
    (zin : BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    BeamcProofs.CertCheck.MovedWords.HeapTop (Reads.ofState σt.m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) Zn σt.proc.youngLo.toNat ar st := by
  obtain ⟨-, hH, hhr⟩ := k
  have e : st.heap_reg ≠ ssa_sym.sym.NONE →
      (Reads.ofState σt.m).reg st.heap_reg.val = σt.m.regs X.arch.heapReg := fun hn => by
    rw [hhr] at hn ⊢
    show σt.m.regs _ = _
    rw [hreg hn]
  refine ⟨hH, fun _ _ a w hz => ?_, fun hn => by rw [e hn]; exact al8, fun hn a h1 h2 => ?_⟩
  · obtain ⟨top, h1, -, h3⟩ := zin.alloc
    obtain ⟨-, h4, h5⟩ := h3 a w hz
    exact ⟨h1.trans h4, lt_of_le_of_lt h5 (BitVec.isLt _)⟩
  · rw [e hn] at h2
    have hany : (List.range 8).any (fun i => σt.proc.ctxAddrs (a + i)) = false := by
      rw [List.any_eq_false]
      intro i hi
      rw [List.mem_range] at hi
      rw [hnc a h1 h2 (a + i) (by omega) (by omega)]; decide
    simp only [BeamcProofs.Sim.MachEv.heapView, hany, Bool.false_eq_true, ↓reduceIte, h1, h2, and_self]
    rfl

/-- **The names at a stop** (`MovedInv`, from the walk state before it), at an arena of the src walk. -/
theorem past_stop (R : Reads) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {y : BeamcProofs.RouteB.Checker.Walk.WState}
    {s : opt_verify.seg.Segment} {ch : Slice Std.U32} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {ev : certcheck_mach.Ev}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s ch y (ar, st, cur, ev, false))
    (nb : ∀ k, ev = .Bad k → k = opt_verify.VALID) (hep : st.epoch = y.2.1.epoch)
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {npin : Nat → Option (BitVec 64)}
    {hv : BeamcProofs.Sim.HeapView} {ma : BeamcProofs.SsaSym.W.Openings}
    (mvi : MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin hv ma)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) {a : BeamcCore.Opt.ssa_sym.sym.Arena}
    {q : certcheck_mach.path_check.P} {Es : Env} (fF : EndFacts X.f X.linked a)
    (pre0 : arS0.nodes.val <+: a.nodes.val) (hq : BeamcProofs.SsaSym.Ext.Held q = BeamcProofs.SsaSym.Ext.Held psS0)
    (envT : EnvTyped X.f Es) (hlit : Es.literal = X.link.literal) (hnames : X.SrcNames Es)
    (link : ValLinkV y.1 a vn Es) :
    ∀ m, ma st.epoch.val = some m → BeamcProofs.CertCheck.MovedWords.PastVal X.f Es a q st.moved.val st.epoch npin
      (BeamcProofs.CertCheck.MovedWords.trim hv m) hv ma (fun n => some (X.syms.literal n)) := by
  have k : BeamcProofs.CertCheck.TagsWalk.RecEq y.2.1 st := by
    rcases iter_rec R hi (.inr nb) with ⟨k, -⟩ | ⟨-, e⟩
    · exact k
    · simp only at e
      rw [hep] at e
      omega
  rw [k.1, hep]
  exact fun m hm => mvi m hm arS0 psS0 wS0 hs a q Es fF pre0 hq envT hlit hnames link

/-- **The src walk's arena, valued at a stop of the target walk.** `coh` is the walk's coherence at the stop `(ar, st)`
and `a` a later arena of the src walk (`endFacts_sync`): there are words `ρ` for `a`'s nodes, those of `ar`'s being
the walk's own (`ρ0`), at which `wexpand` is sound for the epoch's literals and values, and so is the look for moved
values (`MovedIsSound`, MOVED-OK) of a record that says of the epoch what the state does. -/
theorem bar_val {X : CutCtx World} {Es : Env} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {ar a : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {psT : certcheck_mach.path_check.P}
    {P : WEnv → Prop} {Zn : BeamcProofs.CertCheck.Region.Zones} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : BeamcProofs.SsaSym.W.Openings}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)} {npin : Nat → Option (BitVec 64)}
    (coh : CohAtP P Zn RT hv cm ma vn npin psT.lits (ar, st)) (fa : Facts ar) (pre : ar.nodes.val <+: a.nodes.val)
    (fF : EndFacts X.f X.linked a)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    (side : ∀ E, P E → E.epoch = st.epoch.val ∧ EnvSpan X.linked Es psT.gc_epochs.val E ∧
      ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv → ∀ u ∈ alv.val,
        ((wArena ar)[u.val]?.any isValueNode) = true → E.live u.val)
    (aliveLt : ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv →
      ∀ u ∈ alv.val, u.val < ar.nodes.val.length)
    (hlitE : ∀ E, P E → ∀ n, E.literal n = some (X.syms.literal n))
    (envT : EnvTyped X.f Es) (src : SrcFreshNone Es) (link : ValLinkV ar a vn Es) {yl : Nat}
    (top : BeamcProofs.CertCheck.MovedWords.HeapTop RT hv Zn yl ar st) :
    ∃ (E Ew : WEnv) (ρ0 ρ : Nat → BitVec 64) (φ : Nat → FlagState), P E ∧
      BeamcProofs.CertCheck.Coh.Coh Zn RT ar st E ρ0 φ ∧ (∀ x, x < ar.nodes.val.length → ρ x = ρ0 x) ∧
      Ew.view.Le hv ∧
      (∀ (alv : alloc.vec.Vec Std.U32) (ls : certcheck_word.Lits),
        certcheck_mach.path_check.alive_at psT st.epoch = ok alv → ls.v.val = psT.lits.v.val →
        WexpandSound Es Ew ρ a ls (alloc.vec.Vec.deref alv) st.epoch ∧
          ∀ u ∈ (alloc.vec.Vec.deref alv).val, Ew.live u.val) ∧
      ∀ q, RecAt psT st q → (∀ m, ma st.epoch.val = some m → BeamcProofs.CertCheck.MovedWords.PastVal X.f Es a q
        st.moved.val st.epoch npin (BeamcProofs.CertCheck.MovedWords.trim hv m) hv ma (fun n => some (X.syms.literal n))) →
        MovedIsSound Es ρ a q st.epoch hv := by
  obtain ⟨srt, bm, rb, lb, E, ρ, φ, hc, -, -, lt, ll, vw, -, -, ema, evn, pn, hP⟩ := coh
  obtain ⟨hE, es, hlv⟩ := side E hP
  obtain ⟨kids, -⟩ := finPre_of_facts fa _ (List.prefix_refl _)
  obtain ⟨kids', wf'⟩ := finPre_of_facts fF.1 _ (List.prefix_refl _)
  obtain ⟨E', ρ', pv', hep', vs, es', al', one, old, view', memAt', csr', spE, ctxE, -, litK⟩ :=
    coh_extend_val (q := psT) (ep := st.epoch) (lits := psT.lits) pre kids kids' wf' fF.2.2.1 envT hc.pv hE
      (fun j t v hj hv => link j t v hj (by rw [evn] at hv; exact hv))
      (fun w v hr => termL w v (BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono vw hr)) lt
      (fun p hp => ll p hp ar ⟨List.prefix_refl _, id⟩ fa.2.2.1 fa.2.2.2.1 fa.1) lb es.toEnvSide
      (fun alv ha u hu => ⟨aliveLt alv ha u hu, hlv alv ha u hu⟩) hc.fv
  refine ⟨E, E', ρ, ρ', φ, hP, hc, old, by rw [view']; exact vw, fun alv ls ha hls => ?_, ?_⟩
  rotate_left
  · intro q rc mvi
    have bd : (BeamcProofs.SsaSym.Ext.absArena a).length < BeamcProofs.SsaSym.NONE := by
      simp only [BeamcProofs.SsaSym.Ext.absArena, List.length_map, BeamcProofs.SsaSym.NONE]
      have := fF.2.1; omega
    obtain ⟨M, hM, -⟩ := hc.hm.mem
    obtain ⟨Ew, hEw, vw', -, emW, litW⟩ := BeamcProofs.CertCheck.MovedWords.epochAt_of hc srt bm rb fF pre pv' hep' vs
      ⟨es', by rw [view', memAt', hep', ← hE]; exact es.span⟩ al'
      (fun p hp => ⟨(one p hp).1, (one p hp).2.2.2⟩) old spE ctxE (by rw [view']; exact vw) memAt' hM src top rc.of
    exact BeamcProofs.CertCheck.MovedWords.movedIsSound_of (mvi M (by rw [← ema]; exact hM)) fF.1.2.2.1 bd
      fF.1.2.2.2.1 fF.1.1 hEw (by rw [emW, memAt', ema])
      (by rw [litW]; funext n; exact litK.1 n (X.syms.literal n) (hlitE E hP n))
      (by rw [vw']; exact BeamcProofs.Sim.HeapView.Le.refl _)
      (fun x w h => by obtain ⟨h1, h2⟩ := pn x w h; rw [old x h1]; exact h2) rc.moved
  have dv : (alloc.vec.Vec.deref alv).val = alv.val := by
    show (Slice.from alv.val alv.property).val = alv.val
    rw [Slice.from_val]
  refine ⟨?_, fun u hu => (al' alv ha u (dv ▸ hu)).1⟩
  refine BeamcProofs.RouteB.Cut.Wexpand.wexpandSoundThm X.f Es E' ρ' a ls _ st.epoch fF.1.2.2.1 pv' hep' vs
    (fun p hp => (one p (hls ▸ hp)).1) wf' ?_
  exact BeamcProofs.RouteB.Cut.Wexpand.wexpandSideAt_of pv' fF.1.2.2.2.1 fF.1.2.2.1 es' fF.2.2.2.2.1 src hep'
    (fun p hp => (one p (hls ▸ hp)).2.2.2) _

end BeamcProofs.CertCheck.CutWalk
