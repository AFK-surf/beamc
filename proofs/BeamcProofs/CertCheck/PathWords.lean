import BeamcProofs.CertCheck.EndWords
import BeamcProofs.CertCheck.InArenaWalk
import BeamcProofs.CertCheck.SrcOff

/-!
# The words of an accepted path's end, at the walk invariant (CUT-P-ENDS; LV)

`end_val` (`EndWords`) at the state the walk invariant `InvBody` describes: `path_val` gives the end checks' valuation
from the invariant's coherence, zones and alive set, with the heap register's place from the whole walk
(`InArenaWalk.heapReg_end`), the epoch's allocation zone from `ZonesIn`, and the heap view reading memory up to the heap
register from `heapView` itself. `path_exit`: at an accepted path's exit the source stands at the terminator the walk
ends at (`src_exit`), and every word `exit_ok` compared represents, in the machine's heap view, the value its src node
denotes there (`ExitMatch`). Of the machine they ask only that the heap register is word aligned (`al8`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts CohAtP AliveIn)
open BeamcProofs.CertCheck.YoungBelowHeap0
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.RouteB.Checker.ExitWords (ExitMatch exit_ok_sound)
open BeamcProofs.SsaSym (Env EnvTyped valLane denote)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena ResVia Quiet absTermSym Held)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-- The walk reads the machine's memory. -/
theorem seen_mem {X : CutCtx World} {W : SegCalls} {ci : Std.Usize} {σ : BeamcProofs.Sim.MachEv.State World}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} : (seen X W ci σ y).m.mem = σ.m.mem := by
  unfold seen resultIn BeamcProofs.Sim.MState.set
  split <;> rfl

/-- The walk reads every register but the return register as the machine has it. -/
theorem seen_reg {X : CutCtx World} {W : SegCalls} {ci : Std.Usize} {σ : BeamcProofs.Sim.MachEv.State World}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {r : Nat} (ne : r ≠ X.arch.retReg) :
    (seen X W ci σ y).m.regs r = σ.m.regs r := by
  unfold seen resultIn BeamcProofs.Sim.MState.set
  split
  · exact Function.update_of_ne ne _ _
  · rfl

/-- The environment's stack and context words are the activation's (`EntryPin`). -/
def AtEntry (pin : EntryPin) (E : WEnv) : Prop := E.ctx = pin.ctx ∧ E.spEntry = pin.sp

/-- **The end checks' valuation at the walk invariant.** `arF` is any arena the end check of the accepted path ended
in, `fo` what the src walk returned; `psF` is the src walk's last record, but for what the end checks do not read
(at a cut the parameters are bound in it). -/
theorem path_val (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : BeamcProofs.SsaSym.W.Openings} {W : SegCalls}
    {σt : BeamcProofs.Sim.MachEv.State World} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {npin : Nat → Option (BitVec 64)}
    (coh : CohAtP (CutEnvV X entryCsr pin ma Zn npin y psT) Zn (Reads.ofState (seen X W ci σt y).m)
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) cm ma vn npin psT.lits (y.1, y.2.1))
    (zin : BeamcProofs.CertCheck.ZonesIn.ZonesIn X.mabi σt Zn) (al : AliveIn y.1 psT y.2.1.epoch)
    (mvi : MovedInv X pi ci ar0 w0 vn y.1 y.2.1.moved.val y.2.1.epoch npin
      (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) ma)
    (lk : X.LinkOk) (lf : X.LitFacts)
    {arS0 arE arF : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 psE : certcheck_mach.path_check.P} {wS0 wE : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) {hpx : pi.val < X.cert.paths.val.length}
    {fo : certcheck_mach.path_check.SrcOut}
    (hwalk : certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (fo, arE, psE, wE)) (nb : ∀ e, fo ≠ .Bad e)
    {psF : certcheck_mach.path_check.P} (hF : Held psF = Held psE)
    (g : Fr arE arF) (fF : EndFacts X.f X.linked arF)
    {Es : Env} (envT : EnvTyped X.f Es) (hlit : Es.literal = X.link.literal) (hnames : X.SrcNames Es)
    (link : ValLinkV arE arE vn Es) (vin : VnIn arE vn)
    (noDead : ∀ i u t v, arE.nodes.val[i]? = some (.Val u) → vn i = some (t, v) →
      BeamcProofs.RouteB.Cut.Word.DeadRaw arE Es i t v →
      (BeamcProofs.SsaSym.Ext.envOf psF)[u.val]? ≠ some i ∧
        psF.readable.val[u.val]? ≠ some true)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    ∃ st4 E ρ, EndRead X.abi.heap_reg ar st arS0 st4 psS0 ∧
      EndVal X Es (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (Reads.ofState (seen X W ci σt y).m) ma npin
        entryCsr st4 arF psF E ρ ∧
      EndCoh (AtEntry pin) (Reads.ofState (seen X W ci σt y).m) arS0 st4 ρ ∧
      E.spEntry = pin.sp ∧ E.ctx = pin.ctx := by
  obtain ⟨st4, er, hepS, hmem, preY, nn, hmv⟩ := src_end_st R gcG ht hs hpc hsg hi
  obtain ⟨hlog, -, rk, -⟩ := end_epochs R ht hs hpc hsg hi
  have g0 : Fr arS0 arF := (PathGrows.gt_src_walk _ hwalk).trans g
  have bdF : (absArena arF).length < BeamcProofs.SsaSym.NONE := by
    simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
    have := fF.2.1; omega
  have pre0 : arS0.nodes.val <+: arF.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix (g0.2 fF.1.2.2.1 bdF)
  have preE : arE.nodes.val <+: arF.nodes.val := BeamcProofs.SsaSym.Ext.ext_prefix (g.2 fF.1.2.2.1 bdF)
  have fa0 : Facts arS0 := (PathGrows.endFacts_down g0 fF).1
  have faA : Facts ar := BeamcProofs.CertCheck.Walk.facts_back er.step.1 fa0
  obtain ⟨-, coh4, cs⟩ := coh_end_st (Reads.ofState (seen X W ci σt y).m) hi er fa0 nn
    (BeamcProofs.CertCheck.Walk.frameStable_walkEnvS _ _ _ _ _ _ _ _ _) coh
  have hep : st.epoch = y.2.1.epoch := er.step.1.2.2.2.2.1.symm.trans cs.2.2.2.2.1
  have pre4 : y.1.nodes.val <+: arS0.nodes.val := cs.1.1
  obtain ⟨side, aliveLt⟩ := cutEnv_side lk lf (entryCsr := entryCsr) (pin := pin) (ma := ma)
    (Vw := ViewFacts X.f Zn npin y.1 y.2.1) hep al pre4 hlit hnames
  obtain ⟨-, hH, hhr⟩ := BeamcProofs.CertCheck.InArenaWalk.heapReg_end R gcG ht hpc hsg hi faA
  have hreg' : X.abi.heap_reg ≠ ssa_sym.sym.NONE →
      (Reads.ofState (seen X W ci σt y).m).reg X.abi.heap_reg.val = σt.m.regs X.arch.heapReg := fun hn => by
    show (seen X W ci σt y).m.regs _ = _
    rw [hreg hn]; exact seen_reg hret
  have hA : AllocAbove Zn σt.proc.youngLo.toNat st := fun _ _ a w hz => by
    obtain ⟨top, h1, -, h3⟩ := zin.alloc
    obtain ⟨-, h4, h5⟩ := h3 a w hz
    exact ⟨h1.trans h4, lt_of_le_of_lt h5 (BitVec.isLt _)⟩
  have linkF := (ValLinkV.grow preE vin link).1
  have hh : Held psF = Held psS0 := hF.trans (src_walk_held hwalk nb)
  have hL : BeamcProofs.SsaSym.Ext.Log psF = BeamcProofs.SsaSym.Ext.Log psT := (congrArg Prod.fst hh).trans hlog
  simp only [BeamcProofs.SsaSym.Ext.Log, Prod.mk.injEq] at hL
  have hmF : psF.moved.val = y.2.1.moved.val := by
    have e1 : psF.moved = psS0.moved := congrArg (fun x => x.2.2.2.2.2.2.1) hh
    have k1 := (BeamcProofs.CertCheck.TagsWalk.step_facts er.step.1).2.1
    have k2 := (BeamcProofs.CertCheck.TagsWalk.step_facts cs).2.1
    simp only at k1 k2
    rw [e1, hmv, ← k1, k2]
  have hstW : st.stack_lo = X.abi.stack_lo ∧ st.stack_hi = X.abi.stack_hi := by
    have hz : TgtAt X pi ci ar0 w0 (i + 1) (ar, st, cur, .End stp e, false) psT lits := by
      unfold TgtAt at ht ⊢
      obtain ⟨hpc', hpx', hsg', w1, ar3, st0, stM0, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htr, hsm, hbf, hsb, hasp, hsmf0, hw⟩ := ht
      exact ⟨hpc', hpx', hsg', w1, ar3, st0, stM0, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, htr, hsm, hbf, hsb, hasp, hsmf0, .iter hw hi⟩
    exact BeamcProofs.CertCheck.HomesStart.window_tgtAt R hz (.inr fun k hk => by cases hk)
  have hpsS := srcStart_stack hs
  obtain ⟨E, ρ, ev, ec, spc⟩ := end_val er hepS hmem hlog hh
    (hpsS.1.trans hstW.1.symm) (hpsS.2.trans hstW.2.symm)
    (srcStart_seed hs) coh4 fa0 pre0 fF
    BeamcProofs.CertCheck.BootShape.termLane side aliveLt (fun E h k => congrFun h.1.1.1 k)
    (fun E h n => congrFun h.1.2.2.2.2.1 n) envT hnames.2.1
    (fun j t v hj h => linkF j t v (lt_of_lt_of_le hj pre0.length_le) h)
    (fun i u t v hu hv hd => by
      have hi : i < arE.nodes.val.length := vin i _ hv
      have huE : arE.nodes.val[i]? = some (.Val u) := by
        have h0 := BeamcProofs.CertCheck.AddSound.prefix_getElem? preE (List.getElem?_eq_getElem hi)
        rw [h0] at hu
        rw [List.getElem?_eq_getElem hi, Option.some.inj hu]
      have hdE : BeamcProofs.RouteB.Cut.Word.DeadRaw arE Es i t v := by
        obtain ⟨ht, hw, ⟨u', hu', hnl⟩ | ⟨k', hk', hfn⟩⟩ := hd
        · have hl : arE.nodes.val[i]? = some (.Val u') := by
            have h0 := BeamcProofs.CertCheck.AddSound.prefix_getElem? preE (List.getElem?_eq_getElem hi)
            rw [h0] at hu'
            rw [List.getElem?_eq_getElem hi, Option.some.inj hu']
          exact ⟨ht, hw, .inl ⟨u', hl, hnl⟩⟩
        · have hl : arE.nodes.val[i]? = some (.Fresh k') := by
            have h0 := BeamcProofs.CertCheck.AddSound.prefix_getElem? preE (List.getElem?_eq_getElem hi)
            rw [h0] at hk'
            rw [List.getElem?_eq_getElem hi, Option.some.inj hk']
          exact ⟨ht, hw, .inr ⟨k', hl, hfn⟩⟩
      exact noDead i u t v huE hv hdE)
    hH hA hhr
    (fun hn => by rw [hreg' hn]; exact al8)
    (fun hn a h1 h2 => by
      rw [hreg' hn] at h2
      have hany : (List.range 8).any (fun i => σt.proc.ctxAddrs (a + i)) = false := by
        rw [List.any_eq_false]
        intro i hi
        rw [List.mem_range] at hi
        rw [hnc a h1 h2 (a + i) (by omega) (by omega)]; decide
      simp only [BeamcProofs.Sim.MachEv.heapView, hany, Bool.false_eq_true, ↓reduceIte, h1, h2, and_self]
      show _ = BeamcProofs.Sim.Memory.words (seen X W ci σt y).m.mem a
      rw [seen_mem])
    (fun ls h => by
      rw [BeamcProofs.CertCheck.WalkRecord.lits_at_val h, hL.2.2.2.1, hL.2.1]
      refine congrArg (·.val) (BeamcProofs.CertCheck.WalkRecord.lastOf_none fun x hx hh => ?_)
      have := rk.2.1 x hx
      rw [hh, hep] at this
      omega)
    (mv := y.2.1.moved.val)
    (by
      rw [hep]
      exact fun m hm => mvi m hm arS0 psS0 wS0 hs arF psF Es fF pre0 hh envT hlit hnames fun j t v hj h =>
        linkF j t v (lt_of_lt_of_le hj (pre4.trans pre0).length_le) h)
    (fun m hm _ => by rw [← hmF]; exact hm)
  exact ⟨st4, E, ρ, er, ev, ec.mono fun E h => ⟨h.1.1.2.2, h.1.1.2.1⟩,
    spc _ _ fun E h => ⟨h.1.1.2.1, h.1.1.2.2⟩⟩

/-- **An accepted path's exit.** The source runs with no observable event to its exiting terminator, and the words
`exit_ok` compared are the values its nodes denote there. -/
theorem path_exit (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (nl : ¬ LeftAt X c pi ci ar0 w0 psT.bars.val.length) (fa : Facts y.1) (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    {ts : ssa_sym.ssa.TermSym} {arS0 arE arF : BeamcCore.Opt.ssa_sym.sym.Arena}
    {psS0 psE : certcheck_mach.path_check.P} {wS0 wE wF : Std.U64} (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (hpx : pi.val < X.cert.paths.val.length)
    (hwalk : certcheck_mach.path_check.src_walk arS0 X.f X.cert ci X.cert.paths.val[pi.val]
        X.cert.cut.paths.val[pi.val] psS0 wS0 = ok (.Exit ts, arE, psE, wE))
    (hex : certcheck_mach.path_check.exit_ok arE psE ts e wE = ok (opt_verify.VALID, arF, wF))
    (fF : EndFacts X.f X.linked arF)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false) :
    ∃ (npin : Nat → Option (BitVec 64)) (Es : Env) (arT : BeamcCore.Opt.ssa_sym.sym.Arena) (σ1 : State World)
      (tr : BeamcProofs.Spec.Trace) (t : FullSsa.Term) (st4 : certcheck_mach.MState) (E : WEnv)
      (ρ : Nat → BitVec 64),
      EnvTyped X.f Es ∧ ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1 ∧
      BeamcProofs.Opt.FullPassSound.eraseInternalEvents tr = [] ∧ BeamcProofs.SsaSym.Ext.ProcKeep σs σ1 ∧
      FullSsa.step X.runtime X.code σ1 = FullSsa.execTerm X.runtime X.code σ1 t ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ1 ∧
      Fr arT arE ∧ ArOK X.linked arE ∧ absArena arE <+: absArena arF ∧
      BeamcProofs.SsaSym.TermSound X.runtime X.code σ1 X.f X.base X.entry (absArena arT) Es (absTermSym ts) t ∧
      ExitTyped X.f Es (absArena arT) (fun s => σ1.currentModule = X.m ∧
        BeamcProofs.Opt.Extracted.CoreToFullSsa.termExt X.f X.base X.entry s X.link = some t) ts ∧
      EndRead X.abi.heap_reg ar st arS0 st4 psS0 ∧
      EndVal X Es (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (Reads.ofState (seen X W ci σt y).m) (ma pi ar0 w0)
        npin entryCsr st4 arF psE E ρ ∧
      EndCoh (AtEntry pin) (Reads.ofState (seen X W ci σt y).m) arS0 st4 ρ ∧
      ExitMatch Es arF ρ (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) ts e := by
  obtain ⟨Zn, vn, npin, coh, zin, ⟨-, -, -, -, mvi, -⟩, -, ⟨-, al⟩, src, -⟩ := hb
  replace src := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R ht hpc hsg hi (.inl ⟨_, _, rfl⟩) src
  obtain ⟨Es, arT, σ1, tr, t, envT, hlit, hnames, link, vin, hnd, st1, er1, pk1, frT, finE, hstep, safe, sound, ety⟩ :=
    src_exit R gcG hA ht hpc hsg hi coh al src nl fa lk lf BeamcProofs.CertCheck.BootShape.termLane stat hs hpx hwalk
  have g : Fr arE arF := PathGrows.gt_exit_ok _ hex
  have bdF : (absArena arF).length < BeamcProofs.SsaSym.NONE := by
    simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
    have := fF.2.1; omega
  obtain ⟨st4, E, ρ, er, ev, ec, -⟩ := path_val R gcG ht hpc hsg hi coh zin al mvi lk lf hs hwalk (fun _ h => by cases h)
    rfl g fF envT hlit hnames link vin hnd hreg hret al8 hnc
  exact ⟨npin, Es, arT, σ1, tr, t, st4, E, ρ, envT, st1, er1, pk1, hstep, safe, frT, finE, g.2 fF.1.2.2.1 bdF, sound,
    ety, er, ev, ec, exit_ok_sound BeamcProofs.RouteB.Cut.Wexpand.wexpandSoundThm hex fF.1.2.2.1 bdF ev.pv ev.hep
      ev.vsem ev.lt ev.vle ev.asound ev.moved ev.ws⟩

end BeamcProofs.CertCheck.CutWalk
