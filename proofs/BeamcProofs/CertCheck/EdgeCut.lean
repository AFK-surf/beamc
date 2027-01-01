import BeamcProofs.CertCheck.EdgeSrc
import BeamcProofs.CertCheck.HomesWalk
import BeamcProofs.CertCheck.BootRegion
import BeamcProofs.CertCheck.PathWords
import BeamcProofs.RouteB.Checker.ExitWords
import BeamcProofs.CertCheck.SrcOff

/-!
# The next cut's contract at a path's edge (CUT-P-ENDS; LV)

An accepted path that ends in an edge ends at a cut (`EndReady.EdgeCheck`). There the source runs with no observable
event to the cut's block (`EdgeSrc.edge_src`), and both machines meet the cut's contract (`edge_cut`), under the
activation's stack, context and entry words and the heap view of that moment:

* `region_at`: the regions a new path starts with lie in the machine's zones: the stack window is the walk's
  (`HomesWalk.walkRun_window`), the heap zone is taken anew, up to the heap register (`Separated`);
* `edge_words`: every location holds its meaning's word, and the word of a named value represents what the source's
  registers hold (`EdgeEnd` at the end checks' valuation `PathWords.path_val`).

That the locations of one value hold one word (`OneWord`) and that a named value is bound or readable are the end
checks' own (CUT-ONE-WORD, CUT-NAMED-DEFINED; `EndLocs`). That a named value has a value is the source walk's
(`SrcAtEdge.defined`). Named premise: `typd` (a named value has a declared type), the verifier's.

Consumer: `StepW`'s `.plain` clause at a path's last step.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.EdgeCut

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.EdgeSrc (SrcAtEdge EdgeRun edge_src constRegs_congr)
open BeamcProofs.CertCheck.EndLocs (BoundOrReadable)
open BeamcProofs.CertCheck.StartCoh (locWord LocHolds Named)
open BeamcProofs.CertCheck.StartWords (SimpleMean)
open BeamcProofs.CertCheck.Walk (Facts CohAtP AliveIn)
open BeamcProofs.CertCheck.ZonesIn (ZonesAt)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.SsaSym (Env EnvTyped LaneValue valLane denote laneOf valType valTypeCode WfTyped)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena envOf ResVia Quiet ProcKeep)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot blockPc)
open BeamcProofs.Opt.FullPassSound (eraseInternalEvents)
open BeamcProofs.Spec FullMachine

variable {World : Type}

/-! ## The regions of the next path's start -/

/-- **The regions a path starts with, at any state of a walk**: the stack window and the `ctx` words are those of the
walk's facts `rf`; no allocation and no term object is known yet. The heap zone is taken anew, up to the heap
register. -/
theorem region_at {arch : BeamcProofs.Sim.MachEv.Arch} {abi : BeamcProofs.Sim.MachEv.Abi}
    {prog : BeamcProofs.Sim.MachEv.Prog} {σ : BeamcProofs.Sim.MachEv.State World} {Zn : Region.Zones}
    {E E' : WEnv} {ρ ρ' : Nat → BitVec 64} {st st' : certcheck_mach.MState} (rf : Region.RegionFacts Zn E ρ st)
    (zin : ZonesIn.ZonesIn abi σ Zn) (sep : BeamcProofs.Sim.MachEv.Separated arch abi σ)
    (osep : BeamcProofs.Sim.MachEv.OffSeparated abi prog σ) (hsp : E'.spEntry = E.spEntry) (hctx : E'.ctx = E.ctx)
    (lo : st'.stack_lo = st.stack_lo) (hi : st'.stack_hi = st.stack_hi) (room : st'.room = 0#i64)
    (tags : st'.tags.val = []) (hcs : st'.ctx_slots.val = []) : ∃ Zn', Region.RegionFacts Zn' E' ρ' st' ∧ ZonesAt arch abi prog σ Zn' := by
  obtain ⟨zin', es, ec⟩ := ZonesIn.zonesIn_collect zin sep osep sep.2.2.2.1 sep.1 rfl rfl rfl
  refine ⟨_, ⟨?_, ?_, ?_, ?_, Region.cursor_of_nil hcs⟩, zin', fun a x h => ZonesIn.heapView_heapZ (abi := abi) (le_refl _) h⟩
  · rintro k w hw ⟨guard, nl, hg, hn, hk, hs⟩
    rw [lo] at hn
    rw [hi] at hs
    rw [es, hsp]
    exact rf.stack k w hw ⟨guard, nl, hg, hn, hk, hs⟩
  · intro k hk
    rw [ec, hctx]
    exact rf.ctx k hk
  · rintro b k w hw ⟨-, hr, -⟩
    rw [room] at hr
    exact absurd hr (by decide)
  · rintro b k w hw h
    exact absurd h (BootRegion.not_termWord tags)

/-! ## The words -/

/-- The locations of one value hold one word (CUT-ONE-WORD). -/
def OneWord (locs : List (BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning)) (R : Reads)
    (sp ctx : BitVec 64) : Prop :=
  ∀ l1 l2 lane1 lane2 u, (l1, .Val lane1 (.Val u)) ∈ locs → (l2, .Val lane2 (.Val u)) ∈ locs →
    locWord R sp ctx l1 = locWord R sp ctx l2

open Classical in
/-- The word of source value `u`: that of a location which names it. -/
noncomputable def valWord (locs : List (BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning)) (R : Reads)
    (sp ctx : BitVec 64) (u : Nat) : BitVec 64 :=
  if h : Named locs u then locWord R sp ctx h.choose else 0

theorem valWord_eq {locs : List (BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning)} {R : Reads}
    {sp ctx : BitVec 64} (one : OneWord locs R sp ctx) {l : BeamcCore.Opt.certfmt.MachLoc} {lane : U8} {u : U32}
    (h : (l, .Val lane (.Val u)) ∈ locs) : valWord locs R sp ctx u.val = locWord R sp ctx l := by
  have hn : Named locs u.val := ⟨l, lane, u, h, rfl⟩
  unfold valWord
  rw [dif_pos hn]
  obtain ⟨lane', u', h', e⟩ := hn.choose_spec
  obtain rfl : u' = u := UScalar.eq_of_val_eq e
  exact one _ _ _ _ _ h' h

/-- The word of a named value is found from the walk's environment at the value. -/
theorem want_word_env {a a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {ps : certcheck_mach.path_check.P} {lane : U8} {u ep w : U32}
    (h : BeamcProofs.RouteB.Checker.EndLoc.WantRun f ps (.Val lane (.Val u)) ep w a a1)
    (ne : w ≠ ssa_sym.sym.NONE) : ∃ i, (envOf ps)[u.val]? = some i := by
  have of_src : ∀ {a arA : BeamcCore.Opt.ssa_sym.sym.Arena} {vn : U32},
      certcheck_mach.path_check.src_val a f ps u = ok (vn, arA) → vn ≠ ssa_sym.sym.NONE →
      ∃ i, (envOf ps)[u.val]? = some i := fun hs vne => by
    rcases EdgeEnd.src_val_cases hs vne with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact ⟨_, h1⟩
  cases h with
  | moved hm _ hs h =>
    cases hm
    exact of_src hs (BeamcProofs.RouteB.Checker.MovedFrame.moved_is_leaf h).1
  | word h =>
    unfold certcheck_mach.path_check.want_word at h
    dsimp only at h
    obtain ⟨⟨arA, vn⟩, hv0, h⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h
    try simp only [uncurry_apply_pair] at h
    obtain ⟨⟨vn', arA'⟩, hs, hv0⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hv0
    cases Result.ok_injective hv0
    split at h
    · cases Result.ok_injective h; exact absurd rfl ne
    rename_i vne
    exact of_src hs vne

/-- **The words of a cut's contract where a path ends**: every location holds its meaning's word, and a named value's
word represents the value the source's register holds, in its declared lane. -/
theorem edge_words {X : CutCtx World} {Es : Env} {hv : BeamcProofs.Sim.HeapView} {RT : Reads}
    {ma : BeamcProofs.SsaSym.W.Openings} {npin : Nat → Option (BitVec 64)} {entryCsr : Nat → BitVec 64}
    {st4 : certcheck_mach.MState} {arE arF : BeamcCore.Opt.ssa_sym.sym.Arena} {psF : certcheck_mach.path_check.P}
    {E : WEnv} {ρ : Nat → BitVec 64} {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × FullVal)} {t : U32}
    {σs σ1 : State World} {tr : BeamcProofs.Spec.Trace}
    {locs : List (BeamcCore.Opt.certfmt.MachLoc × BeamcCore.Opt.certfmt.LocMeaning)}
    (ev : EndVal X Es hv RT ma npin entryCsr st4 arF psF E ρ) (fF : EndFacts X.f X.linked arF)
    (hep : st4.epoch = psF.epoch) {wd : U32 → U32} (h : EndLocs.EndLocs X.f psF wd locs arE st4 arF)
    (S : SrcAtEdge X vn arE psF t (Named locs) Es σs σ1 tr)
    (hk : ∀ x ∈ locs, SimpleMean x.2)
    (typd : ∀ v, Named locs v → ∃ t, X.f.val_types.val[v]? = some t) :
    LocHolds locs RT E.spEntry E.ctx (valWord locs RT E.spEntry E.ctx) entryCsr ∧
      ∀ u : BeamcCore.Opt.ssa.ValId, Named locs u.val →
        ∃ t x, X.f.val_types.val[u.val]? = some t ∧ EdgeEnd.seenVal Es arE psF u.val = some x ∧ LaneValue t x ∧
          BeamcProofs.Sim.LaneRepr hv t (valWord locs RT E.spEntry E.ctx u.val) x ∧
          BeamcProofs.SsaSym.Ext.RegIs Es (BeamcProofs.SsaSym.Ext.RawId X.f u) (some x) (σ1.frame.regs (slot X.entry u)) := by
  have words := EdgeEnd.endLocs_words ev fF h (Fr.refl arF)
  have one : OneWord locs RT E.spEntry E.ctx := fun l1 l2 lane1 lane2 u h1 h2 => by
    obtain ⟨_, _, _, -, -, -, -, e1, o1⟩ := words _ h1
    obtain ⟨_, _, _, -, -, -, -, e2, o2⟩ := words _ h2
    dsimp only at e1 e2
    rw [e1, e2, o1 _ _ rfl, o2 _ _ rfl]
  have named : ∀ v, Named locs v → BoundOrReadable psF v := by
    rintro v ⟨l, lane, u, hm, rfl⟩
    exact h.named_of _ hm lane u rfl
  refine ⟨fun e he => ?_, fun u hu => ?_⟩
  · obtain ⟨l, m⟩ := e
    rcases hk _ he with ⟨lane, u, hm⟩ | ⟨reg, hm⟩ <;> dsimp only at hm <;> subst hm
    · exact (valWord_eq one he).symm
    · obtain ⟨a, a1, want, -, hw, -, g1, e, -⟩ := words _ he
      dsimp only at hw e
      rw [e]
      exact EdgeEnd.want_word_entry ev fF hw g1
  · obtain ⟨l, lane, u', he, hu'⟩ := hu
    obtain rfl : u' = u := UScalar.eq_of_val_eq hu'
    have hu : Named locs u'.val := ⟨l, lane, u', he, rfl⟩
    obtain ⟨t, ht⟩ := typd _ hu
    obtain ⟨a, a1, want, g, hw, ne, g1, e, -⟩ := words _ he
    dsimp only at hw e
    -- the register's value, in its lane
    obtain ⟨x, hx, lv⟩ : ∃ x, EdgeEnd.seenVal Es arE psF u'.val = some x ∧ LaneValue t x := by
      by_cases hb : ∃ i, (envOf psF)[u'.val]? = some i ∧ i ≠ BeamcProofs.SsaSym.NONE
      · obtain ⟨i, hi, hne⟩ := hb
        obtain ⟨lt, d⟩ := S.vals.bound u' i hu hi hne
        obtain ⟨x, dx⟩ : ∃ x, denote (absArena arE) Es i = some x := by
          rcases S.defined u' i hu hi hne with ⟨x, hx⟩ | leaf
          · exact ⟨x, d.trans hx⟩
          · -- bound to its own leaf: the leaf's word exists, so it is alive
            obtain ⟨x, hx⟩ := EdgeEnd.want_word_leaf ev fF hep hw ne g1
              (fun vn a' arA _ hs vne hc => by
                rcases EdgeEnd.src_val_cases hs vne with ⟨h1, -, rfl⟩ | ⟨h1, -⟩
                · exact hc.1 h1
                · exact absurd (Option.some.inj (hi.symm.trans h1)) hne)
              (fun vn a' arA g' hs vne nov bd => by
              rcases EdgeEnd.src_val_cases hs vne with ⟨h1, -, rfl⟩ | ⟨h1, -⟩
              · rw [← Option.some.inj (hi.symm.trans h1)]
                exact BeamcProofs.RouteB.Cut.Wexpand.prefix_get (BeamcProofs.SsaSym.Ext.ext_prefix ((g.trans g').2 nov bd)) leaf
              · exact absurd (Option.some.inj (hi.symm.trans h1)) hne)
            have node : (absArena arE)[i]? = some (.val u'.val) := by
              simp only [absArena, List.getElem?_map, leaf, Option.map_some]; rfl
            refine ⟨x, ?_⟩
            rw [denote.eq_def, node]
            exact hx
        refine ⟨x, d.symm.trans dx, ?_⟩
        have pre : absArena arE <+: absArena arF :=
          ((g.trans hw.fr).trans g1).2 fF.1.2.2.1 (EdgeEnd.bound_of fF)
        have ln := S.lane u' i hu hi hne
        rw [show valType X.f u' = some t from ht] at ln
        obtain ⟨t', hl, et⟩ := Option.map_eq_some_iff.mp ln
        obtain rfl : t' = t := by cases t' <;> cases t <;> first | rfl | simp [valTypeCode] at et
        exact BeamcProofs.SsaSym.denote_laneValue S.envT fF.2.2.1 i t' x
          (by rw [BeamcProofs.SsaSym.Ext.laneOf_prefix pre lt]; exact hl)
          (by rw [BeamcProofs.SsaSym.denote_prefix Es pre _ lt]; exact dx)
      · rcases named _ hu with hb' | hr
        · exact absurd hb' hb
        obtain ⟨i, hi⟩ := want_word_env hw ne
        obtain rfl : i = BeamcProofs.SsaSym.NONE := by
          by_contra hne
          exact hb ⟨i, hi, hne⟩
        obtain ⟨x, dx⟩ := EdgeEnd.want_word_defined ev fF hep hi hr hw ne g1
        exact ⟨x, (S.vals.readable u' hu hi hr).symm.trans dx, S.envT.1 _ t x ht dx⟩
    refine ⟨t, x, ht, hx, lv, ?_, ?_⟩
    · rw [valWord_eq one he, e, ← lv.1]
      exact EdgeEnd.want_word_val ev fF hep rfl S.vals hu (named _ hu) g hw ne g1 x hx
    · obtain ⟨i, hi⟩ := want_word_env hw ne
      rw [← hx]
      exact S.seen u' i hu hi (named _ hu)

/-! ## The contract -/

/-- The stack window of a walk's state is the checker's (`Abi`). -/
theorem window_at (R : Reads) {X : CutCtx World} {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {i : Nat} {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits) (hy : y.2.2.2.2 = true)
    (hc : ci.val < X.cert.contracts.val.length)
    (hk : ∀ x ∈ (X.cert.contracts.val[ci.val]).mach_locs.val, SimpleMean x.2)
    (hfacts : ∀ (hi : ci.val < X.cert.cut.inv.val.length), (X.cert.cut.inv.val[ci.val]).facts.val = []) :
    y.2.1.stack_lo = X.abi.stack_lo ∧ y.2.1.stack_hi = X.abi.stack_hi := by
  obtain ⟨_, _, _, w1, ar3, st0, stM0, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, -, -, -, hsm, -, -, hasp, -, hw⟩ := ht
  obtain ⟨-, -, ⟨_, _, _, hst2s⟩, -⟩ := BeamcProofs.CertCheck.CutWalk.apply_src_projs_fields hasp
  obtain ⟨-, l0, h0⟩ := StartWords.startRun_words hc hk hfacts hsr
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
  unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
  obtain ⟨l1, h1⟩ := HomesWalk.walkRun_window R hw (.inl hy)
  exact ⟨l1.trans (by rw [hst2s, hmf]; exact l0), h1.trans (by rw [hst2s, hmf]; exact h0)⟩

set_option maxHeartbeats 1000000 in
/-- **At an accepted path's edge the next cut's contract holds.** `σt` is the machine at the walk's last step, `σt'`
where its hop lands: the cut's label, with the registers and the memory of `σt` (`hm`). -/
theorem edge_cut (R : Reads) (gcG : GcGrows) {X : CutCtx World} {c : Nat} {pi ci : Std.Usize} (hci : ci.val = c)
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} (hA : Accepted X pi ci ar0 w0) {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor}
    {stp : Std.U32} {b : U32} {ws : alloc.vec.Vec U32}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp (.Edge b ws), false))
    {entryCsr : Nat → BitVec 64} {pin : EntryPin}
    {cm : Std.Usize → BeamcProofs.CertCheck.PendPin.PathCm}
    {ma : Std.Usize → BeamcProofs.CertCheck.PendPin.PathMa}
    {pw : Std.Usize → BeamcProofs.CertCheck.PendPin.PathRets} {W : SegCalls}
    {σs : State World} {σt σt' : BeamcProofs.Sim.MachEv.State World}
    (hb : InvBody X entryCsr pin c cm ma pw W σs σt pi ci ar0 w0 y psT)
    (nl : ¬ LeftAt X c pi ci ar0 w0 psT.bars.val.length) (fa : Facts y.1) (lk : X.LinkOk) (lf : X.LitFacts)
    (stat : ∀ Es : Env, EnvTyped X.f Es → Es.literal = X.link.literal → X.SrcNames Es → Statics X Es)
    (hreg : X.abi.heap_reg ≠ ssa_sym.sym.NONE → X.abi.heap_reg.val = X.arch.heapReg)
    (hret : X.arch.heapReg ≠ X.arch.retReg) (al8 : (σt.m.regs X.arch.heapReg).toNat % 8 = 0)
    (hnc : ∀ a, σt.proc.youngLo.toNat ≤ a → a + 8 ≤ (σt.m.regs X.arch.heapReg).toNat →
      ∀ y, a ≤ y → y < a + 8 → σt.proc.ctxAddrs y = false)
    (hentry : ∀ blk0, X.f.blocks.val[0]? = some blk0 → X.entry = blk0.params.val)
    (callee : X.link.callee X.f.id = some (X.f, X.base)) {sigs : BeamcProofs.SsaSym.Sigs}
    (wf : WfTyped sigs X.f) (sig : sigs.params X.f.id = some X.f.param_types.val)
    -- the certificate's contracts (CUT-POS, CUT-P-START)
    (hk : ∀ d (hd : d < X.cert.contracts.val.length), ∀ x ∈ (X.cert.contracts.val[d]).mach_locs.val, SimpleMean x.2)
    (hfacts : ∀ d (hd : d < X.cert.cut.inv.val.length), (X.cert.cut.inv.val[d]).facts.val = [])
    (hlo0 : 0 ≤ X.abi.stack_lo.val)
    (hlocs : ∀ d (hd : d < X.cert.contracts.val.length), ∀ x ∈ (X.cert.contracts.val[d]).mach_locs.val,
      certcheck_mach.path_check.loc_in_stack X.abi x.1 = ok true)
    (hN : ∀ d (hd : d < X.cert.contracts.val.length), cutBlock X d = 0 →
      ∀ u, Named (X.cert.contracts.val[d]).mach_locs.val u → ∃ p ∈ X.entry, p.val = u)
    (typd : ∀ d (hd : d < X.cert.contracts.val.length), ∀ v, Named (X.cert.contracts.val[d]).mach_locs.val v →
      ∃ t, X.f.val_types.val[v]? = some t)
    (hstart : ci.val < X.cert.contracts.val.length)
    -- the machine's hop
    (hseen : seen X W ci σt y = σt) {pc' : Nat} (hm : σt'.m = { σt.m with pc := pc' })
    (hproc : σt'.proc = σt.proc) (hlo : σt'.stackLo = σt.stackLo) (htop : σt'.stackTop = σt.stackTop)
    (hfunc : σt'.func = X.func)
    (sep : BeamcProofs.Sim.MachEv.Separated X.arch X.mabi σt')
    (osep : BeamcProofs.Sim.MachEv.OffSeparated X.mabi X.prog σt') :
    ∃ ec : U32, opt_verify.cut.find_cut (alloc.vec.Vec.deref X.cert.cut.cuts) b = ok ec ∧ ec ≠ ssa_sym.sym.NONE ∧
      (σt'.m.pc = cutPc X ec.val → ∃ (σ1 : State World) (tr : BeamcProofs.Spec.Trace),
        ResVia (Quiet X.f X.base X.m) X.runtime X.code σs tr σ1 ∧ eraseInternalEvents tr = [] ∧ ProcKeep σs σ1 ∧
        EdgeRun X pi σs σ1 tr ∧
        CutContract X entryCsr ⟨pin.sp, pin.ctx, BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt'⟩ ec.val σ1 σt') := by
  have hregs : σt'.m.regs = σt.m.regs := by rw [hm]
  have hmem : σt'.m.mem = σt.m.mem := by rw [hm]
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨Zn, vn, npin, coh, zin, ⟨hctx, -, -, -, mvi, -⟩, -, ⟨-, al⟩, src, -⟩ := hb
  replace src := BeamcProofs.CertCheck.CutWalk.srcPart_of_stop R ht hpc hsg hi (.inl ⟨_, _, rfl⟩) src
  -- the walk's end is an edge
  obtain ⟨_, hpx, arS0, psS0, wS0, fo, arE, psE, wE, e', hs, hwalk, hte, hp, -, hedge, -⟩ := src_walk_end hA
  obtain rfl := hte.of_iter ht hpc hsg hi
  obtain ⟨t, a, rfl⟩ : ∃ t a, fo = .Edge t a := by
    cases fo with
    | Edge t a => exact ⟨t, a, rfl⟩
    | Exit ts =>
      obtain ⟨_, _, h, -⟩ := hp
      cases BeamcProofs.RouteB.Checker.ExitWords.exit_ok_run h
    | Raise k r =>
      obtain ⟨_, _, h, -⟩ := hp
      obtain ⟨_, _, _, _, _, _, _, h, -⟩ := BeamcProofs.RouteB.Checker.ExitWords.raise_ok_run h
      cases h
    | Bad x =>
      exfalso
      obtain ⟨_, _, arS0', psS0', wS0', fo', arE', psE', wE', hs', hwalk', hbad, -⟩ := src_walk_of_accepted hA
      obtain ⟨rfl, rfl, rfl⟩ := SrcStart.det hs hs'
      have ew := Result.ok_injective (hwalk.symm.trans hwalk')
      simp only [Prod.mk.injEq] at ew
      obtain ⟨rfl, -⟩ := ew
      have := hbad x rfl
      subst this
      exact src_walk_nv hwalk rfl
  have hE := hedge t a rfl
  obtain ⟨_, _, ec, sb, v16, ek, arT, stT, ar6, st6, arF, hbe, hf, hne, -, ⟨he, hct⟩, hsb, hlen, h4, hek, htt, hes, g6,
    ⟨wd, hl⟩, fF⟩ := hE
  cases hbe
  obtain ⟨-, rfl, rfl⟩ := htt.of_iter ht hpc hsg hi
  refine ⟨ec, hf, hne, fun hpcc => ?_⟩
  obtain ⟨hdc, rfl⟩ := List.getElem?_eq_some_iff.mp hek
  have hcb : cutBlock X ec.val = t.val := by
    simp only [cutBlock, List.getElem?_eq_getElem he, Option.map_some, Option.getD_some, hct]
  -- the source's run
  obtain ⟨Es, σ1, tr, S, plus⟩ := edge_src R gcG hci hA ht hpc hsg hi coh al src nl fa lk lf
    BeamcProofs.CertCheck.BootShape.termLane stat hs hpx hwalk hsb hlen h4
    (N := Named (X.cert.contracts.val[ec.val]).mach_locs.val) (fun h0 => hN _ hdc (hcb.trans h0)) hentry callee wf sig
  refine ⟨σ1, tr, S.run, S.er, S.pk, plus, ?_⟩
  -- the end checks' valuation
  have g : Fr arE arF := EdgeEnd.endLocs_fr hl
  obtain ⟨st4, E, ρ, er, ev, -, esp, ectx⟩ := path_val R gcG ht hpc hsg hi coh zin al mvi lk lf hs hwalk
    (fun _ h => by cases h) (psF := { psE with env := v16 }) rfl g fF S.envT S.lit S.names S.link S.vin S.noDead
    hreg hret al8 hnc
  obtain ⟨-, rfl⟩ := EdgeEnd.endRead_of_endSt hes er
  have hep : st6.epoch = psE.epoch := by
    obtain ⟨_, er', hepS, -⟩ := src_end_st R gcG ht hs hpc hsg hi
    have e2 : psE.epoch = psS0.epoch := by
      have := src_walk_held hwalk (fun _ h => by cases h)
      simp only [BeamcProofs.SsaSym.Ext.Held, Prod.mk.injEq] at this
      exact this.2.1
    exact er.step.1.2.2.2.2.1.trans (hepS.symm.trans e2.symm)
  -- the machine where the hop lands
  have hR : Reads.ofState (seen X W ci σt y).m = Reads.ofState σt'.m := by
    rw [hseen, hm]; rfl
  have hv : BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt = BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt' := by
    simp only [BeamcProofs.Sim.MachEv.heapView, hregs, hmem, hproc]
  rw [hR, hv] at ev
  have words := edge_words ev fF hep hl S (hk _ hdc) (typd _ hdc)
  rw [esp, ectx] at words
  obtain ⟨hloc, hP⟩ := words
  have zin' : ZonesIn.ZonesIn X.mabi σt' Zn := zin.congr hlo htop (by rw [hproc]) (by rw [hproc])
    (by simp only [BeamcProofs.Sim.MachEv.ctxWord, hmem, hproc]) (by rw [hproc])
  obtain ⟨wlo, whi⟩ := window_at R ht hy hstart (hk _ hstart) (hfacts _)
  obtain ⟨-, -, -, -, E0, ρ0, φ0, hc0, -, -, -, -, -, -, -, -, -, -, hP0⟩ := coh
  refine ⟨he, S.md, by rw [hcb]; exact S.pc, hfunc, hpcc, by rw [hcb]; exact S.reach, S.safe, viewLe_refl _,
    by rw [hproc]; exact hctx, ?_⟩
  refine StartCoh.cut_run (vals := EdgeEnd.seenVal Es arE { psE with env := v16 }) (Es0 := Es) hdc (hk _ hdc)
    (hfacts _) hlo0 (hlocs _ hdc) hloc hP S.names.2.2 (fun ar1 work work1 ar2 st2 env rd lits2 hsr _ => ?_) ?_ ?_
  · obtain ⟨sw, l0, h0⟩ := StartWords.startRun_words hdc (hk _ hdc) (hfacts _) hsr
    exact region_at hc0.region zin' sep osep hP0.1.1.2.1.symm hP0.1.1.2.2.symm (l0.trans wlo.symm) (h0.trans whi.symm)
      sw.room sw.tags sw.ctx_slots
  · rw [hcb]
    exact constRegs_congr S.lit S.const
  · intro n x hn
    exact S.envT.2 n x (by rw [S.lit]; exact hn)

end BeamcProofs.CertCheck.EdgeCut
