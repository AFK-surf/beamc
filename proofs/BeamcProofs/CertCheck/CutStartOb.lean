import BeamcProofs.CertCheck.CutInv
import BeamcProofs.CertCheck.CohGrow
import BeamcProofs.CertCheck.AddSound

/-! # From the contract to the walk start (LV, CUT-SWITCH `StartOb`)

Between the contract's preamble (`StartRun`, ending at `start_facts`) and the walk's first
iteration, `path` only interns nodes (`paired_results`): the state is unchanged and the arena
grows. `cohAtE_grow` carries the named coherent valuation across that growth, keeping the value
nodes' meanings (`ValLink`) and the entry CSRs (`entryCsr`). -/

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
open BeamcProofs.SsaSym (EnvTyped)

/-- **`CohAtE` across arena growth with the state fixed**, the value nodes' meanings and the CSR
words kept. -/
theorem cohAtE_grow {Zn : BeamcProofs.CertCheck.Region.Zones} (R : Reads) {lits : certcheck_word.Lits}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {E : WEnv} {ρ : Nat → BitVec 64} {φ : Nat → FlagState}
    (c : CohAtE Zn R lits (ar, st) E ρ φ) (g : Grow (ar, st) (ar', st)) (fa : Facts ar')
    (hlb : ∀ i, E.live i → i < ar.nodes.val.length) :
    ∃ E' ρ' φ', CohAtE Zn R lits (ar', st) E' ρ' φ' ∧ E'.live = E.live ∧
      E'.valNode = E.valNode ∧
      (∀ k v, E.csr k = some v → E'.csr k = some v) ∧
      E'.spEntry = E.spEntry ∧ E'.ctx = E.ctx ∧ E'.view = E.view ∧
      BeamcProofs.CertCheck.Extend.KeepsSyms E E' := by
  obtain ⟨b, bm, rb, lb, hc, opq, cov, lt, lrl⟩ := c
  obtain ⟨E', ρ', φ', hc', opq', -, hρ, hl, hval, hcsr, hsp, hctx, hview, hks⟩ :=
    BeamcProofs.CertCheck.CohGrow.cohGrow_dead R hc opq ⟨b, bm, rb⟩ g fa hlb
  have hlive : ∀ i, E.live i → E'.live i := fun i h => by rw [hl]; exact h
  have hlen : ar.nodes.val.length ≤ ar'.nodes.val.length := g.1.length_le
  have gs : BeamcProofs.CertCheck.AddSound.Grows ar ar' := ⟨g.1, g.2⟩
  refine ⟨E', ρ', φ', ⟨⟨b.1, fun r x h => lt_of_lt_of_le (b.2.1 r x h) hlen, ?_⟩,
    fun e he => ⟨lt_of_lt_of_le (bm e he).1 hlen, lt_of_lt_of_le (bm e he).2 hlen⟩,
    ⟨fun h => lt_of_lt_of_le (rb.1 h) hlen, fun t ht => lt_of_lt_of_le (rb.2.1 t ht) hlen,
      fun b hb => lt_of_lt_of_le (rb.2.2 b hb) hlen⟩,
    fun p hp => lt_of_lt_of_le (lb p hp) hlen, hc', opq',
    fun x hx => ((cov x hx).mono gs).monoL hlive,
    LitsTrue.extend lt lb hρ,
    fun p hp => ((lrl p hp).mono gs).monoL hlive⟩, hl, hval, hcsr, hsp, hctx, hview, hks⟩
  rcases b.2.2 with h | h
  · exact .inl h
  · exact .inr (lt_of_lt_of_le h hlen)

open BeamcProofs.CertCheck.AddSound (Grows grows_refl intern_grows)

theorem grows_trans' {a b c : BeamcCore.Opt.ssa_sym.sym.Arena} (h1 : Grows a b) (h2 : Grows b c) :
    Grows a c := ⟨h1.1.trans h2.1, fun e => h2.2 (h1.2 e)⟩

theorem pair_results_loop_grow {defs : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {seen vs : alloc.vec.Vec Std.U32} {dup : Bool}
    {d : Std.Usize} {r}
    (h : certcheck_mach.path_check.pair_results_loop ar seen defs vs dup d = ok r)
    (hr : r.1 = ar') : Grows ar ar' := by
  subst hr
  unfold certcheck_mach.path_check.pair_results_loop at h
  refine BeamcProofs.Opt.Escape.loop_success _ (fun x => Grows ar x.1) (fun y => Grows ar y.1)
    ?_ ?_ _ _ (grows_refl ar) h
  · rintro ⟨a, sn, v, dp, k⟩ x' hg step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · simp at step
      · peel_bind step as vi
        peel_bind step as b
        peel_bind step as ⟨a1, sn1, v1, dp1⟩ with hm
        peel_bind step as k1
        ok_inj step; subst step
        rw [ite_eq_iff] at hm
        rcases hm with ⟨-, hm⟩ | ⟨-, hm⟩
        · ok_inj hm; obtain ⟨rfl, -⟩ := hm; exact hg
        · peel_bind hm as sn2
          peel_bind hm as ⟨i1, a2⟩ with hv
          peel_bind hm as vs2
          ok_inj hm
          obtain ⟨rfl, -⟩ := hm
          exact grows_trans' hg (intern_grows hv)
    · simp at step
  · rintro ⟨a, sn, v, dp, k⟩ y hg step
    unfold certcheck_mach.path_check.pair_results_loop.body at step
    dsimp only at step
    rw [ite_eq_iff] at step
    rcases step with ⟨-, step⟩ | ⟨-, step⟩
    · rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · ok_inj step; subst step; exact hg
      · peel_bind step as vi
        peel_bind step as b
        peel_bind step as ⟨a1, sn1, v1, dp1⟩
        peel_bind step as k1
        simp at step
    · ok_inj step; subst step; exact hg

theorem pair_results_grow {ar : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ss : Std.U32} {seen : alloc.vec.Vec Std.U32} {r}
    (h : certcheck_mach.path_check.pair_results ar f pc ss seen = ok r) : Grows ar r.2.1 := by
  unfold certcheck_mach.path_check.pair_results at h
  peel_bind h as o
  rcases o with _ | ⟨b, k, left⟩
  · ok_inj h; subst h; exact grows_refl ar
  · change (Std.bind _ _) = _ at h
    peel_bind h as sb
    peel_bind h as row
    peel_bind h as o1
    rw [ite_eq_iff] at h
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · ok_inj h; subst h; exact grows_refl ar
    · rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩
      · -- the row raised: no value is paired
        ok_inj h; subst h; exact grows_refl ar
      peel_bind h as defs
      peel_bind h as b2
      peel_bind h as ⟨ar1, vs0⟩ with h0
      have g0 : Grows ar ar1 := by
        split at h0
        · peel_bind h0 as ⟨i, ar2⟩ with hf
          peel_bind h0 as vs1
          ok_inj h0
          obtain ⟨rfl, -⟩ := h0
          obtain ⟨hpre, hov, -⟩ := BeamcProofs.CertCheck.Rebuild.fresh_grow hf
          exact ⟨hpre, hov⟩
        · ok_inj h0
          obtain ⟨rfl, -⟩ := h0
          exact grows_refl ar
      peel_bind h as ⟨ar2, seen1, vs, dup⟩ with hl
      have g := grows_trans' g0 (pair_results_loop_grow hl rfl)
      change (ite _ _ _) = _ at h
      rw [ite_eq_iff] at h
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> (ok_inj h; subst h; exact g)

/-- **`paired_results` only grows the arena.** -/
theorem paired_results_grow {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena}
    {f : BeamcCore.Opt.ssa.SsaFunction} {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {px : BeamcCore.Opt.certfmt.PathExt} {o}
    {rd : Slice Bool}
    (h : certcheck_mach.path_check.paired_results ar f pc px rd = ok (o, ar')) : Grows ar ar' := by
  unfold certcheck_mach.path_check.paired_results at h
  peel_bind h as seen0
  peel_bind h as ⟨ar1, out, ok1⟩ with hl
  have g : Grows ar ar1 := by
    unfold certcheck_mach.path_check.paired_results_loop at hl
    refine BeamcProofs.Opt.Escape.loop_success _ (fun x => Grows ar x.1) (fun y => Grows ar y.1)
      ?_ ?_ _ _ (grows_refl ar) hl
    · rintro ⟨a, ou, sn, k1, i⟩ x' hg step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r, a1, sn1⟩ with hp
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩ with hm
          peel_bind step as i2
          ok_inj step; subst step
          have g1 := pair_results_grow hp
          simp only at g1
          have e : a2 = a1 := by
            rcases r with o | _
            · change (Std.bind _ _) = _ at hm
              peel_bind hm as v
              ok_inj hm; exact hm.1.symm
            · ok_inj hm; exact hm.1.symm
          subst e
          exact grows_trans' hg g1
        · simp at step
      · simp at step
    · rintro ⟨a, ou, sn, k1, i⟩ y hg step
      unfold certcheck_mach.path_check.paired_results_loop.body at step
      dsimp only at step
      rw [ite_eq_iff] at step
      rcases step with ⟨-, step⟩ | ⟨-, step⟩
      · rw [ite_eq_iff] at step
        rcases step with ⟨-, step⟩ | ⟨-, step⟩
        · peel_bind step as ⟨ts, ss⟩
          peel_bind step as ⟨r, a1, sn1⟩
          change (Std.bind _ _) = _ at step
          peel_bind step as ⟨a2, ou1, ok2, sn2⟩
          peel_bind step as i2
          simp at step
        · ok_inj step; subst step; exact hg
      · ok_inj step; subst step; exact hg
  change (ite _ _ _) = _ at h
  rw [ite_eq_iff] at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> (ok_inj h; obtain ⟨-, rfl⟩ := h; exact g)

variable {World : Type}

/-- **`StartOb`, target side**: at index `0` of an accepted path of cut `c`, the contract's
valuation, carried across `paired_results`, is coherent with the walk's start state, with the
entry CSRs. -/
theorem inv0_tgt {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat} {σs : State World}
    {σt : BeamcProofs.Sim.MachEv.State World} (hC : CutContract X entryCsr pin c σs σt)
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (hci : ci.val = c) (ht : TgtAt X pi ci ar0 w0 0 y psT lits)
    (fa : Facts y.1)
    (asp : ∀ {Zn : BeamcProofs.CertCheck.Region.Zones} {ar4 : BeamcCore.Opt.ssa_sym.sym.Arena}
      {st : certcheck_mach.MState} {ps : certcheck_mach.path_check.P} {E : WEnv} {ρ : Nat → BitVec 64}
      {φ : Nat → FlagState},
      certcheck_mach.path_check.apply_src_projs ar4 st ps ssa_sym.sym.NONE = ok (y.1, y.2.1, psT) →
      CohAtE Zn (Reads.ofState σt.m) lits (ar4, st) E ρ φ →
      CohAtE Zn (Reads.ofState σt.m) lits (y.1, y.2.1) E ρ φ)
    (hsrcMust : ∀ Zn Ew ρ st stM ar3 ar4,
      BeamcProofs.CertCheck.SrcMustFacts.srcMustStep ar4 X.f X.cert ci st = ok stM →
      BeamcProofs.CertCheck.Region.RegionFacts Zn Ew ρ st →
      BeamcProofs.CertCheck.LiveWalk.Cov Ew.live ar3 st →
      BeamcProofs.CertCheck.Region.RegionFacts Zn Ew ρ stM ∧
      BeamcProofs.CertCheck.LiveWalk.Cov Ew.live ar3 stM) :
    ∃ (Zn : BeamcProofs.CertCheck.Region.Zones) (Ew : WEnv) (ρ : Nat → BitVec 64)
      (φ : Nat → FlagState),
      CohAtE Zn (Reads.ofState σt.m) lits (y.1, y.2.1) Ew ρ φ ∧
      Ew.csr = (fun r => some (entryCsr r)) := by
  unfold TgtAt at ht
  obtain ⟨_, _, _, w1, ar3, st, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q0, hsr, hal, hpr, _, hsm, _, _, hasp, hw⟩ := ht
  obtain ⟨rfl, rfl, -⟩ := WalkRun.zero hw.2 rfl
  have hmf := BeamcProofs.CertCheck.SrcMustFacts.srcMustStep_frame hsm
  have g := paired_results_grow hpr
  obtain ⟨p4s, o4s, -, -⟩ := apply_src_projs_fields hasp
  have fa4 : Facts ar4 :=
    facts_back' (a := (ar4, st)) (b := (ar4s, st2s)) ⟨p4s, o4s⟩ fa
  have fa3 : Facts ar3 :=
    facts_back' (a := (ar3, st)) (b := (ar4, st)) ⟨g.1, g.2⟩ fa4
  obtain ⟨-, -, -, -, -, -, -, -, -, hstart⟩ := hC
  subst hci
  obtain ⟨Zn, Es, Ew, ρ, φ, hco, -, -, -, -, -, -, hcsr, -, -, -, hlb, -⟩ :=
    hstart ar0 w0 w1 ar3 st env rd lits hsr fa3
  have hcoM : CohAtE Zn (Reads.ofState σt.m) lits (ar3, stM) Ew ρ φ := by
    obtain ⟨hregM, hcovM⟩ := hsrcMust Zn Ew ρ st stM ar3 ar4 hsm hco.2.2.2.2.1.region hco.2.2.2.2.2.2.1
    unfold BeamcProofs.CertCheck.SrcMustFacts.OnlyFactsChanged at hmf
    have hregs : stM.regs = st.regs := by rw [hmf]
    have hflags : stM.flags = st.flags := by rw [hmf]
    have hmem : stM.mem = st.mem := by rw [hmf]
    have hepoch : stM.epoch = st.epoch := by rw [hmf]
    have hmemf : stM.mem_facts = st.mem_facts := by rw [hmf]
    have hroom : stM.room = st.room := by rw [hmf]
    have hheap0 : stM.heap0 = st.heap0 := by rw [hmf]
    have hterms : stM.terms = st.terms := by rw [hmf]
    have hcs : stM.ctx_slots = st.ctx_slots := by rw [hmf]
    have hba' : BeamcProofs.CertCheck.SubstState.Below (ar3, stM) := by
      refine ⟨by rw [hregs]; exact hco.1.1,
        fun r x hx => hco.1.2.1 r x (by unfold RegHolds at *; rwa [hregs] at hx),
        by rw [hflags]; exact hco.1.2.2⟩
    have hbm' := fun e he => hco.2.1 e (by rwa [← hmem])
    have hrb' : BeamcProofs.CertCheck.Region.RegionBelow stM ar3.nodes.val.length := by
      have h := hco.2.2.1; unfold BeamcProofs.CertCheck.Region.RegionBelow at *
      rwa [hroom, hheap0, hterms, hcs]
    have hhm' : HoldsM ρ φ Ew stM (Reads.ofState σt.m) :=
      ⟨fun r x hx => hco.2.2.2.2.1.hm.regs r x (by unfold RegHolds at *; rwa [hregs] at hx),
        fun hf => by rw [hflags]; exact hco.2.2.2.2.1.hm.flags (by rwa [← hflags]),
        by rw [hepoch, hmem]; exact hco.2.2.2.2.1.hm.mem,
        by rw [hmemf, hmem, hepoch]; exact hco.2.2.2.2.1.hm.facts,
        by rw [hepoch]; exact hco.2.2.2.2.1.hm.view⟩
    have hmem8' : ∀ x ∈ stM.mem.val, x.2.1 = 8#u8 := by
      rw [hmem]; exact hco.2.2.2.2.1.mem8
    exact ⟨hba', hbm', hrb', hco.2.2.2.1,
      ⟨hco.2.2.2.2.1.pv, hco.2.2.2.2.1.fv, hhm', hco.2.2.2.2.1.noOvf, hco.2.2.2.2.1.small, hmem8', hregM,
        by rw [hmem]; exact hco.2.2.2.2.1.memSpCtx⟩,
      hco.2.2.2.2.2.1, hcovM, hco.2.2.2.2.2.2.2.1, hco.2.2.2.2.2.2.2.2⟩
  obtain ⟨E', ρ', φ', hco', -, -, hcsr', -⟩ := cohAtE_grow _ hcoM ⟨g.1, g.2⟩ fa4 hlb
  refine ⟨Zn, E', ρ', φ', asp hasp hco', ?_⟩
  funext r
  exact hcsr' r (entryCsr r) (by rw [hcsr])

/-- The src walk's starting environment (`resize … NONE`) binds nothing. -/
theorem resize_none {n : Std.Usize} {v : alloc.vec.Vec Std.U32}
    (h : alloc.vec.Vec.resize core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) n
      ssa_sym.sym.NONE = ok v) :
    ∀ i ∈ v.val, i = ssa_sym.sym.NONE := by
  have spec := alloc.vec.Vec.resize_spec core.clone.CloneU32 (alloc.vec.Vec.new Std.U32) n
    ssa_sym.sym.NONE rfl
  rw [h] at spec
  have content : v.val = List.replicate n.val ssa_sym.sym.NONE := by
    simpa [List.resize] using (WP.spec_ok v).mp spec
  intro i hi
  rw [content] at hi
  exact List.eq_of_mem_replicate hi

/-- **With nothing bound, `EnvDenote` does not depend on the arena**: its bound-value and lane
clauses are vacuous. -/
theorem envDenote_unbound {ar ar' : BeamcProofs.SsaSym.Arena} {E : BeamcProofs.SsaSym.Env}
    {f : BeamcCore.Opt.ssa.SsaFunction} {entry : List BeamcCore.Opt.ssa.ValId}
    {ps : certcheck_mach.path_check.P} {regs : RegFile} {pos : Nat × Nat}
    (env : BeamcProofs.SsaSym.Ext.EnvDenote ar E f entry ps regs pos)
    (hn : ∀ i ∈ ps.env.val, i = ssa_sym.sym.NONE) :
    BeamcProofs.SsaSym.Ext.EnvDenote ar' E f entry ps regs pos := by
  have none : ∀ (v : BeamcCore.Opt.ssa.ValId) (i : Nat),
      (BeamcProofs.SsaSym.Ext.envOf ps)[v.val]? = some i → i = BeamcProofs.SsaSym.NONE := by
    intro v i hv
    unfold BeamcProofs.SsaSym.Ext.envOf at hv
    rw [List.getElem?_map] at hv
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hv
    rw [hn x (List.mem_of_getElem? hx)]
    exact BeamcProofs.SsaSym.Ext.none_val
  exact ⟨fun v i hv ne => absurd (none v i hv) ne, env.2.1, env.2.2.1,
    fun v i hv ne => absurd (none v i hv) ne, fun v i hv ne => absurd (none v i hv) ne⟩

/-- **`StartOb`, src side** (no `ValLink` yet: P1 12-15 13:15, `valNode` becomes a run-global
`V`): the src walk of an accepted path of cut `c` starts at the sync point `0` of the cut's block,
with the contract's src facts. Premises: `startFacts` (the preamble's arena satisfies `Facts`,
from acceptance) and `srcStartBlock` (R3 #1707: the src walk starts at the cut's block). -/
theorem inv0_src {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat} {σs : State World}
    {σt : BeamcProofs.Sim.MachEv.State World} (hC : CutContract X entryCsr pin c σs σt)
    {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64}
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hci : ci.val = c) (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0)
    (startFacts : ∀ w1 ar st env rd lits,
      StartRun X.f X.cert X.abi X.bifs c ar0 w0 w1 ar st env rd lits → Facts ar)
    (srcStartBlock : ∀ (hpc : pi.val < X.cert.cut.paths.val.length) b,
      X.cert.cut.paths.val[pi.val].f_blocks.val[0]? = some b → b.val = cutBlock X c) :
    ∃ (Es : BeamcProofs.SsaSym.Env),
      SrcSync X pi (cutBlock X c) arS0 psS0 wS0 (cutBlock X c) 0 arS0 psS0 ∧
      psS0.next_pair.val = 0 ∧
      σs.currentModule = X.m ∧ σs.frame.point.pc = blockPc X.f X.base (cutBlock X c) + 0 ∧
      BeamcProofs.SsaSym.Ext.EnvDenote (absArena arS0) Es X.f X.entry psS0 σs.frame.regs
        (cutBlock X c, 0) ∧
      EnvTyped X.f Es ∧ Es.literal = X.link.literal ∧ X.SrcNames Es ∧
      BeamcProofs.Opt.Extracted.Sroa.PReach X.f (cutBlock X c, 0) ∧
      BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σs := by
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, stM, env, rd, lits, ar4, br, bf, trs, sp, ar4s, st2s, ps0, ar5, st3, ps, cur, tend, mem,
    ar6, st4, heap, st5, heap0, st0, st6, room, al, hsr, hal, hpr, htrs, hsm, hbf, hsp, hasp, ⟨smf, hsmf0, hloop⟩, hmem, hh1, hst0, hh2, hrm,
    rfl, rfl⟩ := hs
  have hps0 : ps0.env = env ∧ ps0.readable = rd ∧ ps0.next_pair = 0#usize := by
    unfold certcheck_mach.path_check.apply_src_projs at hasp
    obtain ⟨⟨_, _, _⟩, -, hasp⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp hasp
    have e := Result.ok_injective hasp
    simp only [Prod.mk.injEq] at e
    obtain ⟨-, -, rfl⟩ := e
    exact ⟨rfl, rfl, rfl⟩
  subst hci
  obtain ⟨-, hmod, hpcσ, -, -, hreach, hsafe, -, -, hstart⟩ := hC
  obtain ⟨-, Es, Ew, ρ, φ, -, -, henv, htyped, hlit, hnames, -, -⟩ :=
    hstart ar0 w0 w1 ar3 st env rd lits hsr (startFacts w1 ar3 st env rd lits hsr)
  obtain ⟨n, stp, e, q', -, hw⟩ := path_loop1_walk hloop
  obtain ⟨kenv, krd, knp, -⟩ := WalkRun.keep hw
  have kenv' : ps.env = env := kenv.trans hps0.1
  have krd' : ps.readable = rd := krd.trans hps0.2.1
  have knp' : ps.next_pair = 0#usize := knp.trans hps0.2.2
  have henvr := CutWalk.StartRun.env_eq hsr
  have hnone : ∀ i ∈ env.val, i = ssa_sym.sym.NONE := resize_none henvr
  refine ⟨Es, .inl ⟨hpc, hpx, ?_⟩, ?_, hmod, by simpa using hpcσ, ?_, htyped, hlit, hnames, hreach, hsafe⟩
  · rcases hfb : X.cert.cut.paths.val[pi.val].f_blocks.val with _ | ⟨b, rest⟩
    · exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
    · refine .inr ⟨arS0, _, wS0, _, 0#usize, .refl, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      have hb := srcStartBlock hpc b (by rw [hfb]; rfl)
      simp [hb]
  · simp only
    rw [knp']
    rfl
  · have e0 := henv { ps with epoch := st3.epoch, mem := mem, heap := heap, heap0 := heap0, room := room,
                              moved := st3.moved, past := st3.past }
      (by simp only; exact kenv') (by simp only; exact krd')
    refine envDenote_unbound e0 ?_
    simp only
    rw [kenv']
    exact hnone

end BeamcProofs.CertCheck.CutWalk
