import BeamcProofs.CertCheck.CutStartOb
import BeamcProofs.CertCheck.WalkPrefix

/-!
# `Inv` at index 0 (`StartOb`)

At the start of every accepted path of cut `c`, the contract gives both sides of the cut walk
invariant from one preamble run: the tgt valuation (`inv0_tgt`'s `cohAtE_grow` across
`paired_results`), the src walk's sync point 0 (`inv0_src`), and the link between them
(`ValLink`): the preamble's value nodes keep their meaning in the src walk's arena, which
extends the tgt walk's (`walkRun_grow`).

`Facts y.1` (the tgt walk's arena at the index) is an antecedent of `Inv` itself, as in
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
  obtain ⟨a0, arA, ea, e2⟩ := e2
  obtain ⟨a0', arA', ea', e2'⟩ := e2'
  rw [ea] at ea'
  simp only [Result.ok.injEq, Prod.mk.injEq] at ea'
  obtain ⟨rfl, rfl⟩ := ea'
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

/-- **The start's `CohAtW` from the contract's `CohAtE`** (`inv0`'s `lift`), asked only where `inv0`
is: at the walk state `y` of an accepted path of cut `c` at index 0 (`TgtAt`: the preamble's
`StartRun`, then `paired_results`), with its arena's `Facts` and `PendFree`. The start's walk record
`psT` has every paired result pending; each is pinned to its prophecy word `pw pi`. -/
def StartLiftOb (X : CutCtx World) (entryCsr : Nat → BitVec 64) (pin : EntryPin) (c : Nat)
    (cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory)
    (ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory)
    (pw : Std.Usize → Nat → Option (BitVec 64)) (σt : BeamcProofs.Sim.MachEv.State World) : Prop :=
  ∀ (pi ci : Std.Usize) ar0 w0 (y : BeamcProofs.RouteB.Checker.Walk.WState) psT lits,
    ci.val = c → Accepted X pi ci ar0 w0 → TgtAt X pi ci ar0 w0 0 y psT lits → Facts y.1 →
    BeamcProofs.CertCheck.PendPin.PendFree psT lits (y.1, y.2.1) →
    ∀ (Zn : BeamcProofs.CertCheck.Region.Zones) (E : WEnv) ρ φ,
      CohAtE Zn (Reads.ofState σt.m) lits (y.1, y.2.1) E ρ φ →
      E.csr = (fun r => some (entryCsr r)) → E.spEntry = pin.sp → E.ctx = pin.ctx → X.syms.Of E →
      E.view.Le (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) →
      ∃ npin, BeamcProofs.CertCheck.Walk.CohAtW Zn (Reads.ofState σt.m)
        (BeamcProofs.Sim.MachEv.heapView X.arch X.prog σt) (cm pi) (ma pi) E.valNode npin lits
        entryCsr pin.sp pin.ctx X.syms (y.1, y.2.1) ∧
        BeamcProofs.CertCheck.PendPin.PendPinned (pw pi) y.1 psT npin

/-- **`Inv` at index 0** (`StartOb`). -/
theorem inv0 {X : CutCtx World} {entryCsr : Nat → BitVec 64} {pin : EntryPin} {c : Nat} {π : Nat → Nat}
    {cm : Std.Usize → Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Std.Usize → Nat → Option BeamcProofs.Sim.Memory}
    {pw : Std.Usize → Nat → Option (BitVec 64)} {W : SegCalls}
    {σs : State World} {σt : BeamcProofs.Sim.MachEv.State World}
    (hC : CutContract X entryCsr pin c σs σt) (R : Reads) (gcG : GcGrows)
    (srcStartBlock : ∀ (pi ci : Std.Usize) ar0 w0 (hpc : pi.val < X.cert.cut.paths.val.length),
      ci.val = c → Accepted X pi ci ar0 w0 → ∀ b,
      X.cert.cut.paths.val[pi.val].f_blocks.val[0]? = some b → b.val = cutBlock X c)
    -- the start's `CohAtW` from the contract's `CohAtE` (`StartInv.startLift_of`)
    (lift : StartLiftOb X entryCsr pin c cm ma pw σt)
    -- the machine position at the cut (`TgtPc` at index 0; SEGPROD, P4)
    (tpc : ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
      TgtAt X pi ci ar0 w0 0 y psT lits → TgtPc X W pin ci σt y)
    -- no node of the start's walk state nor literal reaches a pending result (`PendFree`, LV's
    -- `pendFree_start`: a parameter is no paired result, the start's literals are live-in)
    (pf0 : ∀ pi ci ar0 w0 y psT lits, ci.val = c → Accepted X pi ci ar0 w0 →
      TgtAt X pi ci ar0 w0 0 y psT lits → BeamcProofs.CertCheck.PendPin.PendFree psT lits (y.1, y.2.1)) :
    Inv X entryCsr pin cm ma pw W c π 0 σs σt := by
  intro pi ci ar0 w0 tr hci hacc _ _ _ y psT lits ht fa _
  have htpc := tpc pi ci ar0 w0 y psT lits hci hacc ht
  have hpf := pf0 pi ci ar0 w0 y psT lits hci hacc ht
  have hsb := fun hpc => srcStartBlock pi ci ar0 w0 hpc hci hacc
  have lift' := lift pi ci ar0 w0 y psT lits hci hacc ht fa hpf
  unfold TgtAt at ht
  obtain ⟨hpc, hpx, hsg, w1, ar3, st, env, rd, ar4, br, bf, tr, al, hsr, hal, hpr, htr, hbf, hw⟩ := ht
  obtain ⟨rfl, rfl⟩ := WalkRun.zero hw rfl
  have g := paired_results_grow hpr
  have fa3 : Facts ar3 :=
    facts_back' (a := (ar3, st)) (b := (ar4, st)) ⟨g.1, g.2⟩ fa
  obtain ⟨-, hmod, hpcσ, -, -, hreach, hsafe, hview, hstart⟩ := hC
  subst hci
  obtain ⟨Zn, Es, Ew, ρ, φ, hco, henv, htyped, hlit, hnames, hlink, hcsr, hsp, hctx, hvw, hlb, hvn, hsy⟩ :=
    hstart ar0 w0 w1 ar3 st env rd lits hsr fa3
  obtain ⟨E', ρ', φ', hco', -, hval, hcsr', hsp', hctx', hvw', hks⟩ := cohAtE_grow _ hco ⟨g.1, g.2⟩ fa hlb
  have hcsrE : E'.csr = fun r => some (entryCsr r) := by
    funext r
    exact hcsr' r (entryCsr r) (by rw [hcsr])
  obtain ⟨npin, hcoF, hpp⟩ := lift' Zn E' ρ' φ' hco' hcsrE (hsp'.trans hsp)
    (hctx'.trans hctx)
    (BeamcProofs.CertCheck.Walk.frameStable_syms X.syms Ew E' ⟨hsp', hctx', hcsr', hks⟩ hsy) (by rw [hvw', hvw]; exact hview)
  refine ⟨Zn, E'.valNode, npin, (by rw [seen_zero (by first | rfl | simp)]; exact hcoF), hpp, hpf, ?_, htpc⟩
  intro arS0 psS0 wS0 hs
  obtain ⟨hpc', hpx', hsg', w1', ar3', st', env', rd', lits', ar4', br', bf', tr', ar5, st3, ps, cur,
    tend, mem, ar6, st4, heap, st5, heap0, st0, st6, room, al', hsr', hal', hpr', htr', hbf', hloop, hmem, hh1,
    hst0, hh2, hrm, rfl, rfl⟩ := hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := startRun_det hsr' hsr
  obtain rfl := AliveRun.det hal hal'
  rw [hpr] at hpr'
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
  obtain ⟨rfl, rfl⟩ := hpr'
  rw [htr] at htr'; obtain rfl := Result.ok_injective htr'
  rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
  obtain ⟨n, stp, e, -, hw2⟩ := path_loop1_walk hloop
  obtain ⟨kenv, krd, knp⟩ := WalkRun.keep hw2
  have g45 := walkRun_grow R gcG (barGrows gcG) hw2 (.inr (fun k hk => by cases hk))
  have pre : ar3.nodes.val <+: arS0.nodes.val :=
    g.1.trans (g45.1.trans (heapRead_prefix hh1))
  have henvr := CutWalk.StartRun.env_eq hsr
  have hnone : ∀ i ∈ env.val, i = ssa_sym.sym.NONE := resize_none henvr
  refine ⟨cutBlock X ci.val, 0, arS0,
    { ps with epoch := st3.epoch, mem := mem, heap := heap, heap0 := heap0, room := room }, Es, ⟨hpc, hpx, ?_⟩, ?_, hmod, by simpa using hpcσ, ?_,
    htyped, hlit, hnames, ?_, hreach, hsafe⟩
  · rcases hfb : X.cert.cut.paths.val[pi.val].f_blocks.val with _ | ⟨b, rest⟩
    · exact .inl ⟨rfl, rfl, rfl, rfl, rfl⟩
    · refine .inr ⟨arS0, _, wS0, _, 0#usize, .refl, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
      have hb := hsb hpc b (by rw [hfb]; rfl)
      simp [hb]
  · simp only
    rw [knp]
    rfl
  · have e0 := henv { ps with epoch := st3.epoch, mem := mem, heap := heap, heap0 := heap0, room := room }
      (by simp only; exact kenv) (by simp only; exact krd)
    refine envDenote_unbound e0 ?_
    simp only
    rw [kenv]
    exact hnone
  · -- the link: a value node of the walk's start is a preamble node (`hvn`), whose meaning the
    -- contract gives on `ar3` (`hlink`) and the src arena keeps (`denote_prefix`)
    intro i t v _ hv
    rw [hval] at hv
    have hi3 : i < ar3.nodes.val.length := by
      by_contra hn
      rw [hvn i (by omega)] at hv
      cases hv
    have l3 := hlink i t v hi3 hv
    have preA : absArena ar3 <+: absArena arS0 := by unfold absArena; exact pre.map _
    rw [BeamcProofs.SsaSym.denote_prefix Es preA i (by simpa [absArena] using hi3)]
    exact l3

end BeamcProofs.CertCheck.CutWalk
