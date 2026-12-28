import BeamcProofs.CertCheck.PathExit
import BeamcProofs.CertCheck.NoNewValue
import BeamcProofs.CertCheck.HeapRegFrom
import BeamcProofs.CertCheck.EpochVal
import BeamcProofs.CertCheck.ApplyGcMem
import BeamcProofs.CertCheck.CsrHomesOk
import BeamcProofs.CertCheck.WalkGcStep
import BeamcProofs.RouteB.Checker.SideOf
import BeamcProofs.RouteB.Checker.AllocWord
import BeamcProofs.RouteB.Checker.WexpandRows

/-!
# The words of a path's end (CUT-P-ENDS; LV)

At the target step that raises the walk's `End` the end checks (`exit_ok`, `raise_ok`) compare word nodes in the arena
the src walk ends in. This file gives those nodes their words at the machine state the walk stands at:

* `src_end_st`: the src walk starts from the target walk's state once `path` has read the heap register (`EndRead`),
  and no value node is interned up to there;
* `src_walk_held`: the src walk keeps what `path` handed it (`Held`);
* `coh_end_st`: the walk's coherence, moved through the end's operands and that read;
* `end_val`: one valuation of the end checks' arena, with what `ExitWords.exit_ok_sound` / `raise_ok_sound` ask
  (`EndVal`), `AllocWordSound` included.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CutWalk

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.Walk (Facts CohAtP FrameStable Pinned chain_resolveEnd)
open BeamcProofs.CertCheck.Extend (NoNewVal)
open BeamcProofs.CertCheck.WalkRecord (rtg_rest rtg_of_walkRun end_stuck)
open BeamcProofs.CertCheck.YoungBelowHeap0
open BeamcProofs.RouteB.Checker.MachInv (wArena PathVal applyWrites RegHolds)
open BeamcProofs.RouteB.Checker.ArenaFrame (Fr)
open BeamcProofs.RouteB.Cut.Word
open BeamcProofs.RouteB.Cut.Wexpand (WexpandSideAt SrcFreshNone)
open BeamcProofs.RouteB.Checker.ExitWords (AllocWordSound WSide)
open BeamcProofs.SsaSym (Env EnvTyped valLane denote)
open BeamcProofs.SsaSym.W
open BeamcProofs.SsaSym.Ext (absArena Log Held)
open BeamcProofs.RouteB.Checker.Rule6Args (MovedIsSound)

variable {World : Type}

/-! ## The state the src walk starts from -/

/-- **`path`'s read of the heap register** at the target walk's last state `(ar, st)`: the src walk's start arena
`arS0`, the state `st4` after the read, and the record's heap words and room. -/
structure EndRead (hreg : Std.U32) (ar : BeamcCore.Opt.ssa_sym.sym.Arena) (st : certcheck_mach.MState)
    (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (st4 : certcheck_mach.MState) (psS0 : certcheck_mach.path_check.P) :
    Prop where
  read : (hreg = ssa_sym.sym.NONE ∧ arS0 = ar ∧ st4 = st) ∨
    (hreg ≠ ssa_sym.sym.NONE ∧ certcheck_mach.reg_get ar st hreg = ok (psS0.heap, arS0, st4))
  heap : psS0.heap0 ≠ ssa_sym.sym.NONE → hreg ≠ ssa_sym.sym.NONE ∧ psS0.heap0 = st4.heap0 ∧
    psS0.room = st4.room ∧ st4.room > 0#i64 ∧ RegHolds st4 hreg.val psS0.heap.val

/-- The read moves the state by a `SStep`. -/
theorem EndRead.step {hreg : Std.U32} {ar arS0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st4 : certcheck_mach.MState} {psS0 : certcheck_mach.path_check.P} (h : EndRead hreg ar st arS0 st4 psS0) :
    BeamcProofs.CertCheck.SubstState.SStep (ar, st) (arS0, st4) := by
  rcases h.read with ⟨-, rfl, rfl⟩ | ⟨-, h⟩
  · exact BeamcProofs.CertCheck.SubstState.sstep_refl _
  · exact BeamcProofs.CertCheck.WalkGcStep.sstep_regGet h

theorem endRead_of {hreg : Std.U32} {ar arS0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st4 st5 st6 : certcheck_mach.MState} {psS0 : certcheck_mach.path_check.P}
    (h1 : (if hreg = ssa_sym.sym.NONE then Result.ok (ar, st, ssa_sym.sym.NONE)
      else do
        let (i8, ar8, st5) ← certcheck_mach.reg_get ar st hreg
        Result.ok (ar8, st5, i8)) = Result.ok (arS0, st4, psS0.heap))
    (h2 : (if hreg = ssa_sym.sym.NONE then Result.ok (st4, ssa_sym.sym.NONE)
      else do
        let i7 ← if st4.room <= 0#i64 then Result.ok ssa_sym.sym.NONE else Result.ok st4.heap0
        Result.ok (st4, i7)) = Result.ok (st5, psS0.heap0))
    (h3 : (if psS0.heap0 = ssa_sym.sym.NONE then Result.ok (st5, 0#i64) else Result.ok (st5, st5.room)) =
      Result.ok (st6, psS0.room)) : EndRead hreg ar st arS0 st4 psS0 := by
  by_cases hn : hreg = ssa_sym.sym.NONE
  · rw [if_pos hn] at h1 h2
    have e1 := Result.ok_injective h1
    have e2 := Result.ok_injective h2
    simp only [Prod.mk.injEq] at e1 e2
    exact ⟨.inl ⟨hn, e1.1.symm, e1.2.1.symm⟩, fun h => absurd e2.2.symm h⟩
  rw [if_neg hn] at h1 h2
  obtain ⟨⟨i8, ar8, st8⟩, hg, h1⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h1
  have e1 := Result.ok_injective h1
  simp only [Prod.mk.injEq] at e1
  obtain ⟨rfl, rfl, e1⟩ := e1
  subst e1
  refine ⟨.inr ⟨hn, hg⟩, fun h => ?_⟩
  obtain ⟨i7, h7, h2⟩ := (BeamcProofs.Ssa.bind_eq_ok _ _ _).mp h2
  have e2 := Result.ok_injective h2
  simp only [Prod.mk.injEq] at e2
  obtain ⟨rfl, e2⟩ := e2
  rw [if_neg h] at h3
  have e3 := Result.ok_injective h3
  simp only [Prod.mk.injEq] at e3
  by_cases hr : st8.room <= 0#i64
  · rw [if_pos hr] at h7
    exact absurd (e2.symm.trans (Result.ok_injective h7).symm) h
  rw [if_neg hr] at h7
  refine ⟨hn, e2.symm.trans (Result.ok_injective h7).symm, e3.2.symm, ?_,
    (BeamcProofs.CertCheck.Rebuild.reg_get_holds hg).2⟩
  have : ¬ (st8.room.val ≤ (0#i64 : Std.I64).val) := hr
  show (0#i64 : Std.I64).val < st8.room.val
  omega

/-- **The src walk starts where the target walk stopped**: `SrcStart`'s arena and record are the target walk's last
state once `path` has read the heap register, with its epoch, writes and names; and the target step that raises the `End`
interns no value node. -/
theorem src_end_st (R : Reads) (gcG : GcGrows) {X : CutCtx World} {pi ci : Std.Usize}
    {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena} {w0 : Std.U64} {i : Nat}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {psT : certcheck_mach.path_check.P}
    {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena} {psS0 : certcheck_mach.path_check.P} {wS0 : Std.U64}
    (hs : SrcStart X pi ci ar0 w0 arS0 psS0 wS0) (hpc : pi.val < X.cert.cut.paths.val.length)
    (hsg : ci.val < X.segs.val.length) {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter X.segs.val[ci.val]
      (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y (ar, st, cur, .End stp e, false)) :
    ∃ st4, EndRead X.abi.heap_reg ar st arS0 st4 psS0 ∧ psS0.epoch = st.epoch ∧ psS0.mem.val = st.mem.val ∧
      y.1.nodes.val <+: ar.nodes.val ∧ NoNewVal (wArena y.1) (wArena ar) ∧ psS0.moved = st.moved := by
  have prey : y.1.nodes.val <+: ar.nodes.val :=
    rtg_grow R gcG (b := ((ar, st, cur, certcheck_mach.Ev.End stp e, false), psT))
      (Relation.ReflTransGen.single (.iter (ps := psT) hi)) (.inr fun _ h => by cases h)
  have hy := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  unfold TgtAt at ht
  obtain ⟨_, hpx, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, tr, sp, ar4s, st2s, ps0, al, hsr, hal, hpr, htr, hsm, hbf, hsp, hasp, hw⟩ := ht
  obtain ⟨_, hpx', _, w1', ar3', st0', stM', env', rd', lits', ar4', br', bf', tr', sp', ar4s', st2s', ps0', ar5, st3, ps, cur',
    tend, mem, ar6, st4, heap, st5, heap0, st0n, st6, room, al', hsr', hal', hpr', htr', hsm', hbf', hsp', hasp', hloop, hmem, hh1,
    -, hh2, hrm, rfl, rfl⟩ := hs
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := startRun_det hsr' hsr
  obtain rfl := AliveRun.det hal hal'
  rw [hpr] at hpr'
  simp only [Result.ok.injEq, Prod.mk.injEq, Option.some.injEq] at hpr'
  obtain ⟨rfl, rfl⟩ := hpr'
  rw [htr] at htr'; obtain rfl := Result.ok_injective htr'
  rw [hsm] at hsm'; obtain rfl := Result.ok_injective hsm'
  rw [hbf] at hbf'; obtain rfl := Result.ok_injective hbf'
  rw [hsp] at hsp'; obtain rfl := Result.ok_injective hsp'
  rw [hasp] at hasp'
  have easp := Result.ok_injective hasp'
  simp only [Prod.mk.injEq] at easp
  obtain ⟨rfl, rfl, rfl⟩ := easp
  obtain ⟨n, stp', e', -, hw2⟩ := path_loop1_walk hloop
  have rest := rtg_rest ((rtg_of_walkRun hw).tail (.iter hi)) (rtg_of_walkRun hw2) end_stuck
  rcases Relation.ReflTransGen.cases_head rest with h | ⟨d, h, -⟩
  swap
  · exact absurd h (end_stuck d)
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, -⟩, rfl⟩ := h
  have g0 := (walkRun_grow R gcG (barGrows gcG) hw (.inl hy)).1
  exact ⟨st4, endRead_of hh1 hh2 hrm, rfl, BeamcProofs.CertCheck.ApplyGcSpec.clone_val hmem, prey,
    (BeamcProofs.CertCheck.NoNewValue.path_loop1_noNew R hloop).2.right
      (BeamcProofs.CertCheck.Coh.wArena_prefix g0).length_le, rfl⟩

/-- **The src walk keeps what `path` handed it.** -/
theorem src_walk_held {ar ar' : BeamcCore.Opt.ssa_sym.sym.Arena} {f : BeamcCore.Opt.ssa.SsaFunction}
    {cert : BeamcCore.Opt.certfmt.Cert} {ci : Std.Usize} {px : BeamcCore.Opt.certfmt.PathExt}
    {pc : BeamcCore.Opt.opt_verify.cut.PathCert} {ps ps' : certcheck_mach.path_check.P} {w w' : Std.U64}
    {fo : certcheck_mach.path_check.SrcOut}
    (h : certcheck_mach.path_check.src_walk ar f cert ci px pc ps w = ok (fo, ar', ps', w'))
    (nb : ∀ e, fo ≠ .Bad e) : Held ps' = Held ps := by
  by_cases he : pc.f_blocks.val = []
  · rw [src_walk_empty_ps h he]
  · obtain ⟨bi, going, ch, -⟩ := src_walk_trace h nb he
    exact (walk_cursors ch nb).1

/-! ## The walk's coherence at the end -/

/-- **Coherence at the src walk's start.** Resolving the end's operands and reading the heap register keep the walk's
coherence: neither interns a value node, and a register read again is a new `Fresh` node or the one held. -/
theorem coh_end_st (R : Reads) {s : opt_verify.seg.Segment} {ch : Slice Std.U32}
    {y : BeamcProofs.RouteB.Checker.Walk.WState} {ar arS0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st4 : certcheck_mach.MState} {cur : certcheck_mach.Cursor} {stp : Std.U32} {e : opt_verify.seg.SegEnd}
    (hi : BeamcProofs.RouteB.Checker.Walk.Iter s ch y (ar, st, cur, .End stp e, false))
    {hreg : Std.U32} {psS0 : certcheck_mach.path_check.P} (er : EndRead hreg ar st arS0 st4 psS0)
    (fa : Facts arS0) (nn : NoNewVal (wArena y.1) (wArena ar))
    {P : WEnv → Prop} (hP : FrameStable P) {Zn : BeamcProofs.CertCheck.Region.Zones}
    {hv : BeamcProofs.Sim.HeapView} {cm : Nat → Nat → Option BeamcProofs.Sim.Memory}
    {ma : Nat → Option BeamcProofs.Sim.Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)} {lits : certcheck_word.Lits}
    (coh : CohAtP P Zn R hv cm ma vn npin lits (y.1, y.2.1)) :
    CohAtP P Zn R hv cm ma vn npin lits (ar, st) ∧ CohAtP P Zn R hv cm ma vn npin lits (arS0, st4) ∧
      BeamcProofs.CertCheck.Coh.Step (y.1, y.2.1) (arS0, st4) := by
  have ss := er.step
  have faA : Facts ar := BeamcProofs.CertCheck.Walk.facts_back ss.1 fa
  have hr := BeamcProofs.RouteB.Checker.Walk.iter_running hi
  obtain ⟨ary, sty, cury, evy, ry⟩ := y
  simp only at hr coh nn ⊢
  subst hr
  unfold BeamcProofs.RouteB.Checker.Walk.Iter at hi
  obtain ⟨-, -, -, e0, -, hres⟩ := BeamcProofs.CertCheck.CutEndLabel.body_end hi rfl
  have c := chain_resolveEnd (lits := lits) R hres
  have c1 := c.2.2 faA nn hP coh
  refine ⟨c1, ?_, BeamcProofs.CertCheck.Coh.step_trans _ _ _ c.1 ss.1⟩
  rcases er.read with ⟨-, rfl, rfl⟩ | ⟨-, hg⟩
  · exact c1
  refine BeamcProofs.CertCheck.ApplyGcMem.cohAtP_sstep hP R ss c1 fa ?_
  rcases (BeamcProofs.CertCheck.RegFile.reg_get_spec c1.1.1 hg).2 with ⟨rfl, -, -⟩ | ⟨hf, -, -, -⟩
  · exact BeamcProofs.CertCheck.NoNewValue.noNewVal_refl _
  obtain ⟨-, hnodes⟩ := BeamcProofs.CertCheck.SubstState.fresh_node hf fa.2.2.1
  intro i w hl hw
  unfold wArena at hl hw
  rw [List.length_map] at hl
  rw [hnodes, List.map_append, List.getElem?_append_right (by simpa using hl)] at hw
  simp only [List.length_map, List.map_cons, List.map_nil] at hw
  rw [List.getElem?_singleton] at hw
  split at hw
  · cases hw; rfl
  · cases hw

/-! ## The end checks' valuation -/

/-- `alloc_word` gives no word in an epoch without an allocation base, heap register or room. -/
theorem alloc_word_heap0 {ar a1 : BeamcCore.Opt.ssa_sym.sym.Arena} {ps : certcheck_mach.path_check.P}
    {v d w : Std.U32} {work work1 : Std.U64}
    (run : certcheck_mach.path_check.alloc_word ar ps v d work = ok (w, a1, work1))
    (ne : w ≠ ssa_sym.sym.NONE) : ps.heap0 ≠ ssa_sym.sym.NONE := by
  have none_of : ∀ {b : BeamcCore.Opt.ssa_sym.sym.Arena} {c : Std.U64},
      ok (ssa_sym.sym.NONE, b, c) = ok (w, a1, work1) → False :=
    fun h => ne (by have e := Result.ok_injective h; simp only [Prod.mk.injEq] at e; exact e.1.symm)
  intro h3
  unfold certcheck_mach.path_check.alloc_word at run
  by_cases h1 : d > 64#u32
  · rw [if_pos h1] at run; exact none_of run
  rw [if_neg h1] at run
  by_cases h2 : ps.heap = ssa_sym.sym.NONE
  · rw [if_pos h2] at run; exact none_of run
  rw [if_neg h2, if_pos h3] at run
  exact none_of run

/-- **What the end checks' words mean** at a path's end: a valuation `(E, ρ)` of the arena `arF` they were made in,
with the src walk's last record `psE`, at the machine's reads `RT` and heap view `hv`. `st4` is the target walk's
state the registers are read in. -/
structure EndVal (X : CutCtx World) (Es : Env) (hv : BeamcProofs.Sim.HeapView) (RT : Reads)
    (ma : Nat → Option BeamcProofs.Sim.Memory) (npin : Nat → Option (BitVec 64)) (entryCsr : Nat → BitVec 64)
    (st4 : certcheck_mach.MState) (arF : BeamcCore.Opt.ssa_sym.sym.Arena) (psE : certcheck_mach.path_check.P)
    (E : WEnv) (ρ : Nat → BitVec 64) : Prop where
  pv : PathVal (wArena arF) E ρ
  hep : E.epoch = psE.epoch.val
  vsem : ValSem X.f Es arF E
  lt : LitsTrue ρ psE.lits
  vle : E.view.Le hv
  ws : WSide WexpandSideAt X.f Es E ρ arF psE psE.epoch
  regs : ∀ r x, RegHolds st4 r x → RT.reg r = ρ x
  csr : ∀ k, E.csr k = some (entryCsr k)
  pins : ∀ x w, npin x = some w → ρ x = w
  mem : ∃ M, ma psE.epoch.val = some M ∧ RT.mem = applyWrites ρ M psE.mem.val
  asound : AllocWordSound Es E psE ρ arF hv
  /-- A word the record says a collection gave a value represents it. -/
  moved : MovedIsSound Es ρ arF psE psE.epoch hv
  sorted : BeamcProofs.CertCheck.RegFile.Sorted st4.regs.val
  /-- An 8-byte read of the walk's memory is the machine's word at the address. -/
  mread : ∀ {ar2 ar3 : BeamcCore.Opt.ssa_sym.sym.Arena} {a x : Std.U32},
    certcheck_mach.mem_read ar2 st4 a 8#u8 = ok (x, ar3) → x ≠ ssa_sym.sym.NONE →
    ar3.nodes.val <+: arF.nodes.val → ar3.overflow = false → RT.mem.read64 (ρ a.val) = ρ x.val
  /-- A word `slot_bound` finds in the walk's memory is the machine's at the address. -/
  bound : ∀ {a x : Std.U32}, certcheck_mach.slot_bound arF st4 a = ok x → x ≠ ssa_sym.sym.NONE →
    RT.mem.read64 (ρ a.val) = ρ x.val

/-- **The coherence the end checks' valuation extends**: at the src walk's start `(arS0, st4)`, under a pinned
environment `P`, with the same words on that arena's nodes. The registers' own words are read there
(`RetWords.locs_reg`). -/
def EndCoh (P : WEnv → Prop) (RT : Reads) (arS0 : BeamcCore.Opt.ssa_sym.sym.Arena) (st4 : certcheck_mach.MState)
    (ρ : Nat → BitVec 64) : Prop :=
  ∃ (Zn : BeamcProofs.CertCheck.Region.Zones) (E0 : WEnv) (ρ0 : Nat → BitVec 64)
    (φ0 : Nat → BeamcProofs.RouteB.Checker.MachInv.FlagState),
    P E0 ∧ BeamcProofs.CertCheck.Coh.Coh Zn RT arS0 st4 E0 ρ0 φ0 ∧ ∀ x, x < arS0.nodes.val.length → ρ x = ρ0 x

theorem EndCoh.mono {P Q : WEnv → Prop} {RT : Reads} {arS0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st4 : certcheck_mach.MState} {ρ : Nat → BitVec 64} (h : EndCoh P RT arS0 st4 ρ) (hPQ : ∀ E, P E → Q E) :
    EndCoh Q RT arS0 st4 ρ := by
  obtain ⟨Zn, E0, ρ0, φ0, hP, hc, ho⟩ := h
  exact ⟨Zn, E0, ρ0, φ0, hPQ _ hP, hc, ho⟩

/-- **The end checks' valuation.** `coh` is the walk's coherence at the src walk's start (`coh_end_st`). Of the
machine it asks that the heap view reads memory from `yl` up to the heap register (`stab`) and that the register is
word aligned (`al8`); of the walk's state, where the heap register is (`HeapRegFrom`), the epoch's allocation zone
(`AllocAbove`) and the names of moved values (`mvi`, `sub`: MOVED-OK). -/
theorem end_val {X : CutCtx World} {Es : Env} {RT : Reads} {hv : BeamcProofs.Sim.HeapView}
    {arS0 arF : BeamcCore.Opt.ssa_sym.sym.Arena} {ar : BeamcCore.Opt.ssa_sym.sym.Arena}
    {st st4 : certcheck_mach.MState} {psT psS0 psE : certcheck_mach.path_check.P}
    (er : EndRead X.abi.heap_reg ar st arS0 st4 psS0) (hepS : psS0.epoch = st.epoch)
    (hmem : psS0.mem.val = st.mem.val) (hlog : Log psS0 = Log psT) (held : Held psE = Held psS0)
    (seed0 : psS0.seed.val = [])
    {entryCsr : Nat → BitVec 64} {P : WEnv → Prop} {Zn : BeamcProofs.CertCheck.Region.Zones}
    {cm : Nat → Nat → Option BeamcProofs.Sim.Memory} {ma : Nat → Option BeamcProofs.Sim.Memory}
    {vn : Nat → Option (BeamcCore.Opt.ssa.ValType × BeamcProofs.Spec.FullVal)}
    {npin : Nat → Option (BitVec 64)}
    (coh : CohAtP P Zn RT hv cm ma vn npin psT.lits (arS0, st4)) (fa0 : Facts arS0)
    (pre : arS0.nodes.val <+: arF.nodes.val) (fF : EndFacts X.f X.linked arF)
    (termL : ∀ w v, BeamcProofs.Sim.LaneRepr hv .Term w v → valLane v = .Term)
    (side : ∀ E, P E → E.epoch = st.epoch.val ∧ EnvSpan X.linked Es psT.gc_epochs.val E ∧
      ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv → ∀ u ∈ alv.val,
        ((wArena arS0)[u.val]?.any isValueNode) = true → E.live u.val)
    (aliveLt : ∀ alv, certcheck_mach.path_check.alive_at psT st.epoch = ok alv →
      ∀ u ∈ alv.val, u.val < arS0.nodes.val.length)
    (csrE : ∀ E, P E → ∀ k, E.csr k = some (entryCsr k))
    (envT : EnvTyped X.f Es) (src : SrcFreshNone Es) (link : ValLinkV arS0 arF vn Es)
    {yl : Nat} (hH : HeapRegFrom ar st) (hA : AllocAbove Zn yl st) (hhr : st.heap_reg = X.abi.heap_reg)
    (al8 : X.abi.heap_reg ≠ ssa_sym.sym.NONE → (RT.reg X.abi.heap_reg.val).toNat % 8 = 0)
    (stab : X.abi.heap_reg ≠ ssa_sym.sym.NONE → ∀ a, yl ≤ a → a + 8 ≤ (RT.reg X.abi.heap_reg.val).toNat →
      hv.stable a = BeamcProofs.Sim.Memory.words RT.mem a)
    (litsE : ∀ ls, certcheck_mach.path_check.lits_at psE st.epoch = ok ls → ls.v.val = psT.lits.v.val)
    {mv : List (Std.U32 × Std.U32 × Std.U32)}
    (mvi : ∀ m, ma st.epoch.val = some m → BeamcProofs.CertCheck.MovedWords.PastVal X.f Es arF psE mv st.epoch npin
      (BeamcProofs.CertCheck.MovedWords.trim hv m))
    (sub : ∀ m ∈ psE.moved.val, m.1.val ≤ st.epoch.val → m ∈ mv) :
    ∃ E ρ, EndVal X Es hv RT ma npin entryCsr st4 arF psE E ρ ∧ EndCoh P RT arS0 st4 ρ ∧
      ∀ sp ctx, (∀ E0, P E0 → E0.spEntry = sp ∧ E0.ctx = ctx) → E.spEntry = sp ∧ E.ctx = ctx := by
  have hs := er.step.1
  have hl : Log psE = Log psT := (congrArg Prod.fst held).trans hlog
  simp only [Held, Prod.mk.injEq] at held
  obtain ⟨-, hepE, hmemE, hheap, hheap0, hroom, -, -, hseed⟩ := held
  simp only [Log, Prod.mk.injEq] at hl
  have e4 : st4.epoch = st.epoch := hs.2.2.2.2.1
  have m4 : st4.mem = st.mem := hs.2.2.2.1
  have ep : psE.epoch = st.epoch := hepE.trans hepS
  have mp : psE.mem.val = st4.mem.val := by rw [hmemE, hmem, m4]
  obtain ⟨srt, bm, rb, lb, E, ρ, φ, hc, -, -, lt, ll, vw, -, -, ema, evn, pn, hP⟩ := coh
  obtain ⟨hE, es, hlv⟩ := side E hP
  obtain ⟨kids, -⟩ := finPre_of_facts fa0 _ (List.prefix_refl _)
  obtain ⟨kids', wf'⟩ := finPre_of_facts fF.1 _ (List.prefix_refl _)
  obtain ⟨E', ρ', pv', hep', vs, es', al', one, old, view', memAt', csr', spE, ctxE, -⟩ :=
    coh_extend_val (q := psT) (ep := st.epoch) (lits := psT.lits) pre kids kids' wf' fF.2.2.1 envT hc.pv hE
      (fun j t v hj hv => link j t v hj (by rw [evn] at hv; exact hv))
      (fun w v hr => termL w v (BeamcProofs.CertCheck.FinishBarrierWalk.laneRepr_mono vw hr)) lt
      (fun p hp => ll p hp arS0 ⟨List.prefix_refl _, id⟩ fa0.2.2.1 fa0.2.2.2.1 fa0.1) lb es.toEnvSide
      (fun alv ha u hu => ⟨aliveLt alv ha u hu, hlv alv ha u hu⟩) hc.fv
  have regs : ∀ r x, RegHolds st4 r x → RT.reg r = ρ' x := fun r x h => by
    rw [old x (srt.2.1 r x h)]; exact hc.hm.regs r x h
  have memw : ∀ M, applyWrites ρ' M psE.mem.val = applyWrites ρ M st4.mem.val := fun M => by
    rw [mp]
    exact BeamcProofs.CertCheck.SegStep.applyWrites_congr _ M
      fun e he => ⟨old _ (bm e he).1, old _ (bm e he).2⟩
  have ale : ∀ q : Std.U32, certcheck_mach.path_check.alive_at psE q =
      certcheck_mach.path_check.alive_at psT q := fun q => alive_at_congr hl.2.2.2.2.1 q
  have lts : psE.lits = psT.lits := hl.2.1
  have vle' : E'.view.Le hv := by rw [view']; exact vw
  have ltE : LitsTrue ρ' psE.lits := by rw [lts]; exact fun p hp => (one p hp).1
  have hepE' : E'.epoch = psE.epoch.val := by rw [ep]; exact hep'
  have ws : WSide WexpandSideAt X.f Es E' ρ' arF psE psE.epoch := by
    refine ⟨wf', fun alv ha => ?_⟩
    rw [ale, ep] at ha
    have dv : (alloc.vec.Vec.deref alv).val = alv.val := by
      show (Slice.from alv.val alv.property).val = alv.val
      rw [Slice.from_val]
    refine ⟨?_, fun u hu => (al' alv ha u (dv ▸ hu)).1⟩
    refine BeamcProofs.RouteB.Cut.Wexpand.wexpandSideAt_of pv' fF.1.2.2.2.1 fF.1.2.2.1 es' fF.2.2.2.2 src hepE' ?_ _
    rw [lts]; exact fun p hp => (one p hp).2.2.2
  obtain ⟨M, hM, hMr⟩ := hc.hm.mem
  have hMe : ma psE.epoch.val = some M := by rw [ep, ← e4, ← ema]; exact hM
  have hH4 : HeapRegFrom arS0 st4 := heapRegFrom_step (a := (ar, st)) (b := (arS0, st4)) hs srt.1 hH
  have hA4 : AllocAbove Zn yl st4 := by
    have sa : SameAlloc st st4 := sameAlloc_of_step (a := (ar, st)) (b := (arS0, st4)) hs
    exact allocAbove_keep hA sa.1 sa.2.1
  have hr4 : st4.heap_reg = X.abi.heap_reg := by
    rw [← hhr]; exact hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have bdF : (absArena arF).length < BeamcProofs.SsaSym.NONE := by
    simp only [absArena, List.length_map, BeamcProofs.SsaSym.NONE]
    have := fF.2.1; omega
  have moved : MovedIsSound Es ρ' arF psE psE.epoch hv := by
    have top : BeamcProofs.CertCheck.MovedWords.HeapTop RT hv Zn yl arS0 st4 :=
      ⟨hH4, hA4, fun hn => by rw [hr4] at hn ⊢; exact al8 hn, fun hn => by rw [hr4] at hn ⊢; exact stab hn⟩
    have rcd : BeamcProofs.CertCheck.MovedWords.RecOf psT st4 psE := by
      refine ⟨by rw [e4]; exact litsE, fun alv ha => by rw [ale] at ha; exact ha, fun _ => ⟨mp, ?_⟩,
        fun ne => absurd (e4.trans ep.symm) ne, fun g hg => by rw [hl.2.2.2.2.2]; exact hg⟩
      by_cases h0 : psE.heap0 = ssa_sym.sym.NONE
      · exact .inl h0
      obtain ⟨hn, e0, er4, -, hold⟩ := er.heap (by rw [← hheap0]; exact h0)
      refine .inr ⟨hheap0.trans e0, hroom.trans er4, by rw [hr4]; exact hn, .inr fun h hh => ?_⟩
      rw [hr4] at hh
      rw [hheap]
      exact regHolds_unique srt.1 hh hold
    obtain ⟨Ew, hEw, vw', -⟩ := BeamcProofs.CertCheck.MovedWords.epochAt_of hc srt bm rb fF pre pv'
      (by rw [e4]; exact hep') vs ⟨es', by rw [view', memAt', hep', ← hE]; exact es.span⟩
      (by rw [e4]; exact al') (fun p hp => ⟨(one p hp).1, (one p hp).2.2.2⟩) old ctxE vle'
      memAt' hM src top rcd
    have r := BeamcProofs.CertCheck.MovedWords.movedIsSound_of
      (by rw [e4]; exact mvi M (by rw [← e4, ← ema]; exact hM)) fF.1.2.2.1 bdF fF.1.2.2.2.1 hEw
      (by rw [vw']; exact BeamcProofs.Sim.HeapView.Le.refl _)
      (fun x w h => by obtain ⟨h1, h2⟩ := pn x w h; rw [old x h1]; exact h2) (by rw [e4]; exact sub)
    rw [ep, ← e4]
    exact r
  have hMr' : RT.mem = applyWrites ρ' M psE.mem.val := hMr.trans (memw M).symm
  refine ⟨E', ρ', ⟨pv', hepE', vs, ltE, vle', ws, regs, fun k => csr' _ _ (csrE E hP k),
    fun x w h => ?_, ⟨M, hMe, hMr'⟩, ?_, moved, srt.1, ?_, ?_⟩, ⟨Zn, E, ρ, φ, hP, hc, old⟩,
    fun sp ctx h => ?_⟩
  · obtain ⟨h1, h2⟩ := pn x w h
    rw [old x h1]; exact h2
  rotate_left
  · intro ar2 ar3 a x hr hx hpre ov
    have pv3 := BeamcProofs.CertCheck.Coh.PathVal.of_prefix (BeamcProofs.CertCheck.Coh.wArena_prefix hpre) pv'
    have ap := (hc.region.extend (E' := E') (ρ' := ρ') spE ctxE rb old
      (BeamcProofs.CertCheck.Region.RegionSame.refl _)).apart
    rw [hMr', mp]
    refine BeamcProofs.CertCheck.ApplyGcMem.mem_read_val hr hx rfl pv3 ov ap hc.mem8 (by rw [memAt']; exact hM) ?_
    intro j hj hf
    have hb := bm _ (List.getElem_mem hj)
    rw [old _ hb.1, old _ hb.2]
    exact hc.hm.facts.2 M hM j hj hf
  · intro a x hb hx
    obtain ⟨d, hr⟩ := BeamcProofs.CertCheck.CsrHomesOk.slot_bound_read hb
    have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) pv'
    have ap := BeamcProofs.CertCheck.Region.regionApart_of (List.prefix_refl _) pv' val
      (hc.region.extend (E' := E') (ρ' := ρ') spE ctxE rb old
        (BeamcProofs.CertCheck.Region.RegionSame.refl _)).apart
    have hd : d = true := by
      cases d with
      | true => rfl
      | false => exact absurd ((BeamcProofs.CertCheck.MemRead.mem_read_loop_spec hr).2 rfl).1 hx
    rw [hMr', mp]
    have fh : BeamcProofs.CertCheck.MemReadSem.FactsHold (fun x => ρ' x.val) st4 M := by
      intro j hj hf
      have hb := bm _ (List.getElem_mem hj)
      show M.read64 (ρ' st4.mem.val[j].1.val) = ρ' st4.mem.val[j].2.2.val
      rw [old _ hb.1, old _ hb.2]
      exact hc.hm.facts.2 M hM j hj hf
    have hs := (BeamcProofs.CertCheck.MemReadSem.mem_read_sem val ap hr hc.mem8 M fh).1 hd hx
    exact hs
  · exact ⟨spE.trans (h E hP).1, ctxE.trans (h E hP).2⟩
  intro a a1 v w work work1 run ne fr x hx
  have h0 : psS0.heap0 ≠ ssa_sym.sym.NONE := by rw [← hheap0]; exact alloc_word_heap0 run ne
  obtain ⟨hn, e0, er4, rpos, hold⟩ := er.heap h0
  rw [e0] at h0
  have hold' : RegHolds st4 st4.heap_reg.val psS0.heap.val := by rw [hr4]; exact hold
  have hn' : st4.heap_reg ≠ ssa_sym.sym.NONE := by rw [hr4]; exact hn
  have low := youngBelow_of_region hc.region hA4 h0 rpos
  have mid := heap0_le_of_heapRegFrom hc.pv hc.region hA4 hH4 h0 rpos hn' hold'
  have m8 := heap0_mod8_of_heapRegFrom hc.pv hH4 h0 rpos hn' hold'
  have ehp : ρ' psE.heap.val = ρ psS0.heap.val := by rw [hheap]; exact old _ (srt.2.1 _ _ hold)
  have eh0 : ρ' psE.heap0.val = ρ st4.heap0.val := by
    rw [hheap0, e0]
    exact old _ (rb.1 rpos)
  have hreg : (RT.reg X.abi.heap_reg.val) = ρ psS0.heap.val := hc.hm.regs _ _ hold
  have C : BeamcProofs.RouteB.Checker.AllocWord.Ctx X.f Es E' ρ' arF psE hv M := {
    nov := fF.1.2.2.1
    bd := bdF
    pv := pv'
    small := fF.1.2.2.2.1
    vsem := vs
    wfrom := fun alv ha a a1 u w k k1 h ne p nov x dx => by
      have ha' := ha
      rw [ale, ep] at ha'
      refine BeamcProofs.RouteB.Cut.Wexpand.wexpand_from_at pv' fF.1.2.2.2.1 fF.1.2.2.1 vs es' fF.2.2.2.2 src hepE'
        ltE (by rw [lts]; exact fun p hp => (one p hp).2.2.2) (fun p hp => ?_)
        (fun y hy _ _ => (al' alv ha' y (by simpa using hy)).1) h ne p nov dx
      rw [BeamcProofs.Ssa.deref_val, hseed, seed0] at hp
      cases hp
    vle := vle'
    mem8 := fun x hx => hc.mem8 x (by rw [← mp]; exact hx)
    hroom := by
      rw [hroom, er4]
      have := (room_le_of_heapRegFrom hH4).2
      omega
    hle := by rw [ehp, eh0]; exact mid
    halign := by rw [eh0, ← m8, ← hreg]; exact al8 hn
    hreg := fun a h1 h2 => by
      rw [eh0] at h1
      rw [ehp, ← hreg] at h2
      rw [stab hn a (le_trans low h1) h2, hMr']
    spCtxApart := fun arX x b hx preX ⟨off0, hbo⟩ hbc x' hx1 hx2 => by
      have hm : x ∈ st4.mem.val := by rw [← mp]; exact hx
      have hboF : certcheck_mach.base_off arF x.1 = ok (b, off0) :=
        BeamcProofs.CertCheck.Coh.base_off_prefix' preX hbo
      have hbcF : arF.nodes.val[b.val]? = some .SpEntry ∨ arF.nodes.val[b.val]? = some .Ctx :=
        hbc.imp (BeamcProofs.CertCheck.AddSound.prefix_getElem? preX)
                (BeamcProofs.CertCheck.AddSound.prefix_getElem? preX)
      have hscF : BeamcProofs.CertCheck.Coh.MemSpCtx Zn arF ρ' st4.mem.val :=
        hc.memSpCtx.extend pre fF.1.1 (fun y hy => (bm y hy).1) old
      obtain ⟨hadd, hsc⟩ := hscF x b off0 hm hboF hbcF
      rw [eh0] at hx1
      rw [ehp, ← hreg] at hx2
      have hroom_b := room_le_of_heapRegFrom hH4
      have hle_room : (ρ psS0.heap.val).toNat ≤ (ρ st4.heap0.val).toNat + st4.room.val.toNat := by
        rcases (hH4.2.2 h0 rpos hn').2 psS0.heap hold' with heq | ⟨k0, hk0, k0_0, k0_1, -⟩
        · rw [heq]; omega
        · have val := BeamcProofs.CertCheck.MemLeaf.addrVal_of_pathVal (List.prefix_refl _) hc.pv
          have hxw : ρ psS0.heap.val = ρ st4.heap0.val + k0.bv :=
            BeamcProofs.CertCheck.MemReadSem.base_off_sound (ρ := fun u => ρ u.val) val hk0
          rw [hxw, BitVec.toNat_add, BeamcProofs.CertCheck.HeapBump.i64_bv_toNat k0_0]
          have := Nat.mod_le ((ρ st4.heap0.val).toNat + k0.val.toNat) (2 ^ 64)
          omega
      have hx'lt : x' < 2 ^ 64 := by have := (ρ psS0.heap.val).isLt; rw [hreg] at hx2; omega
      have hdiff_nat : x' - (ρ st4.heap0.val).toNat + 8 ≤ st4.room.val.toNat := by
        rw [hreg] at hx2; omega
      have hdiff_i64 : x' - (ρ st4.heap0.val).toNat < 2 ^ 63 := by omega
      let kk : I64 := ⟨BitVec.ofNat 64 (x' - (ρ st4.heap0.val).toNat)⟩
      have hkk_val : kk.val = ↑(x' - (ρ st4.heap0.val).toNat) := by
        show (BitVec.ofNat 64 (x' - (ρ st4.heap0.val).toNat)).toInt = _
        rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          if_pos (by omega)]
      have hkk_nonneg : 0 ≤ kk.val := by rw [hkk_val]; omega
      have hsat : core.num.I64.saturating_add kk (UScalar.hcast .I64 8#u8) <= st4.room := by
        show (core.num.I64.saturating_add kk (UScalar.hcast .I64 8#u8)).val ≤ st4.room.val
        rw [BeamcProofs.CertCheck.GcOpening.sat_val,
          BeamcProofs.CertCheck.GcOpening.hcast_val _ (by simp), hkk_val]
        simp; omega
      have hhw : BeamcProofs.CertCheck.Region.HeapWord st4.heap0 kk 8#u8 st4 :=
        ⟨rfl, rpos, by show (0#i64 : Std.I64).val ≤ kk.val; rw [hkk_val]; simp, hsat⟩
      have hal := hc.region.alloc st4.heap0 kk 8#u8 (by decide) hhw
      have haddr : (ρ st4.heap0.val + kk.bv).toNat = x' := by
        rw [BitVec.toNat_add, BeamcProofs.CertCheck.HeapBump.i64_bv_toNat hkk_nonneg, hkk_val]
        simp only [Int.toNat_natCast]
        rw [Nat.add_sub_of_le hx1, Nat.mod_eq_of_lt hx'lt]
      rw [haddr] at hal
      have hsep : BeamcProofs.CertCheck.Region.Sep (ρ' x.1.val).toNat x.2.1.val x' 8 := by
        rcases hsc with hs | hct
        · exact Zn.stack_alloc _ _ _ _ hs hal.2
        · exact Zn.ctx_alloc _ _ _ _ hct hal.2
      have hbx : (BitVec.ofNat 64 x').toNat = x' := Nat.mod_eq_of_lt hx'lt
      unfold BeamcProofs.CertCheck.MemReadSem.ByteApart
      rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · constructor <;> (rw [BitVec.toNat_sub, hbx]; omega)
    ctx_apart := fun x w hca rel hr hrel hle' => by
      obtain ⟨hw8, ba, ka, hbo, hn_ctx, hctx_off⟩ :=
        BeamcProofs.RouteB.Checker.AllocAt.alloc_apart_ctx_sound hca
      subst hw8
      have regE' := hc.region.extend (E' := E') (ρ' := ρ') spE ctxE rb old
        (BeamcProofs.CertCheck.Region.RegionSame.refl _)
      have hpa := BeamcProofs.CertCheck.MemReadSem.base_off_sound
        (BeamcProofs.RouteB.Checker.AllocAt.addrVal_of_sumVal
          (BeamcProofs.CertCheck.PathValBridge.SumVal.ofPathVal pv' fF.1.2.2.2.1) (List.prefix_refl _)) hbo
      have hba : ρ' ba.val = E'.ctx :=
        pv'.ctx ba (BeamcProofs.CertCheck.PathValBridge.w_of (BeamcProofs.CertCheck.MemReadSem.get_ok hn_ctx))
      have ha_eq : ρ' x.val = E'.ctx + ka.bv := by rw [hpa, hba]
      obtain ⟨o1, z1⟩ := regE'.ctx ka hctx_off
      obtain ⟨o2, z2⟩ := regE'.alloc st4.heap0 rel 8#u8 (by decide)
        ⟨rfl, by rwa [← er4, ← hroom], hrel, by rwa [← er4, ← hroom]⟩
      rw [ha_eq, hheap0, e0]
      exact BeamcProofs.CertCheck.Region.byteApart_of_disjoint o1 o2 (Zn.ctx_alloc _ _ _ _ z1 z2) }
  exact BeamcProofs.RouteB.Checker.AllocWord.AllocWordSoundThm C a a1 v w work work1 run ne fr x hx

end BeamcProofs.CertCheck.CutWalk
