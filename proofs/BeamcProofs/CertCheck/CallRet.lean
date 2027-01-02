import BeamcProofs.CertCheck.CallReturned
import BeamcProofs.CertCheck.SrcBarRow
import BeamcProofs.CertCheck.CallMove
import BeamcProofs.CertCheck.CallVals

/-!
# The return of a call of a compiled function (SRC-MOVE, CUT-P-CALLEE; LV)

`CallReturned.CallBack` at a `CallDirect` row whose callee returned: `Return` writes the callee's values to the row's
destinations and goes on at the next row, and the machine has the one result in the return register.

* `call_held`: a register that holds a result of the call's barrier is the call's return register, for any call whose
  segment step writes results to that register alone (`onlyR`);
* `callBack_callDirect`: `CallBack` from the source's return (`back`: the continuation `callCont` resumed) and the
  returned word's representation (`repr`).

The consumer is `StepW`'s `.call` clause (`CallArm`): `ResumeOk`'s `Inv`, by `inv_call`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.CallRet

open BeamcCore.CertCheck
open BeamcProofs.CertCheck.CutWalk
open BeamcProofs.CertCheck.CallVals (callCont)
open BeamcProofs.CertCheck.PendPin (Pend PendFree)
open BeamcProofs.CertCheck.RetWord (not_pend_of_reg)
open BeamcProofs.CertCheck.SubstState (Below)
open BeamcProofs.CertCheck.Walk (Facts Grow)
open BeamcProofs.CertCheck.BarStepOnce (SegFwd barStep_once)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.RouteB.Checker.Walk (WState Iter)
open BeamcProofs.SsaSym (TyIs)
open BeamcProofs.SsaSym.W
open BeamcProofs.Opt.FullPassSound.Gvn (verifierDestinations)
open BeamcProofs.Opt.Extracted.CoreToFullSsa (slot slot_injective blockPc)
open BeamcProofs.Spec FullMachine
open BeamcProofs.Sim (HeapView LaneRepr)

variable {World : Type} {X : CutCtx World}

/-- **A register that holds a result after a call's barrier is the call's return register** `cret`: the paired results
were pending (`once`), so no register held them before, and the unpaired ones are new. -/
theorem call_held (R0 : Reads) (gcG : GcGrows) {pi ci : Std.Usize} {ar0 : BeamcCore.Opt.ssa_sym.sym.Arena}
    {w0 : Std.U64} {tr : List (Nat × Nat)} (ct : PathTrace X pi ci tr) {i : Nat} {y : WState}
    {psT ps' : certcheck_mach.path_check.P} {lits : certcheck_word.Lits} (ht : TgtAt X pi ci ar0 w0 i y psT lits)
    (hpc : pi.val < X.cert.cut.paths.val.length) (hsg : ci.val < X.segs.val.length)
    (sf : SegFwd X.segs.val[ci.val]) {ar ar2 : BeamcCore.Opt.ssa_sym.sym.Arena} {st st2 : certcheck_mach.MState}
    {cur cur2 : certcheck_mach.Cursor} {step op imm args}
    (hi : Iter X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms) y
      (ar, st, cur, .Barrier step op imm args, false))
    (hte : certcheck_mach.path_check.tgt_event ar X.segs.val[ci.val] st psT cur (.Barrier step op imm args) =
      ok ((opt_verify.VALID, none), ar2, st2, ps', cur2)) (fa2 : Facts ar2) (ba : Below (ar, st))
    (pf : PendFree psT psT.lits (ar, st)) {cret : Std.U32}
    (onlyR : ∀ stp, X.segs.val[ci.val].steps.val[step.val]? = some stp → BarRetReg.OnlyRets [cret] stp.writes.val)
    {R' : Reads} {ret : BitVec 64} (hret : R'.reg cret.val = ret) {bar : certcheck_mach.path_check.Bar}
    (hbar : ps'.bars.val[psT.bars.val.length]? = some bar)
    (noF : ∀ e ∈ psT.bar_res.val, e.1 = step → ∀ t ∈ e.2.val, ∀ j, ar.nodes.val[t.val]? ≠ some (.Fresh j)) :
    ∀ r, bar.results.val = [r] → ∀ q, RegHolds st2 q r.val → R'.reg q = ret := by
  obtain ⟨vals, ar1, res, terms, hvals, l1, hfin, hb⟩ := BeamcProofs.CertCheck.RetWord.barrier_finish hte
  obtain ⟨st1, hfin, cs, rfl⟩ := hfin
  rw [hb] at hbar
  simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hbar
  subst hbar
  have gF : Grow (ar1, st) (ar2, st1) := finishBarrier_grow gcG.2 hfin
  have pB2 : ar2.nodes.val <+: ar2.nodes.val := List.prefix_refl _
  have oB2 : ∀ _ : ar2.overflow = true, ar2.overflow = true := id
  have gB2 : Grow (ar2, st1) (ar2, { st1 with ctx_slots := cs }) := ⟨pB2, oB2⟩
  have g1 : Grow (ar, st) (ar2, { st1 with ctx_slots := cs }) := tgt_event_grow (barGrows gcG) hte
  have fa : Facts ar := BeamcProofs.CertCheck.Walk.facts_back' (a := (ar, st)) (b := (ar2, { st1 with ctx_slots := cs })) g1 fa2
  have no1 : ar1.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows (BeamcProofs.CertCheck.Walk.grow_trans gF gB2) fa2.2.2.1
  have ba1 : Below (ar1, st) :=
    ⟨ba.1, fun r x h => lt_of_lt_of_le (ba.2.1 r x h) l1.1.length_le,
      ba.2.2.imp id fun hf => lt_of_lt_of_le hf l1.1.length_le⟩
  -- the paired results
  have paired : ∀ t ∈ vals.val, Pend psT t.val ∧ ∃ k, ar.nodes.val[t.val]? = some (.Val k) := by
    intro t hin
    rcases hvals with h0 | ⟨e, he, hes, rfl⟩
    · rw [h0] at hin; cases hin
    unfold TgtAt at ht
    obtain ⟨_, _, _, w1, ar3, st0, stM, env, rd, ar4, br, bf, trs, sp, ar4s, st2s, ps0, al, smf0, q0, -, -, hpr, -, hsm, -, -, hasp, -, hw⟩ := ht
    obtain ⟨p4s, o4s, -, ⟨ws0, hps0⟩⟩ := apply_src_projs_fields hasp
    obtain ⟨_, _, crun⟩ := ct
    have c0 : CurRun X.segs.val[ci.val] (alloc.vec.Vec.deref X.cert.cut.paths.val[pi.val].g_arms)
        { step := 0#u32, choice := 0#u32 } tr := by
      unfold CurRun
      simpa [BeamcProofs.Ssa.deref_val] using crun
    have gy := BeamcProofs.RouteB.Checker.WalkStateAt.iter_grow hi
      (BeamcProofs.RouteB.Checker.WalkStateAt.good_of_event hte)
    have gte := tgt_event_grow (barGrows gcG) hte
    have g4 := walkRun_grow R0 gcG (barGrows gcG) hw (.inl (BeamcProofs.RouteB.Checker.Walk.iter_running hi))
    have no4 : ar4.overflow = false := BeamcProofs.CertCheck.LiveWalk.ovf_of_grows
      (BeamcProofs.CertCheck.LiveWalk.grows_trans ⟨p4s, o4s⟩
        (BeamcProofs.CertCheck.LiveWalk.grows_trans
          (walkRun_grow R0 gcG (barGrows gcG) (hw.iter hi) (.inr fun _ h => by cases h))
          gte)) fa2.2.2.1
    have h0 : BeamcProofs.CertCheck.ResVal.ResVal ps0 ar4s := by
      intro e he v hv
      rw [hps0] at he
      rcases BeamcProofs.CertCheck.PendFreeStart.resVal_start (ps := startP env rd lits bf br trs al X.abi.stack_lo X.abi.stack_hi) rfl hpr no4 e he v hv with ⟨k, hk⟩ | ⟨j, hj⟩
      · exact .inl ⟨k, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hk⟩
      · exact .inr ⟨j, BeamcProofs.CertCheck.AddSound.prefix_getElem? p4s hj⟩
    have resV := BeamcProofs.CertCheck.ResVal.resVal_run R0 gcG (WalkRun.iter hw hi) (.inr fun _ h => by cases h) h0
    have hval : ∃ k, ar.nodes.val[t.val]? = some (.Val k) := by
      rcases resV e he t hin with hV | ⟨j, hj⟩
      · exact hV
      · exact absurd hj (noF e he hes t hin j)
    exact ⟨⟨e, he, fun b hb hbs => barStep_once sf (WalkRun.iter hw hi) rfl c0 (by rw [hps0]; rfl) b hb (hbs.trans hes), t, hin, rfl⟩,
      hval⟩
  have new : ∀ r ∈ res.val, r.val < ar1.nodes.val.length ∧ ∀ q, ¬ RegHolds st q r.val := by
    intro r hr
    rcases l1.2.2.2 r hr with hin | hnew
    · obtain ⟨hp, k, hk⟩ := paired r hin
      exact ⟨lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hk).1 l1.1.length_le,
        fun q hq => not_pend_of_reg pf fa hq ⟨k, hk, rfl⟩ hp⟩
    · obtain ⟨lo, hlt⟩ := hnew no1
      exact ⟨hlt, fun q hq => absurd (ba.2.1 q _ hq) (by simp only; omega)⟩
  obtain ⟨stp, ws, c, arA, stA, stN, v, st3, run⟩ :=
    BeamcProofs.CertCheck.FinishBarrierRun.finish_barrier_spec1 hfin
      fun _ _ _ _ _ _ h => BeamcProofs.CertCheck.BarrierSorted.barrierGc_sorted R0 h ba.1
  intro r hr q hq
  exact held_of_onlyRet R0 run (onlyR stp run.1) fa2.2.2.1 ba1 (gF.1.length_le.trans fa2.2.2.2.1) new hret r hr q hq

section
variable {b k : Nat} {sb : BeamcCore.Opt.ssa.SsaBlock}

/-- **`CallBack` at a `CallDirect` row whose callee returned** the values `vs`: `back` is the continuation resumed
(`CutWhole.SrcBack` at `callCont`), `repr` the values in the returned word. -/
theorem callBack_callDirect {A : WArena} {hv' : HeapView} {R' : Reads} {st2 : certcheck_mach.MState} {res : List Std.U32}
    {σ1 σ' : State World} (hb : X.f.blocks.val[b]? = some sb) (pc : σ1.frame.point.pc = blockPc X.f X.base b + k)
    {ds : alloc.vec.Vec BeamcCore.Opt.ssa.ValId} {func : Std.U32} {us : alloc.vec.Vec BeamcCore.Opt.ssa.ValId}
    {fail : Option BeamcCore.Opt.ssa.BlockId}
    (hk : sb.instrs.val[k]? = some (.CallDirect ds func us fail)) (one : ds.val.length ≤ 1)
    {ts : List BeamcCore.Opt.ssa.ValType} {vs : List FullVal} (tys : List.Forall₂ (TyIs X.f) ds.val ts)
    {regs : RegFile} (hw : σ1.frame.regs.writeMany (ds.val.map (slot X.entry)) vs = some regs)
    (back : σ'.frame = { (callCont σ1 (ds.val.map (slot X.entry))).frame with regs })
    (safe : BeamcProofs.Top.SafeFrom (FullSsa.step X.runtime X.code) σ') {ret : BitVec 64}
    (repr : List.Forall₂ (fun t v => LaneRepr hv' t ret v) ts vs)
    (held : ∀ r, res = [r] → ∀ q, RegHolds st2 q r.val → R'.reg q = ret)
    (hdt : fail = none ∨ ts = [.Term]) :
    CallBack X A hv' R' st2 res σ1 σ' := by
  have hlt := (List.getElem?_eq_some_iff.mp hk).1
  have hregs : σ'.frame.regs = regs := by rw [back]
  have hpc' : σ'.frame.point.pc = σ1.frame.point.pc + 1 := by rw [back]; rfl
  have hmd : σ'.currentModule = σ1.currentModule := by
    show σ'.frame.point.modAtom = _
    rw [back]; rfl
  refine ⟨fun b' k' sb' ins key hb' hins _ pc' => ?_,
    (fun b' k' sb' ins hb' hins pc' ho r hr q hq hnv => by
      obtain ⟨rfl, rfl⟩ := pos_uniq hb hb' (Nat.le_of_lt hlt)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (pc.symm.trans pc')
      obtain rfl := Option.some.inj (hk.symm.trans hins)
      rcases ho with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩
      · cases h
      · cases h
      · cases h
        rcases hdt with h0 | rfl
        · cases h0
        · cases repr with
          | @cons _ v _ _ hv _ =>
            rw [held r hr q hq] at hnv
            rw [hnv] at hv
            exact BeamcProofs.Sim.FullRepr.not_theNonValue hv),
    (fun b' k' sb' ds pa t hb' hins pc' => by
      obtain ⟨rfl, rfl⟩ := pos_uniq hb hb' (Nat.le_of_lt hlt)
        (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (pc.symm.trans pc')
      have := Option.some.inj (hk.symm.trans hins)
      cases this),
    fun b' sb' hb' _ pc' => ?_⟩
  · obtain ⟨rfl, rfl⟩ := pos_uniq hb hb' (Nat.le_of_lt hlt)
      (Nat.le_of_lt (List.getElem?_eq_some_iff.mp hins).1) (pc.symm.trans pc')
    obtain rfl := Option.some.inj (hk.symm.trans hins)
    obtain ⟨dl, hdl⟩ : ∃ dl, ds.val = dl := ⟨_, rfl⟩
    have vd : verifierDestinations (.CallDirect ds func us fail) = dl := hdl
    rw [hdl] at one tys hw
    rw [vd]
    rcases dl with _ | ⟨d, _ | ⟨d2, l⟩⟩
    · cases tys
      cases repr
      obtain rfl : σ1.frame.regs = regs := by simpa [RegFile.writeMany] using hw
      exact .inl ⟨⟨hmd, hpc', fun _ => hregs, (fun d h => by rw [vd] at h; cases h), safe, by intros; simp, by intros; simp⟩, fun d r h => by cases h⟩
    · cases tys with
      | @cons _ t _ _ ht hn =>
        cases hn
        cases repr with
        | @cons _ v _ _ hv hn =>
          cases hn
          obtain rfl : σ1.frame.regs.write (slot X.entry d) v = regs := by simpa [RegFile.writeMany] using hw
          refine .inl ⟨⟨hmd, hpc', (fun h => by rw [vd] at h; cases h), fun d' h => ?_, safe, by intros; simp, by intros; simp⟩, fun d' r h hr q hq => ?_⟩
          · rw [vd] at h
            cases h
            exact ⟨v, hregs⟩
          · cases h
            exact ⟨t, v, ht, by rw [hregs]; simp [RegFile.write], by rw [held r hr q hq]; exact hv⟩
    · simp at one
  · exfalso
    obtain ⟨rfl, h⟩ := pos_uniq hb hb' (Nat.le_of_lt hlt) (Nat.le_refl _) (pc.symm.trans pc')
    omega

end

/-- **The destinations of the resumed continuation are the row's**: their slots name them. -/
theorem dests_uniq {entry : List BeamcCore.Opt.ssa.ValId} {ds ds' : List BeamcCore.Opt.ssa.ValId}
    (h : ds.map (slot entry) = ds'.map (slot entry)) : ds = ds' :=
  List.map_injective_iff.mpr (slot_injective entry) h

end BeamcProofs.CertCheck.CallRet
