import BeamcProofs.CertCheck.PendCollect
import BeamcProofs.CertCheck.BifCmpWalk
import BeamcProofs.CertCheck.CovIter

/-!
# `B_BIFCMP` keeps the pending results out of the state (PEND-FREE at `B_BIFCMP`; LV)

`cov_bifcmp`: the step resolves the comparison's operands, writes its result, carries some of the memory
entries and opens an epoch, so the state after it names old nodes and the writes' (`Cov L` for any `L`).
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace BeamcProofs.CertCheck.PendCollect

open BeamcCore.CertCheck
open BeamcProofs.Ssa (bind_eq_ok)
open BeamcProofs.RouteB.Checker.MachInv
open BeamcProofs.SsaSym.W
open BeamcProofs.CertCheck.Coh
open BeamcProofs.CertCheck.SubstState
open BeamcProofs.CertCheck.EvalStable (MachTree)
open BeamcProofs.CertCheck.LiveWalk
open BeamcProofs.CertCheck.SegStep BeamcProofs.CertCheck.Walk
open BeamcProofs.CertCheck.CovIter

/-- Closes a leaf of `next_event`'s body that ends in a `Bad` event. -/
local macro "bad_ev " h:ident nb:ident : tactic =>
  `(tactic| (exfalso; have e := Result.ok_injective $h
             simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
             exact $nb _ e.2.2.2.1.symm))

/-- **The cover after `B_BIFCMP`.** -/
theorem cov_bifcmp (R : Reads) (s : opt_verify.seg.Segment) (choices : Slice U32) {L : Nat → Prop}
    {ar ar' : Arena} {st st' : MState} {cur cur' : certcheck_mach.Cursor}
    {ev ev' : certcheck_mach.Ev} {run' : Bool} (stp : opt_verify.seg.SymStep)
    {imm : alloc.vec.Vec U64} {args : alloc.vec.Vec U32} {ro : alloc.vec.Vec opt_verify.seg.Loc}
    (h : certcheck_mach.next_event_loop.body s choices ar st cur ev true =
      ok (ControlFlow.cont (ar', st', cur', ev', run')))
    (hstp : s.steps.val[cur.step.val]? = some stp)
    (hk : stp.kind = .Barrier mach_verify.segprod.B_BIFCMP imm args ro)
    (nobad : ∀ k, ev' ≠ certcheck_mach.Ev.Bad k) (ba : ar.overflow = false → Below (ar, st))
    (swf : SegWF (wArena ar) (alloc.vec.Vec.deref stp.writes)) (c : Cov L ar st) : Cov L ar' st' := by
  unfold certcheck_mach.next_event_loop.body at h
  simp only [↓reduceIte, lift, bind_ok] at h
  split at h
  · bad_ev h nobad
  split at h
  · bad_ev h nobad
  obtain ⟨stp', hidx, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨hlt, rfl⟩ := BeamcProofs.Ssa.vidx_ok _ _ _ hidx
  have hcv : (UScalar.cast .Usize cur.step).val = cur.step.val :=
    UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  have e2 : s.steps.val[(UScalar.cast .Usize cur.step).val]? = some stp := by rw [hcv]; exact hstp
  have est : s.steps.val[(UScalar.cast .Usize cur.step).val] = stp := by
    rw [List.getElem?_eq_getElem hlt] at e2; exact Option.some.inj e2
  rw [est, hk] at h
  simp only [↓reduceIte] at h
  rw [BeamcProofs.CertCheck.BarrierRow.barrier_is_boundary_eq, bind_ok] at h
  simp only [decide_eq_true_eq, ↓reduceIte] at h
  obtain ⟨⟨a, ar1, st1⟩, hr, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨b, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  · bad_ev h nobad
  -- CMP-OPERANDS: both operands are terms
  obtain ⟨_, -, h⟩ := (bind_eq_ok _ _ _).mp h
  split at h
  swap
  · bad_ev h nobad
  obtain ⟨⟨b1, ar2, st2⟩, hw, h⟩ := (bind_eq_ok _ _ _).mp h
  change (if b1 = true then _ else _) = _ at h
  split at h
  swap
  · bad_ev h nobad
  rename_i hb1
  subst hb1
  obtain ⟨carry, hcar, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st3, hst3, h⟩ := (bind_eq_ok _ _ _).mp h
  obtain ⟨st4, hst4, h⟩ := (bind_eq_ok _ _ _).mp h
  have e := Result.ok_injective h
  simp only [ControlFlow.cont.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl, -, -, -⟩ := e
  have ss := sstep_resolveAll R hr
  have pre := wArena_prefix ss.1.1.1
  obtain ⟨m1, -, m3, -⟩ := swf
  have c2 : Cov L ar2 st2 := cov_applyWrites R
    (fun no1 => below_of_sstep ss (ba (ovf_back ss.1.1.2 no1)) no1) hw (cov_sstep ba ss c)
    (fun k hk hne => (m1 k hk hne).imp (MachTree.mono pre)
      (And.imp_right (BeamcProofs.CertCheck.TermCmpSubst.TermCmpNode.mono pre)))
    (fun k hk an wd he => MachTree.mono pre (m3 k hk an wd he).1)
  have hc := BeamcProofs.CertCheck.BifCmpWalk.frameCarry_spec hcar
  obtain ⟨Tnk, hTnk, hst3_eq⟩ := BeamcProofs.CertCheck.FinishBarrier.name_known_shape hst3
  obtain ⟨i, v, -, hv, hst4_eq⟩ := BeamcProofs.CertCheck.FinishBarrier.new_epoch_eq hst4
  intro x hx
  rw [hst4_eq] at hx
  dsimp only at hx
  rcases hx with (⟨e, he, rfl⟩ | ⟨e, he, hx⟩ | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨hne, hfl⟩
  · rw [hst3_eq] at he
    exact c2 _ (.inl (.inl ⟨e, he, rfl⟩))
  · have hm : e ∈ st2.mem.val := by
      obtain ⟨k, hk', he', -⟩ := hc e he
      rw [← he']; exact List.getElem_mem hk'
    exact c2 _ (.inl (.inr (.inl ⟨e, hm, hx⟩)))
  · rw [hst3_eq] at he
    exact c2 _ (.inl (.inr (.inr (.inl ⟨e, he, rfl⟩))))
  · dsimp only at he; rw [hv, hst3_eq] at he
    exact c2 _ (.inl (.inl ⟨e, he, rfl⟩))
  · rw [hst3_eq] at ht
    rcases hTnk t ht with ht' | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact c2 _ (.inl (.inr (.inr (.inr (.inr ⟨t, ht', rfl⟩)))))
    · exact c2 _ (.inl (.inl ⟨e, he, rfl⟩))
    · exact c2 _ (.inl (.inr (.inl ⟨e, he, .inr rfl⟩)))
  · rw [hst3_eq] at hne; exact absurd rfl hne

end BeamcProofs.CertCheck.PendCollect
